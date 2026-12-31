module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Sylow
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Kourovka.«14.65»

/-- Prime divisors of conjugacy-class sizes. -/
def classSizePrimes (G : Type*) [Group G] : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ y : G, p ∣ (ConjClasses.mk y).carrier.ncard}

section

variable {G : Type*} [Group G]

private theorem memClass (y z : G) :
    z ∈ (ConjClasses.mk y).carrier ↔ ∃ a : G, a * y = z * a := by
  have he : ConjClasses.mk y = ConjClasses.mk z ↔ IsConj y z := by
    first
    | exact Quotient.eq
    | exact ConjClasses.mk_eq_mk_iff_isConj
  have hc : z ∈ (ConjClasses.mk y).carrier ↔ IsConj y z := by
    first
    | exact Iff.rfl
    | exact ⟨fun h => IsConj.symm h, fun h => IsConj.symm h⟩
    | rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, he]
    | simpa [ConjClasses.carrier, ConjClasses.mk] using
        (show IsConj y z ↔ IsConj y z from Iff.rfl)
  rw [hc]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨↑a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩, ha⟩

private def cent (y : G) : Subgroup G where
  carrier := {a | a * y = y * a}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a * y = y * a at ha
    change b * y = y * b at hb
    change a * b * y = y * (a * b)
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' := by
    intro a ha
    change a * y = y * a at ha
    change a⁻¹ * y = y * a⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha, mul_inv_cancel_right]

private theorem class_factor (y : G) :
    Nat.card G = (ConjClasses.mk y).carrier.ncard * Nat.card (cent y) := by
  classical
  let S := (ConjClasses.mk y).carrier
  have hr' : ∀ z : S, ∃ a : G, a * y = z.val * a :=
    fun z => (memClass y z.val).mp z.property
  choose r hr using hr'
  let f : G → S := fun a =>
    ⟨a * y * a⁻¹, (memClass y _).mpr ⟨a, by simp⟩⟩
  let F : S × cent y → G := fun z => r z.1 * z.2.val
  have back (z : S) (c : cent y) : f (r z * c.val) = z := by
    apply Subtype.ext
    change r z * c.val * y * (r z * c.val)⁻¹ = z.val
    have hc : c.val * y = y * c.val := c.property
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, hc, ← mul_assoc, hr, mul_assoc]
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨z,c⟩ ⟨w,d⟩ h
      change r z * c.val = r w * d.val at h
      have hw := congrArg f h
      rw [back, back] at hw
      subst w
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    · intro a
      have hf : a * y = (f a).val * a := by
        change a * y = a * y * a⁻¹ * a
        simp
      have h : (r (f a))⁻¹ * (f a).val = y * (r (f a))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hr, mul_inv_cancel_right]
      have hc : (r (f a))⁻¹ * a ∈ cent y := by
        change (r (f a))⁻¹ * a * y = y * ((r (f a))⁻¹ * a)
        rw [mul_assoc, hf, ← mul_assoc, h, mul_assoc]
      refine ⟨(f a, ⟨_, hc⟩), ?_⟩
      change r (f a) * ((r (f a))⁻¹ * a) = a
      exact mul_inv_cancel_left _ _
  rw [← Nat.card_congr (Equiv.ofBijective F hbij), Nat.card_prod]
  <;> first | rfl | simp [S]

private theorem class_one [Finite G] (y : G) :
    (ConjClasses.mk y).carrier.ncard = 1 ↔ ∀ a : G, a * y = y * a := by
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨z,hz⟩ a
    have hy := (memClass y y).mpr ⟨1, by simp⟩
    rw [hz, Set.mem_singleton_iff] at hy
    subst z
    have ha := (memClass y (a * y * a⁻¹)).mpr ⟨a, by simp⟩
    rw [hz, Set.mem_singleton_iff, mul_inv_eq_iff_eq_mul] at ha
    exact ha
  · intro h
    refine ⟨y, Set.ext fun z => ?_⟩
    rw [Set.mem_singleton_iff, memClass]
    constructor
    · rintro ⟨a,ha⟩
      exact mul_right_cancel (ha.symm.trans (h a))
    · rintro rfl
      exact ⟨1, by simp⟩

end

/-- Every conjugacy-class size is positive and divides the group order. -/
theorem ncard_conjClass_dvd_card (G : Type*) [Group G] [Finite G] (y : G) :
    0 < (ConjClasses.mk y).carrier.ncard ∧
      (ConjClasses.mk y).carrier.ncard ∣ Nat.card G := by
  have hp : 0 < Nat.card G := Nat.card_pos
  rw [class_factor y] at hp
  exact ⟨Nat.pos_of_mul_pos_right hp, ⟨_, class_factor y⟩⟩

private theorem support_subset (G : Type*) [Group G] [Finite G] :
    classSizePrimes G ⊆ ((Nat.card G).primeFactors : Set ℕ) := by
  rintro p ⟨hp,y,hy⟩
  have hg : 0 < Nat.card G := Nat.card_pos
  exact Nat.mem_primeFactors.mpr
    ⟨hp, hy.trans (ncard_conjClass_dvd_card G y).2, hg.ne'⟩

private theorem support_finite (G : Type*) [Group G] [Finite G] :
    (classSizePrimes G).Finite :=
  (Finset.finite_toSet _).subset (support_subset G)

/-- Empty class-prime support characterizes commutativity. -/
theorem ncard_classSizePrimes_eq_zero_iff_comm (G : Type*) [Group G] [Finite G] :
    (classSizePrimes G).ncard = 0 ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    apply (class_one b).mp
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    have hs : ({p} : Set ℕ) ⊆ classSizePrimes G :=
      Set.singleton_subset_iff.mpr ⟨hp,b,hd⟩
    have hc := Set.ncard_le_ncard hs (support_finite G)
    simp [h] at hc
  · intro h
    have he : classSizePrimes G = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hp,y,hy⟩
      rw [(class_one y).mpr (fun a => h a y)] at hy
      exact hp.not_dvd_one hy
    simp [he]

/-- The class-prime support lies in the prime support of the group order. -/
theorem ncard_classSizePrimes_le_card_primeFactors (G : Type*) [Group G] [Finite G] :
    (classSizePrimes G).ncard ≤ (Nat.card G).primeFactors.card := by
  simpa using Set.ncard_le_ncard (support_subset G) (Finset.finite_toSet _)

/-- Moretó's inequality for groups with at most three order primes. -/
theorem kourovka_14_65.variants.card_primeFactors_le_three
    (G : Type) [Group G] [Finite G] (hω : (Nat.card G).primeFactors.card ≤ 3) :
    ∃ x : G,
      {p : ℕ | p.Prime ∧ ∃ y : G, p ∣ (ConjClasses.mk y).carrier.ncard}.ncard ≤
        3 * (ConjClasses.mk x).carrier.ncard.primeFactors.card := by
  classical
  change ∃ x : G, (classSizePrimes G).ncard ≤
    3 * (ConjClasses.mk x).carrier.ncard.primeFactors.card
  by_cases he : classSizePrimes G = ∅
  · exact ⟨1, by simp [he]⟩
  obtain ⟨p,hp,y,hy⟩ := Set.nonempty_iff_ne_empty.mpr he
  have hm : p ∈ (ConjClasses.mk y).carrier.ncard.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hy, (ncard_conjClass_dvd_card G y).1.ne'⟩
  have hc := Finset.card_pos.mpr ⟨p,hm⟩
  refine ⟨y, ((ncard_classSizePrimes_le_card_primeFactors G).trans hω).trans ?_⟩
  simpa using Nat.mul_le_mul_left 3 hc

section

variable {G : Type*} [Group G] [Finite G]

private theorem sylow_normal (hG : Group.IsNilpotent G)
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) :
    (P : Subgroup G).Normal := by
  have h := ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 4).mp hG
  first
  | exact h p P
  | exact h p hp P
  | exact h p hp.out P
  | exact h P
  | exact h hp.out P
  | exact @h p hp P

private theorem sylow_moves {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (y : G) (hd : p ∣ (ConjClasses.mk y).carrier.ncard) :
    ∃ a : G, a ∈ (P : Subgroup G) ∧ a * y ≠ y * a := by
  by_contra! h
  have hl : (P : Subgroup G) ≤ cent y := fun a ha => h a ha
  have hi : (cent y).index = (ConjClasses.mk y).carrier.ncard := by
    apply Nat.eq_of_mul_eq_mul_right
      (show 0 < Nat.card (cent y) from Nat.card_pos)
    rw [Subgroup.index_mul_card, ← class_factor y]
  have hd' : p ∣ (cent y).index := hi.symm ▸ hd
  exact P.not_dvd_index (hd'.trans (Subgroup.index_dvd_of_le hl))

private theorem sylow_fixes (hG : Group.IsNilpotent G)
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (y : G)
    (hd : ¬ p ∣ (ConjClasses.mk y).carrier.ncard) :
    ∀ a : G, a ∈ (P : Subgroup G) → a * y = y * a := by
  classical
  let A : Subgroup G := P
  let S := (ConjClasses.mk y).carrier
  have hA : IsPGroup p A := by
    first | exact P.isPGroup' | exact P.isPGroup
  have hn : A.Normal := sylow_normal hG P
  let act : A → S → S := fun a z =>
    ⟨a.val * z.val * a.val⁻¹, by
      obtain ⟨t,ht⟩ := (memClass y z.val).mp z.property
      apply (memClass y _).mpr
      exact ⟨a.val * t, by simp only [mul_assoc, inv_mul_cancel_left, ht]⟩⟩
  letI : MulAction A S :=
    { smul := act
      one_smul := by
        intro z
        apply Subtype.ext
        change (1 : G) * z.val * (1 : G)⁻¹ = z.val
        simp
      mul_smul := by
        intro a b z
        apply Subtype.ext
        change (a.val * b.val) * z.val * (a.val * b.val)⁻¹ =
          a.val * (b.val * z.val * b.val⁻¹) * a.val⁻¹
        simp only [mul_inv_rev, mul_assoc] }
  have hd' : ¬ p ∣ Nat.card S := by
    first | exact hd | simpa [S] using hd
  have hf : ∃ z : S, ∀ a : A, a • z = z := by
    first
    | exact hA.nonempty_fixed_point_of_prime_not_dvd_card hd'
    | exact hA.nonempty_fixed_point_of_prime_not_dvd_card S hd'
    | have hm : Nat.card S ≡ Nat.card (MulAction.fixedPoints A S) [MOD p] := by
        first
        | exact hA.card_modEq_card_fixedPoints S
        | exact hA.card_modEq_card_fixedPoints (α := S)
        | exact hA.card_modEq_card_fixedPoints
      by_contra hn
      have he : MulAction.fixedPoints A S = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hn ⟨z, hz⟩
      rw [he] at hm
      have hz : Nat.card (↥(∅ : Set S)) = 0 := by simp
      rw [hz] at hm
      exact hd' (Nat.modEq_zero_iff_dvd.mp hm)
  obtain ⟨z,hz⟩ := hf
  obtain ⟨t,ht⟩ := (memClass y z.val).mp z.property
  intro a ha
  let b : A := ⟨t * a * t⁻¹, hn.conj_mem a ha t⟩
  have hb := congrArg Subtype.val (hz b)
  change t * a * t⁻¹ * z.val * (t * a * t⁻¹)⁻¹ = z.val at hb
  rw [mul_inv_eq_iff_eq_mul] at hb
  have h := congrArg (fun u : G => u * t) hb
  simp only [mul_assoc, ← ht, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h
  rw [← mul_assoc z.val t a, ← ht, mul_assoc t y a] at h
  exact mul_left_cancel h

private theorem sylow_comm (hG : Group.IsNilpotent G)
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (P : Sylow p G) (Q : Sylow q G) (hne : p ≠ q)
    (a b : G) (ha : a ∈ (P : Subgroup G)) (hb : b ∈ (Q : Subgroup G)) :
    a * b = b * a := by
  let A : Subgroup G := P
  let B : Subgroup G := Q
  have hA : A.Normal := sylow_normal hG P
  have hB : B.Normal := sylow_normal hG Q
  have hpA : IsPGroup p A := by
    first | exact P.isPGroup' | exact P.isPGroup
  have hqB : IsPGroup q B := by
    first | exact Q.isPGroup' | exact Q.isPGroup
  let c := a * b * a⁻¹ * b⁻¹
  have hca : c ∈ A := by
    have h := A.mul_mem ha (hA.conj_mem a⁻¹ (A.inv_mem ha) b)
    simpa only [c, mul_assoc] using h
  have hcb : c ∈ B :=
    B.mul_mem (hB.conj_mem b hb a) (B.inv_mem hb)
  obtain ⟨m,hm⟩ := hpA ⟨c,hca⟩
  obtain ⟨n,hn⟩ := hqB ⟨c,hcb⟩
  have hm' : c ^ (p ^ m) = 1 :=
    congrArg (fun u : A => (u : G)) hm
  have hn' : c ^ (q ^ n) = 1 :=
    congrArg (fun u : B => (u : G)) hn
  have hc : Nat.Coprime (p ^ m) (q ^ n) :=
    (((Nat.coprime_primes hp.out hq.out).mpr hne).pow_left m).pow_right n
  have ht : c = 1 := by
    apply orderOf_eq_one_iff.mp
    apply Nat.dvd_one.mp
    rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm')
      (orderOf_dvd_of_pow_eq_one hn')
  change a * b * a⁻¹ * b⁻¹ = 1 at ht
  rw [mul_inv_eq_iff_eq_mul, one_mul, mul_inv_eq_iff_eq_mul] at ht
  exact ht

private theorem exclusive_mul (hG : Group.IsNilpotent G)
    {p : ℕ} (hp : p.Prime) (x z : G)
    (h : (p ∣ (ConjClasses.mk x).carrier.ncard ∧
          ¬ p ∣ (ConjClasses.mk z).carrier.ncard) ∨
         (¬ p ∣ (ConjClasses.mk x).carrier.ncard ∧
          p ∣ (ConjClasses.mk z).carrier.ncard)) :
    p ∣ (ConjClasses.mk (x * z)).carrier.ncard := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.choice inferInstance
  by_contra hn
  have hf := sylow_fixes hG P (x * z) hn
  rcases h with ⟨hx,hz⟩ | ⟨hx,hz⟩
  · obtain ⟨a,ha,hne⟩ := sylow_moves P x hx
    have he := hf a ha
    have hc := sylow_fixes hG P z hz a ha
    rw [← mul_assoc, mul_assoc x z a, ← hc, ← mul_assoc x a z] at he
    exact hne (mul_right_cancel he)
  · obtain ⟨a,ha,hne⟩ := sylow_moves P z hz
    have he := hf a ha
    have hc := sylow_fixes hG P x hx a ha
    rw [← mul_assoc, hc, mul_assoc x a z, mul_assoc x z a] at he
    exact hne (mul_left_cancel he)

private theorem realize_support (hG : Group.IsNilpotent G)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p ∈ classSizePrimes G) :
    ∃ x : G, ∀ p ∈ s, p ∣ (ConjClasses.mk x).carrier.ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert p s hps ih =>
    obtain ⟨x,hx⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    by_cases hpx : p ∣ (ConjClasses.mk x).carrier.ncard
    · refine ⟨x, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpx
      · exact hx q hq
    obtain ⟨hp,y,hy⟩ := hs p (Finset.mem_insert_self _ _)
    letI : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := Classical.choice inferInstance
    obtain ⟨z,hz,hzy⟩ := sylow_moves P y hy
    have only : ∀ q : ℕ, q.Prime →
        q ∣ (ConjClasses.mk z).carrier.ncard → q = p := by
      intro q hq hd
      letI : Fact q.Prime := ⟨hq⟩
      let Q : Sylow q G := Classical.choice inferInstance
      obtain ⟨a,ha,hne⟩ := sylow_moves Q z hd
      by_contra hqp
      exact hne (sylow_comm hG Q P hqp a z ha hz)
    have hn : (ConjClasses.mk z).carrier.ncard ≠ 1 := by
      intro he
      exact hzy (((class_one z).mp he y).symm)
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
    have hpz : p ∣ (ConjClasses.mk z).carrier.ncard := by
      rwa [← only q hq hd]
    refine ⟨x * z, fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact exclusive_mul hG hp x z (Or.inr ⟨hpx,hpz⟩)
    · have hpr : r.Prime := (hs r (Finset.mem_insert_of_mem hr)).1
      have hnr : ¬ r ∣ (ConjClasses.mk z).carrier.ncard := by
        intro hd'
        exact hps ((only r hpr hd') ▸ hr)
      exact exclusive_mul hG hpr x z (Or.inl ⟨hx r hr,hnr⟩)

end

/-- A single class realizes every class prime of a finite nilpotent group. -/
theorem kourovka_14_65.variants.nilpotent_strong
    (G : Type) [Group G] [Finite G] (hG : Group.IsNilpotent G) :
    ∃ x : G,
      {p : ℕ | p.Prime ∧ ∃ y : G, p ∣ (ConjClasses.mk y).carrier.ncard}.ncard ≤
        (ConjClasses.mk x).carrier.ncard.primeFactors.card := by
  classical
  let s := (support_finite G).toFinset
  have hs : ∀ p ∈ s, p ∈ classSizePrimes G := by
    intro p hp
    simpa [s] using hp
  obtain ⟨x,hx⟩ := realize_support hG s hs
  have hsub : classSizePrimes G ⊆
      ((ConjClasses.mk x).carrier.ncard.primeFactors : Set ℕ) := by
    intro p hp
    have hm : p ∈ s := by simpa [s] using hp
    exact Nat.mem_primeFactors.mpr
      ⟨hp.1, hx p hm, (ncard_conjClass_dvd_card G x).1.ne'⟩
  refine ⟨x, ?_⟩
  change (classSizePrimes G).ncard ≤ _
  simpa using Set.ncard_le_ncard hsub (Finset.finite_toSet _)

/-- Moretó's inequality for finite nilpotent groups. -/
theorem kourovka_14_65.variants.nilpotent
    (G : Type) [Group G] [Finite G] (hG : Group.IsNilpotent G) :
    ∃ x : G,
      {p : ℕ | p.Prime ∧ ∃ y : G, p ∣ (ConjClasses.mk y).carrier.ncard}.ncard ≤
        3 * (ConjClasses.mk x).carrier.ncard.primeFactors.card := by
  obtain ⟨x,hx⟩ := kourovka_14_65.variants.nilpotent_strong G hG
  exact ⟨x, by omega⟩

private theorem class_prod {G H : Type*} [Group G] [Group H]
    (x : G) (y : H) :
    (ConjClasses.mk (x,y)).carrier.ncard =
      (ConjClasses.mk x).carrier.ncard * (ConjClasses.mk y).carrier.ncard := by
  let S := (ConjClasses.mk (x,y)).carrier
  let T := (ConjClasses.mk x).carrier
  let U := (ConjClasses.mk y).carrier
  have hm (z : G × H) : z ∈ S ↔ z.1 ∈ T ∧ z.2 ∈ U := by
    dsimp only [S,T,U]
    rw [memClass, memClass, memClass]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨⟨a.1,congrArg Prod.fst ha⟩,⟨a.2,congrArg Prod.snd ha⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨(a,b), Prod.ext ha hb⟩
  let e : S ≃ T × U :=
    { toFun := fun z =>
        (⟨z.val.1, ((hm z.val).mp z.property).1⟩,
         ⟨z.val.2, ((hm z.val).mp z.property).2⟩)
      invFun := fun z =>
        ⟨(z.1.val,z.2.val), (hm _).mpr ⟨z.1.property,z.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_prod] at h
  first | exact h | simpa [S,T,U] using h

/-- Moretó's inequality is preserved by direct products of coprime orders. -/
theorem kourovka_14_65.variants.coprime_prod
    (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H))
    (hG : ∃ x : G,
      {p : ℕ | p.Prime ∧ ∃ y : G, p ∣ (ConjClasses.mk y).carrier.ncard}.ncard ≤
        3 * (ConjClasses.mk x).carrier.ncard.primeFactors.card)
    (hH : ∃ x : H,
      {p : ℕ | p.Prime ∧ ∃ y : H, p ∣ (ConjClasses.mk y).carrier.ncard}.ncard ≤
        3 * (ConjClasses.mk x).carrier.ncard.primeFactors.card) :
    ∃ z : G × H,
      {p : ℕ | p.Prime ∧ ∃ w : G × H, p ∣ (ConjClasses.mk w).carrier.ncard}.ncard ≤
        3 * (ConjClasses.mk z).carrier.ncard.primeFactors.card := by
  classical
  obtain ⟨x,hx⟩ := hG
  obtain ⟨y,hy⟩ := hH
  let A := (ConjClasses.mk x).carrier.ncard.primeFactors
  let B := (ConjClasses.mk y).carrier.ncard.primeFactors
  have hsub : classSizePrimes (G × H) ⊆
      classSizePrimes G ∪ classSizePrimes H := by
    rintro p ⟨hp,⟨a,b⟩,hd⟩
    rw [class_prod] at hd
    rcases hp.dvd_mul.mp hd with ha | hb
    · exact Or.inl ⟨hp,a,ha⟩
    · exact Or.inr ⟨hp,b,hb⟩
  have hu : (classSizePrimes (G × H)).ncard ≤
      (classSizePrimes G).ncard + (classSizePrimes H).ncard := by
    apply (Set.ncard_le_ncard hsub
      ((support_finite G).union (support_finite H))).trans
    exact Set.ncard_union_le _ _
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p ha hb
    obtain ⟨hp,hpa,_⟩ := Nat.mem_primeFactors.mp ha
    obtain ⟨_,hpb,_⟩ := Nat.mem_primeFactors.mp hb
    apply hp.not_dvd_one
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd
      (hpa.trans (ncard_conjClass_dvd_card G x).2)
      (hpb.trans (ncard_conjClass_dvd_card H y).2)
  have hAB : A ∪ B ⊆ (ConjClasses.mk (x,y)).carrier.ncard.primeFactors := by
    intro p hp
    have hn := (ncard_conjClass_dvd_card (G × H) (x,y)).1.ne'
    apply Nat.mem_primeFactors.mpr
    rcases Finset.mem_union.mp hp with ha | hb
    · obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp ha
      refine ⟨hpr, ?_, hn⟩
      rw [class_prod]
      exact hd.trans (dvd_mul_right _ _)
    · obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hb
      refine ⟨hpr, ?_, hn⟩
      rw [class_prod]
      exact hd.trans (dvd_mul_left _ _)
  have hc := Finset.card_le_card hAB
  rw [Finset.card_union_of_disjoint hdis] at hc
  change (classSizePrimes G).ncard ≤ 3 * A.card at hx
  change (classSizePrimes H).ncard ≤ 3 * B.card at hy
  refine ⟨(x,y), ?_⟩
  change (classSizePrimes (G × H)).ncard ≤ _
  exact hu.trans ((Nat.add_le_add hx hy).trans
    (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 3 hc))

end Kourovka.«14.65»
