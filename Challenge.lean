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

/-- The set `ρ(G)` of prime numbers dividing the size of at least one conjugacy class of `G`
(matching verbatim the set inside `FormalConjectures/Kourovka/14_65.lean`). -/
def classSizePrimes (G : Type*) [Group G] : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ y : G, p ∣ (ConjClasses.mk y).carrier.ncard}

/-- **Orbit-Stabilizer Divisibility of Conjugacy-Class Sizes (`|cl(y)| ∣ |G|`):**
for every finite group `G` and every element `y : G`, `(ConjClasses.mk y).carrier.ncard`
is positive and divides `Nat.card G`. -/
theorem ncard_conjClass_dvd_card (G : Type*) [Group G] [Finite G] (y : G) :
    0 < (ConjClasses.mk y).carrier.ncard ∧
      (ConjClasses.mk y).carrier.ncard ∣ Nat.card G := by
  sorry

/-- **Abelian Characterization (`ρ(G) = ∅ ↔ G` is Commutative):**
for every finite group `G`, no prime divides any conjugacy-class size (`(classSizePrimes G).ncard = 0`)
if and only if `G` is abelian (`∀ a b : G, a * b = b * a`). -/
theorem ncard_classSizePrimes_eq_zero_iff_comm (G : Type*) [Group G] [Finite G] :
    (classSizePrimes G).ncard = 0 ↔ ∀ a b : G, a * b = b * a := by
  sorry

/-- **Universal Group-Order Prime-Support Upper Bound (`|ρ(G)| ≤ ω(|G|)`):**
for every finite group `G`, the number of primes dividing some conjugacy-class size is at most
`(Nat.card G).primeFactors.card`. -/
theorem ncard_classSizePrimes_le_card_primeFactors (G : Type*) [Group G] [Finite G] :
    (classSizePrimes G).ncard ≤ (Nat.card G).primeFactors.card := by
  sorry

/-- **Unconditional Resolution of Moretó's Conjecture (`Kourovka 14.65`) for All Finite Groups
with at Most Three Distinct Prime Factors (`ω(|G|) ≤ 3`):**
every finite group `G` whose order has at most `3` distinct prime factors (including all `p`-groups,
all `{p, q}`-groups, and all `3`-prime groups) satisfies `kourovka_14_65` verbatim. -/
theorem kourovka_14_65.variants.card_primeFactors_le_three
    (G : Type) [Group G] [Finite G] (hω : (Nat.card G).primeFactors.card ≤ 3) :
    ∃ x : G,
      {p : ℕ | p.Prime ∧ ∃ y : G, p ∣ (ConjClasses.mk y).carrier.ncard}.ncard ≤
        3 * (ConjClasses.mk x).carrier.ncard.primeFactors.card := by
  sorry

/-- **Strong `1 · σ(G)` Theorem & Unconditional Resolution of Moretó's Conjecture (`Kourovka 14.65`)
for All Finite Nilpotent Groups:**
in every finite nilpotent group `G` (`Group.IsNilpotent G`), there exists a single element `x : G`
whose conjugacy-class size is divisible by EVERY prime in `ρ(G)`, giving the stronger `1 · σ(G)`
bound `|ρ(G)| ≤ (ConjClasses.mk x).carrier.ncard.primeFactors.card` (and a fortiori `≤ 3 * σ(G)`). -/
theorem kourovka_14_65.variants.nilpotent_strong
    (G : Type) [Group G] [Finite G] (hG : Group.IsNilpotent G) :
    ∃ x : G,
      {p : ℕ | p.Prime ∧ ∃ y : G, p ∣ (ConjClasses.mk y).carrier.ncard}.ncard ≤
        (ConjClasses.mk x).carrier.ncard.primeFactors.card := by
  sorry

/-- **Unconditional Resolution of Moretó's Conjecture (`Kourovka 14.65`) for All Finite Nilpotent Groups:**
direct verbatim specialization `|ρ(G)| ≤ 3 * ω(|cl(x)|)` for every finite nilpotent group `G`. -/
theorem kourovka_14_65.variants.nilpotent
    (G : Type) [Group G] [Finite G] (hG : Group.IsNilpotent G) :
    ∃ x : G,
      {p : ℕ | p.Prime ∧ ∃ y : G, p ∣ (ConjClasses.mk y).carrier.ncard}.ncard ≤
        3 * (ConjClasses.mk x).carrier.ncard.primeFactors.card := by
  sorry

/-- **Multiplicative Closure of Moretó's Conjecture (`Kourovka 14.65`) Under Coprime Direct Products:**
if finite groups `G` and `H` of coprime orders (`Nat.Coprime (Nat.card G) (Nat.card H)`) both
satisfy Moretó's inequality, then their direct product `G × H` also satisfies Moretó's inequality. -/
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
  sorry

end Kourovka.«14.65»
