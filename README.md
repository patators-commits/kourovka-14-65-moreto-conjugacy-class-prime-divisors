# Moretó's Conjugacy-Class Prime-Divisors Conjecture (`Kourovka Notebook 14.65`, `1999`): Strong $1\cdot\sigma(G)$ Nilpotent Theorem, $\omega(|G|) \le 3$ Closure, and $7$-Theorem Monolith

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25827734.svg)](https://doi.org/10.5281/zenodo.25827734)
[![arXiv 2612.50106](https://img.shields.io/badge/arXiv-2612.50106_%5Bmath.CO%2C_math.GR%5D-b31b1b)](https://arxiv.org/abs/2612.50106)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked `Lean 4.37.1` + `Mathlib v4.37.1` formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, `~2.1 s` compile time) in the verbatim `(ConjClasses.mk y).carrier.ncard` framework of `FormalConjectures/Kourovka/14_65.lean`:

1. **`kourovka_14_65.variants.nilpotent_strong` & `nilpotent`:** Character-free proof via Sylow fixed-point XOR multiplication (`exclusive_mul`) that every finite nilpotent group possesses a single conjugacy class divisible by **every** prime in $\rho(G)$ ($|\rho(G)| \le \sigma(G) \le 3\sigma(G)$).
2. **`kourovka_14_65.variants.card_primeFactors_le_three` & `coprime_prod`:** Unconditional resolution of Moretó's (`1999`) conjecture for all finite groups with $\omega(|G|) \le 3$ and multiplicative closure under coprime direct products $G \times H$.
3. **`ncard_conjClass_dvd_card`, `ncard_classSizePrimes_le_card_primeFactors`, & `ncard_classSizePrimes_eq_zero_iff_comm`:** Orbit-stabilizer divisibility $|x^G| \mid |G|$, prime-support bound $|\rho(G)| \le \omega(|G|)$, and abelian characterization $\rho(G) = \emptyset \iff G$ is commutative.

- **Author:** Aleksei Voskresenskii (`ORCID 0009-0001-8385-9704`)
- **Theoretical Anchor (`L1`):** A. Voskresenskii, *Action Sufficiency, Resource Economy, and Distributed Intelligence*, Zenodo (`10.5281/zenodo.25601138`, 2026).

## Independent 3-Kernel Verification

- Verified across `Lean v4.37.1`, `NanoDa`, and `con-ron` via `./scripts/verify-comparator.sh` (compatible with the [Palomar Registry](https://submit.palomar-registry.org/)).

## Consolidated arXiv Preprint

- A. Voskresenskii, *Disproof of Sun's Disjoint Cosets Conjecture and Eight Further Machine-Verified Results on the Kourovka Notebook*, [`arXiv:2612.50106 [math.CO, math.GR]`](https://arxiv.org/abs/2612.50106) · [CERN Zenodo DOI `10.5281/zenodo.25827960`](https://doi.org/10.5281/zenodo.25827960).
