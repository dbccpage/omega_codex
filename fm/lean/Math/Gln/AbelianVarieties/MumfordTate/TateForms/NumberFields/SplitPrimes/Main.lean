import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.PlacesAndInertia
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.SplitPrimes.CyclotomicRamified
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.SplitPrimes.Existence

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem exists_split_prime {J : Type} [Finite J] (lam : J → Qb) (inj : Function.Injective lam)
    (m : ℕ) : ∃ (p : ℕ) (_ : Fact p.Prime), m < p ∧ ∀ ι : Qb →+* PadicAlgCl p,
      (∀ x ∈ IntermediateField.adjoin ℚ (Set.range lam), ι x ∈ Set.range (algebraMap ℚ_[p] _)) ∧
      ∀ i j, i ≠ j → ‖ι (lam i) - ι (lam j)‖ = 1 :=
  exists_split_prime_norm_sub_eq_one lam inj m

theorem exists_inert_cyclotomic {p : ℕ} [Fact p.Prime] (ι : Qb →+* PadicAlgCl p)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] {d : ℕ} (hd : d ≠ 0) :
    ∃ σ : ℂ ≃+* ℂ, Inert ι σ ∧ (∀ z ∈ F, σ z = z) ∧ cyclotomicCharacter ℂ p σ ^ d ≠ 1 :=
  exists_inert_cyclotomicCharacter_pow_ne_one ι F hd

theorem cont_cyclotomic (p : ℕ) [Fact p.Prime] (ν : ℕ) : ∃ F' : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ F' ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ F', σ z = z) →
      PadicInt.toZModPow ν (cyclotomicCharacter ℂ p σ : ℤ_[p]) = 1 :=
  exists_finite_field_cyclotomicCharacter_trivial_mod p ν

theorem cyclotomic_of_inert {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : q ≠ p)
    {ι : Qb →+* PadicAlgCl q} {σ : ℂ ≃+* ℂ} (hσ : Inert ι σ) : cyclotomicCharacter ℂ p σ = 1 :=
  cyclotomicCharacter_eq_one_of_inert_ne h hσ

end MumfordTateTateForms
