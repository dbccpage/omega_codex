import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumsVandermonde

open Filter
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeProductsAndShifts
open GeneralLinearForms.EisensteinSums

variable {P I : Type}

theorem prodMem (ξ : I → P → ℂ) (W : Submodule ℂ (P → ℂ)) (hW : ∀ g, ∀ w ∈ W, ξ g * w ∈ W)
    {J : Type} (s : Finset J) (a b : J → I) : ∀ w ∈ W, (∏ h ∈ s, (ξ (a h) - ξ (b h))) * w ∈ W := by
  induction s using Finset.induction_on with
  | empty => intro w hw; simpa using hw
  | insert c s hc ih =>
    intro w hw
    rw [Finset.prod_insert hc, mul_assoc, sub_mul]
    exact W.sub_mem (hW _ _ (ih w hw)) (hW _ _ (ih w hw))

theorem prodMem2 (ξ : I → P → ℂ) (W : Submodule ℂ (P → ℂ)) (hW : ∀ g, ∀ w ∈ W, ξ g * w ∈ W)
    (t : Finset I) (s : I → Finset I) : ∀ w ∈ W, (∏ k ∈ t, ∏ h ∈ s k, (ξ k - ξ h)) * w ∈ W := by
  induction t using Finset.induction_on with
  | empty => intro w hw; simpa using hw
  | insert c t hc ih =>
    intro w hw
    rw [Finset.prod_insert hc, mul_assoc]
    exact prodMem ξ W hW (s c) (fun _ => c) (fun h => h) _ (ih w hw)

theorem shiftMem [Fintype I] (ξ ψ : I → P → ℂ) (W : Submodule ℂ (P → ℂ)) (hW : ∀ g, ∀ w ∈ W, ξ g * w ∈ W)
    (hz : ∀ j : ℕ, ∑ g, ξ g ^ j * ψ g ∈ W) (s : Finset I) :
    ∀ j : ℕ, ∑ g, (∏ h ∈ s, (ξ g - ξ h)) * (ξ g ^ j * ψ g) ∈ W := by
  induction s using Finset.induction_on with
  | empty => intro j; simpa using hz j
  | insert c s hc ih =>
    intro j
    have e : ∑ g, (∏ h ∈ insert c s, (ξ g - ξ h)) * (ξ g ^ j * ψ g)
        = ∑ g, (∏ h ∈ s, (ξ g - ξ h)) * (ξ g ^ (j + 1) * ψ g)
          - ξ c * ∑ g, (∏ h ∈ s, (ξ g - ξ h)) * (ξ g ^ j * ψ g) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_insert hc]; ring
    rw [e]
    exact W.sub_mem (ih (j + 1)) (hW _ _ (ih j))

theorem main : PowerSumsInInvariantSubmodule := by
  intro P I _ ξ ψ W hW hz g
  have h1 := shiftMem ξ ψ W hW hz (Finset.univ.filter (· ≠ g)) 0
  rw [Finset.sum_eq_single g] at h1
  · have e : DifferenceProduct ξ * ψ g = (∏ k ∈ Finset.univ.erase g, ∏ h ∈ Finset.univ.filter (· ≠ k), (ξ k - ξ h))
        * ((∏ h ∈ Finset.univ.filter (· ≠ g), (ξ g - ξ h)) * (ξ g ^ 0 * ψ g)) := by
      unfold DifferenceProduct
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g)]
      simp only [pow_zero, one_mul]; ring
    rw [e]
    exact prodMem2 ξ W hW _ (fun k => Finset.univ.filter (· ≠ k)) _ h1
  · intro b _ hb
    rw [Finset.prod_eq_zero (i := b) (by simp [hb]) (sub_self _), zero_mul]
  · intro h; exact absurd (Finset.mem_univ g) h

end GeneralLinearForms.Proofs₂.SatakeProductsAndShifts
