import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

theorem GrdNineDChooseA_avoid {K σ : Type} [Field K] [Infinite K] (Φ : MvPolynomial σ K)
    (h : Φ ≠ 0) : ∃ x : σ → K, eval x Φ ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h (MvPolynomial.funext fun x => by simp [hc x])

theorem GrdNineDChooseA_cong {L R σ : Type} [Field L] [CommRing R] (V : ValuationSubring L)
    (ψ : R →+* V) (Φ : MvPolynomial σ R) (a b : σ → V)
    (h : ∀ i, a i - b i ∈ IsLocalRing.maximalIdeal V) :
    IsLocalRing.residue V (eval₂ ψ a Φ) = IsLocalRing.residue V (eval₂ ψ b Φ) := by
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  funext i
  have := (IsLocalRing.residue_eq_zero_iff _).2 (h i)
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem GrdNineDChooseA_lift {K σ : Type} [Field K] (O : ValuationSubring K)
    (Φ : MvPolynomial σ K) (h : Φ ≠ 0) :
    ∃ (Ψ : MvPolynomial σ O) (c : K), c ≠ 0 ∧ Ψ.map (algebraMap O K) = C c * Φ ∧
      Ψ.map (IsLocalRing.residue O) ≠ 0 := by
  classical
  have hne : Φ.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact h
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image Φ.support (fun m => O.valuation (Φ.coeff m)) hne
  have h0 : Φ.coeff m₀ ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 hm₀
  set c := (Φ.coeff m₀)⁻¹ with hc
  have hmem : ∀ m, c * Φ.coeff m ∈ O := by
    intro m
    by_cases hm : m ∈ Φ.support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, hc, map_inv₀]
      have hv : O.valuation (Φ.coeff m₀) ≠ 0 := by simpa using h0
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 hv), mul_one]
      exact hmax m hm
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, mul_zero]; exact O.zero_mem
  let Ψ : MvPolynomial σ O := ∑ m ∈ Φ.support, monomial m ⟨c * Φ.coeff m, hmem m⟩
  have hΨ : Ψ.map (algebraMap O K) = C c * Φ := by
    simp only [Ψ, map_sum, map_monomial]
    conv_rhs => rw [Φ.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C_mul_monomial]
    rfl
  refine ⟨Ψ, c, inv_ne_zero h0, hΨ, ?_⟩
  intro hz
  have h1 : (Ψ.map (algebraMap O K)).coeff m₀ = 1 := by
    rw [hΨ, CompatibilityTheory.MvPolynomial.coeff_C_mul, hc, inv_mul_cancel₀ h0]
  rw [CompatibilityTheory.MvPolynomial.coeff_map] at h1
  have h2 : Ψ.coeff m₀ = 1 := by
    apply Subtype.ext
    simpa using h1
  have h3 := congrArg (fun P => P.coeff m₀) hz
  simp only [CompatibilityTheory.MvPolynomial.coeff_map, h2, map_one, CompatibilityTheory.MvPolynomial.coeff_zero] at h3
  exact one_ne_zero h3

end G
end PadicSections
