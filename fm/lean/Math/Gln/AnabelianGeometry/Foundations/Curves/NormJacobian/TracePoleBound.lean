import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.ResidueExpansion

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

omit [IsAlgClosed k] in
theorem poleBoundResidue_trace (Y0 x : F) (j : ℕ) :
    TraceToAdjoin (k := k) Y0 (Y0 ^ j * x) = Y0 ^ j * TraceToAdjoin (k := k) Y0 x := by
  unfold TraceToAdjoin
  set K := IntermediateField.adjoin k ({Y0} : Set F)
  set y : K := ⟨Y0, IntermediateField.mem_adjoin_simple_self k Y0⟩
  have e : Y0 ^ j * x = y ^ j • x := by rw [Algebra.smul_def]; rfl
  rw [e, LinearMap.map_smul, smul_eq_mul]
  push_cast
  rfl

theorem pole_bound_of_trace_residue (hF : IsFunField k F) (Y0 : F) (hdX : KaehlerDifferential.D k F Y0 ≠ 0)
    (W : HPlace k F) (hW : IsUnif W Y0) (x : F)
    (hreg : ∀ V : HPlace k F, V ≠ W → V.1.valuation Y0 < 1 → V.1.valuation x ≤ 1)
    (P Q : k[X]) (hQ : Q.eval 0 ≠ 0)
    (hPQ : aeval Y0 Q * (Y0 * TraceToAdjoin (k := k) Y0 x) = aeval Y0 P) :
    W.1.valuation x ≤ W.1.valuation Y0 ^ (-1 : ℤ) := by
  classical
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hB := PadicSections.V.CBaseT_base k F hF
  obtain ⟨Dx, hDx⟩ := hB.2.2.1 x hx0
  have hV0 : 0 < W.1.valuation Y0 := zero_lt_iff.2 (Voc_unif_ne_zero W hW)
  have hvx := hDx W Y0 hW
  rw [hvx, zpow_le_zpow_iff_right_of_lt_one₀ hV0 hW.1]
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -Dx W - 1 := ⟨(-Dx W - 1).toNat, by omega⟩
  have hj1 : 1 ≤ j := by omega
  set h' := Y0 ^ j * x
  have hXle : ∀ V : HPlace k F, V.1.valuation Y0 < 1 → V.1.valuation (Y0 ^ j) ≤ 1 := fun V hV => by
    rw [map_pow]; exact pow_le_one₀ zero_le hV.le
  have hWunit : W.1.valuation (h' * Y0) = 1 := by
    simp only [h', map_mul, map_pow, hvx]
    rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hV0), ← zpow_add_one₀ (ne_of_gt hV0)]
    rw [show (j : ℤ) + Dx W + 1 = 0 by omega, zpow_zero]
  have hreg' : ∀ V : HPlace k F, V ≠ W → V.1.valuation Y0 < 1 → V.1.valuation h' ≤ 1 := by
    intro V hVW hV
    simp only [h', map_mul]
    exact mul_le_one' (hXle V hV) (hreg V hVW hV)
  obtain ⟨hE, hD⟩ := PadicSections.V.laurent_expansion_of_base_facts PadicSections.V.CBaseT_base
  have hTR := PadicSections.V.traceResidueOfLaurentExpansion_holds PadicSections.V.CBaseT_base hE hD
  choose r hr using PadicSections.V.exists_residue_maps k F hF
  have hyp : ∀ (V : HPlace k F) (t : F), IsUnif V t → V.1.valuation Y0 < 1 →
      ∃ u : F, (Y0 * h') • PadicSections.O.dd (k := k) Y0 = u • PadicSections.O.dd (k := k) t ∧ V.1.valuation u ≤ 1 := by
    intro V t ht hV
    obtain ⟨φ, hφ⟩ := hE k F hF V t ht
    obtain ⟨w, hw, hwc⟩ := hD k F hF V t φ hφ Y0
    have hwr : V.1.valuation w ≤ 1 := by
      rw [hφ.2.2 w]
      intro n hn
      rw [hwc n]
      rcases eq_or_lt_of_le (show n + 1 ≤ 0 by omega) with h0 | h0
      · rw [h0]; simp
      · rw [(hφ.2.2 Y0).1 hV.le (n + 1) h0, mul_zero]
    refine ⟨Y0 * h' * w, ?_, ?_⟩
    · change (Y0 * h') • KaehlerDifferential.D k F Y0 = (Y0 * h' * w) • KaehlerDifferential.D k F t
      change KaehlerDifferential.D k F Y0 = w • KaehlerDifferential.D k F t at hw
      rw [hw, smul_smul]
    · rw [map_mul]
      refine mul_le_one' ?_ hwr
      by_cases hVW : V = W
      · subst hVW; rw [mul_comm]; exact hWunit.le
      · rw [map_mul]; exact mul_le_one' hV.le (hreg' V hVW hV)
  have hid : aeval Y0 Q * (Y0 * TraceToAdjoin (k := k) Y0 h') = aeval Y0 (Polynomial.X ^ j * P) := by
    simp only [h', poleBoundResidue_trace, map_mul, map_pow, aeval_X, ← hPQ]
    ring
  obtain ⟨-, hsum⟩ := hTR k F hF Y0 h' hdX hyp r hr (Polynomial.X ^ j * P) Q hQ hid
  have hP0 : (Polynomial.X ^ j * P : k[X]).eval 0 = 0 := by
    rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  rw [hP0, zero_div] at hsum
  rw [finsum_eq_single _ W] at hsum
  · rw [finsum_eq_if, if_pos hW.1] at hsum
    exact residue_smul_D_ne_zero_of_simple_pole W (r W) (hr W) Y0 h' hW hWunit hsum
  · intro V hVW
    rw [finsum_eq_if]
    split_ifs with hV
    · exact residue_smul_D_eq_zero_of_regular V (r V) (hr V) h' Y0 (hreg' V hVW hV) hV.le
    · rfl

end G
end PadicSections
