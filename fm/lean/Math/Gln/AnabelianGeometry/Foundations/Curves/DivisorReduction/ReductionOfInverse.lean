import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ChartStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.FrobeniusResidue
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.UniformizerPolynomial
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section RDbL
variable {K L : Type} [Field K] [Field L] [Algebra K L]
theorem valuation_algebraMap_const_eq_one₃ (W : HPlace K L) {c : K} (hc : c ≠ 0) : W.1.valuation (algebraMap K L c) = 1 := by
  have h1 : W.1.valuation (algebraMap K L c) ≤ 1 := (W.1.valuation_le_one_iff _).2 (W.2.1 c)
  have h2 : W.1.valuation (algebraMap K L c⁻¹) ≤ 1 := (W.1.valuation_le_one_iff _).2 (W.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : 0 < W.1.valuation (algebraMap K L c) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)
theorem val_place_unique (W : HPlace K L) {x : L} {c c' : K} (h : Val W x c) (h' : Val W x c') : c = c' := by
  by_contra hne
  have hs : W.1.valuation (algebraMap K L (c' - c)) < 1 := by
    have e : algebraMap K L (c' - c) = (x - algebraMap K L c) - (x - algebraMap K L c') := by rw [map_sub]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  rw [valuation_algebraMap_const_eq_one₃ W (sub_ne_zero.2 (Ne.symm hne))] at hs
  exact lt_irrefl _ hs
theorem valuation_eq_one_of_val_ne_zero (W : HPlace K L) {x : L} {c : K} (hc : c ≠ 0) (h : Val W x c) : W.1.valuation x = 1 := by
  have h1 := valuation_algebraMap_const_eq_one₃ W hc
  have e : W.1.valuation x = W.1.valuation (algebraMap K L c) :=
    Valuation.map_eq_of_sub_lt _ (by rw [h1]; exact h)
  rw [e, h1]
theorem eq_zero_of_valuation_unif_zpow_eq_one {W : HPlace K L} {t : L} (ht : IsUnif W t) {a : ℤ} (h : W.1.valuation t ^ a = 1) : a = 0 := by
  have h0 : W.1.valuation t ^ a = W.1.valuation t ^ (0 : ℤ) := by rw [h, zpow_zero]
  exact le_antisymm ((valuation_zpow_le_zpow_iff_of_isUnif₂ ht 0 a).1 h0.ge) ((valuation_zpow_le_zpow_iff_of_isUnif₂ ht a 0).1 h0.le)
end RDbL

section RDbK2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem model_red_zero (M : GaussModel b F) (i : Fin M.n) : M.red i 0 = 0 := by
  rw [GaussModel.red, dif_pos (zero_mem _)]; exact map_zero _
theorem model_red_one (M : GaussModel b F) (i : Fin M.n) : M.red i 1 = 1 := by
  rw [GaussModel.red, dif_pos (one_mem _)]; exact map_one _
theorem inv_mem_and_red_inv (M : GaussModel b F) (i : Fin M.n) {x : F} (hx : x ∈ M.V i) (h0 : M.red i x ≠ 0) :
    x⁻¹ ∈ M.V i ∧ M.red i x⁻¹ = (M.red i x)⁻¹ := by
  have hx0 : x ≠ 0 := fun e => h0 (by rw [e, model_red_zero])
  have hi : x⁻¹ ∈ M.V i := by
    by_contra hn
    have hlt : (M.V i).valuation x < 1 := (valuation_lt_one_iff_mem_and_inv_notMem (M.V i) x hx0).2 ⟨hx, hn⟩
    have hmax : (⟨x, hx⟩ : M.V i) ∈ IsLocalRing.maximalIdeal (M.V i) := ((M.V i).valuation_lt_one_iff _).2 hlt
    have hR : M.red i x = M.R i ⟨x, hx⟩ := dif_pos hx
    have hu : IsUnit (M.R i ⟨x, hx⟩) := by rw [← hR]; exact h0.isUnit
    have := (M.rd i).2.1
    exact hmax (isUnit_of_map_unit (M.R i) _ hu)
  refine ⟨hi, ?_⟩
  have e := PowerSeriesOnDisc.red_mul hx hi
  rw [mul_inv_cancel₀ hx0, model_red_one] at e
  exact (eq_inv_of_mul_eq_one_right e.symm)
end RDbK2
end PadicSections.G.LocalCurveModels
