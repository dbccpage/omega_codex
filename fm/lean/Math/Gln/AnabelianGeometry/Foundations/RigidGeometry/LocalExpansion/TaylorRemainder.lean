import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ReductionValue
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.UniquePointOverDisc
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace LocalExpansionCoefficients
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F}
theorem isUnif_of_sub_zero {P : HPlace Ω F} {t : F} (h : IsUnif P (t - algebraMap Ω F 0)) : IsUnif P t := by simpa using h
section A
variable (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (hH : IsDiscParameter M k τ wj tj)
include h1 h2 hCn hH
theorem key {z : Ω} (hz : ‖b.j z‖ < 1) : ∃ P : HPlace Ω F, (∀ P', P' = P ↔ M.PlaceReducesTo₂ P' wj ∧ Val P' tj z) ∧ IsUnif P (tj - algebraMap Ω F z) :=
  LtL_D1_PtA.key h1 h2 hCn wj hH.gd hH.po hH.it hH.un hz
def P0 : HPlace Ω F := (key h1 h2 hCn hH (z := 0) (by simp)).choose
theorem P0_spec : (∀ P', P' = P0 h1 h2 hCn hH ↔ M.PlaceReducesTo₂ P' wj ∧ Val P' tj 0) ∧ IsUnif (P0 h1 h2 hCn hH) tj := by
  have h := (key h1 h2 hCn hH (z := 0) (by simp)).choose_spec
  refine ⟨h.1, ?_⟩
  exact isUnif_of_sub_zero h.2
theorem discCentre_lies_over : M.PlaceReducesTo₂ (P0 h1 h2 hCn hH) wj := (((P0_spec h1 h2 hCn hH).1 _).1 rfl).1
theorem P0_t : Val (P0 h1 h2 hCn hH) tj 0 := (((P0_spec h1 h2 hCn hH).1 _).1 rfl).2
theorem t_ne : tj ≠ 0 := fun h0 => by
  have hv := Voc_unif_ne_zero _ (P0_spec h1 h2 hCn hH).2
  exact hv ((congrArg (fun x => (P0 h1 h2 hCn hH).1.valuation x) h0).trans (map_zero _))
end A
section B
variable (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (hH : IsDiscParameter M k τ wj tj)
include hH
theorem parameter_mem_It_ch : tj ∈ IntegralOverChart b (M.ch wj) := by rw [LtL_D1_PtA.chart_eq_inv_of_reduction_not_mem hH.po]; exact hH.it
theorem t_small {P : HPlace Ω F} (hP : M.PlaceReducesTo₂ P wj) : ∃ z, ‖b.j z‖ < 1 ∧ Val P tj z := by
  obtain ⟨c, hc, hcW⟩ := hP tj (parameter_mem_It_ch hH)
  have hW0 : Val wj.2 (M.red wj.1 tj) 0 := by
    show wj.2.1.valuation (M.red wj.1 tj - algebraMap κ _ 0) < 1
    rw [map_zero, sub_zero]; exact hH.un.1
  have hr : b.r c = 0 := APEv.val_unique hcW hW0
  exact ⟨c, (PowerSeriesOnDisc.r_zero_iff c).1 hr, hc⟩
theorem t_mem {P : HPlace Ω F} (hP : M.PlaceReducesTo₂ P wj) : tj ∈ P.1 := by
  obtain ⟨z, -, hz⟩ := t_small hH hP
  exact APEv.mem_of_val hz
include h1 h2 hCn
theorem t_unit {P : HPlace Ω F} (hP : M.PlaceReducesTo₂ P wj) (hne : P ≠ P0 h1 h2 hCn hH) : P.1.valuation tj = 1 := by
  obtain ⟨z, -, hz⟩ := t_small hH hP
  have hz0 : z ≠ 0 := fun h0 => hne (((P0_spec h1 h2 hCn hH).1 P).2 ⟨hP, h0 ▸ hz⟩)
  have e : tj = (tj - algebraMap Ω F z) + algebraMap Ω F z := by ring
  have hc : P.1.valuation (algebraMap Ω F z) = 1 := Q.PoleBoundCriterion.valuation_algebraMap_eq_one₃ P hz0
  have hl : P.1.valuation (tj - algebraMap Ω F z) < P.1.valuation (algebraMap Ω F z) := by rw [hc]; exact hz
  rw [e, Valuation.map_add_eq_of_lt_right _ hl, hc]
theorem deg1 (P : HPlace Ω F) : P.deg = 1 := by
  haveI : IsAlgClosed Ω := b.ok.1.1
  exact (PadicSections.V.CBaseT_base Ω F M.ff.1).2.2.2.2.2.1 P
def valueAtDiscCentre (x : F) : Ω := if h : x ∈ (P0 h1 h2 hCn hH).1 then (GrdNineBUpVal.exists_val _ (deg1 h1 h2 hCn hH _) h).choose else 0
theorem valueAtDiscCentre_spec {x : F} (hx : x ∈ (P0 h1 h2 hCn hH).1) : Val (P0 h1 h2 hCn hH) x (valueAtDiscCentre h1 h2 hCn hH x) := by
  unfold valueAtDiscCentre
  rw [dif_pos hx]
  exact (GrdNineBUpVal.exists_val _ (deg1 h1 h2 hCn hH _) hx).choose_spec
def stp (x : F) : F := (x - algebraMap Ω F (valueAtDiscCentre h1 h2 hCn hH x)) / tj
theorem eq_valueAtDiscCentre_add_mul_quotient (x : F) : x = algebraMap Ω F (valueAtDiscCentre h1 h2 hCn hH x) + tj * stp h1 h2 hCn hH x := by
  unfold stp
  have := t_ne h1 h2 hCn hH
  field_simp
  ring
theorem isRegularOverDisc_stp {x : F} (hx : IsRegularOverDisc M wj x) : IsRegularOverDisc M wj (stp h1 h2 hCn hH x) := by
  intro P hP
  unfold stp
  rw [div_eq_mul_inv]
  by_cases hPP : P = P0 h1 h2 hCn hH
  · rw [hPP] at hP ⊢
    have hv := valueAtDiscCentre_spec h1 h2 hCn hH (hx _ hP)
    have hu := (P0_spec h1 h2 hCn hH).2
    have hle := hu.2 _ hv
    have h0 : (P0 h1 h2 hCn hH).1.valuation tj ≠ 0 := Voc_unif_ne_zero _ hu
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
    calc (P0 h1 h2 hCn hH).1.valuation (x - algebraMap Ω F (valueAtDiscCentre h1 h2 hCn hH x)) * ((P0 h1 h2 hCn hH).1.valuation tj)⁻¹
        ≤ (P0 h1 h2 hCn hH).1.valuation tj * ((P0 h1 h2 hCn hH).1.valuation tj)⁻¹ := mul_le_mul_of_nonneg_right hle zero_le
      _ = 1 := mul_inv_cancel₀ h0
  · have hT := t_unit h1 h2 hCn hH hP hPP
    have hinv : tj⁻¹ ∈ P.1 := by rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hT, inv_one]
    exact P.1.mul_mem _ _ (sub_mem (hx P hP) (P.2.1 _)) hinv
def cf (x : F) (n : ℕ) : Ω := valueAtDiscCentre h1 h2 hCn hH ((stp h1 h2 hCn hH)^[n] x)
theorem itL {x : F} (hx : IsRegularOverDisc M wj x) (n : ℕ) : IsRegularOverDisc M wj ((stp h1 h2 hCn hH)^[n] x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact isRegularOverDisc_stp h1 h2 hCn hH ih
theorem it (x : F) (N : ℕ) :
    x - ∑ n ∈ Finset.range N, algebraMap Ω F (cf h1 h2 hCn hH x n) * tj ^ n = tj ^ N * (stp h1 h2 hCn hH)^[N] x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', ← sub_sub, ih]
    have e := eq_valueAtDiscCentre_add_mul_quotient h1 h2 hCn hH ((stp h1 h2 hCn hH)^[N] x)
    unfold cf
    rw [pow_succ]
    linear_combination (tj ^ N) * e
end B
end LocalExpansionCoefficients
end PadicSections.G.LocalCurveModels
