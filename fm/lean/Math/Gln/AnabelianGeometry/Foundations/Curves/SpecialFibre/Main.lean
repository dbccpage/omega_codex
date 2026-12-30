import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.ClearingDenominators
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem val_red_specialFibrePointHom_of_samePoint (hM1 : M1) {w w' : M.SpecialFibrePlace} (hs : M.SameChartValues w w') (x : IntegralClosureSubalgebra.I b (M.ch w)) :
    Val w'.2 (M.red w'.1 x.1) (specialFibrePointHom M hM1 w x) := by
  obtain ⟨c, h1, h2⟩ := hs x.1 x.2
  rw [val_uniq h1 (val_red_specialFibrePointHom M hM1 w x)] at h2; exact h2
theorem specialFibre_maximum_principle (hM1 : M1) (w : M.SpecialFibrePlace) (a : F) (H1 : ∀ Q, M.PlaceReducesTo₂ Q w → a ∈ Q.1) (H2 : ∀ w', M.SameChartValues w w' → a ∈ M.V w'.1) :
    ∃ c, (∀ w', M.SameChartValues w w' → Val w'.2 (M.red w'.1 a) c) ∧ ∀ Q, M.PlaceReducesTo₂ Q w → ∃ c' : b.O, Val Q a c'.1 ∧ b.r c' = c := by
  by_cases ha : a = 0
  · refine ⟨0, fun w' _ => ?_, fun Q _ => ⟨0, ?_, map_zero _⟩⟩
    · rw [ha, red_zero]; unfold Val PadicSections.V.IsValueAtPlace; simp
    · rw [ha]; unfold Val PadicSections.V.IsValueAtPlace; simp
  obtain ⟨e, he0, hea⟩ := ex_e M hM1 w ha H1 H2
  set ea : IntegralClosureSubalgebra.I b (M.ch w) := ⟨e.1 * a, hea⟩
  refine ⟨specialFibrePointHom M hM1 w ea * (specialFibrePointHom M hM1 w e)⁻¹, fun w' hs => ?_, fun Q hQ => ?_⟩
  · have hv1 := val_red_specialFibrePointHom_of_samePoint M hM1 hs e
    have hv2 := val_red_specialFibrePointHom_of_samePoint M hM1 hs ea
    have hm := mem_of_val' hv1
    have hne : M.red w'.1 e.1 ≠ 0 := fun h => by
      have := val_one hv1 he0; rw [h, map_zero] at this; exact zero_ne_one this
    have hinv : (M.red w'.1 e.1)⁻¹ ∈ w'.2.1 :=
      (w'.2.1.valuation_le_one_iff _).1 (by rw [map_inv₀, val_one hv1 he0, inv_one])
    have h3 := val_mul hv2 (val_inv hv1 he0 hinv) hinv
    have hred : M.red w'.1 ea.1 = M.red w'.1 e.1 * M.red w'.1 a :=
      IntegralClosureSubalgebra.red_mul (itV M hM1 (chart_eq_parameter_or_inv M w) e.2 w'.1) (H2 w' hs)
    rw [hred, mul_comm (M.red w'.1 e.1), mul_assoc, mul_inv_cancel₀ hne, mul_one] at h3
    exact h3
  · obtain ⟨ce, hqe, hwe⟩ := hQ e.1 e.2
    obtain ⟨cea, hqea, hwea⟩ := hQ ea.1 ea.2
    have hre : b.r ce = specialFibrePointHom M hM1 w e := val_uniq hwe (val_red_specialFibrePointHom M hM1 w e)
    have hrea : b.r cea = specialFibrePointHom M hM1 w ea := val_uniq hwea (val_red_specialFibrePointHom M hM1 w ea)
    have := b.ok.1.2.2
    obtain ⟨hce0, hcei⟩ := unit_inv (isUnit_of_map_unit b.r ce (by rw [hre]; exact isUnit_iff_ne_zero.2 he0))
    have hinvQ : e.1⁻¹ ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 (by rw [map_inv₀, val_one hqe hce0, inv_one])
    have he1 : e.1 ≠ 0 := fun h => by
      have := val_one hqe hce0; rw [h, map_zero] at this; exact zero_ne_one this
    refine ⟨cea * ⟨ce.1⁻¹, hcei⟩, ?_, ?_⟩
    · have h3 := val_mul hqea (val_inv hqe hce0 hinvQ) hinvQ
      have : ea.1 * e.1⁻¹ = a := by
        show e.1 * a * e.1⁻¹ = a; field_simp
      rw [this] at h3; exact h3
    · have hu1 : ce * ⟨ce.1⁻¹, hcei⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hce0)
      have h4 := congrArg b.r hu1
      rw [map_mul, map_one, hre] at h4
      rw [map_mul, hrea, eq_inv_of_mul_eq_one_right h4]
end M
end ValuationChartEvaluation
theorem specialFibre_of_integralModelBasis (hM1 : M1) : M2 := by
  intro l _ Ω κ F _ _ _ _ b M
  exact ⟨ValuationChartEvaluation.Sm_equivalence M hM1, ValuationChartEvaluation.cl2 M hM1, fun w => ⟨ValuationChartEvaluation.exists_place_over_special_point M hM1 w, fun Q w' h => ValuationChartEvaluation.place_over_iff_samePoint M h w',
    fun a H1 H2 => ValuationChartEvaluation.specialFibre_maximum_principle M hM1 w a H1 H2⟩⟩
end PadicSections.G.LocalCurveModels
