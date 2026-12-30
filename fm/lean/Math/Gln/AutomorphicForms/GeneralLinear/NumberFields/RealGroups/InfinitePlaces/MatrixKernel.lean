import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps

open Matrix MeasureTheory

namespace GeneralLinearForms.Link.A
open GeneralLinearForms.GodementJacquet GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Main.Top
open FormsAsCovers.Infinity FormsAsCovers.Infinity.True.ResonantSeries

theorem s_ker : St_ker := by
  intro n
  obtain ⟨ν, h1, h2, h3, h4⟩ := s_ArchimedeanWhittakerIntegrals_St_hg ℂ volume inferInstance n
  refine ⟨ν, ⟨h1, h2, h3⟩, fun b hb => ?_⟩
  let c : GL (Fin n) ℂ → ℂ := fun g => b (e g) * (md (of (e g)).det : ℂ) ^ n
  have c1 : Continuous c := (hb.smooth.continuous.comp emb.continuous).mul
    ((Complex.continuous_ofReal.comp ((cont_det.comp emb.continuous).norm.pow _)).pow n)
  have c2 : HasCompactSupport c := by
    refine HasCompactSupport.intro (K := e ⁻¹' tsupport b) (emb.isInducing.isCompact_preimage' hb.compact fun x hx => ⟨toGL x, mat_toGL (hb.inside hx)⟩) fun g hg => ?_
    simp only [c, image_eq_zero_of_notMem_tsupport hg, zero_mul]
  refine ⟨fun g => c g⁻¹, ⟨c1.comp continuous_inv, c2.comp_homeomorph (Homeomorph.inv _)⟩, fun F _ => ?_⟩
  rw [← integral_inv_eq_self _ ν, ← (h4 _).2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : IsUnit (of x)
  · obtain ⟨g, rfl⟩ : ∃ g, e g = x := ⟨hx.unit, rfl⟩
    have e1 : hx.unit = g := Units.ext rfl
    have e2 : toGL (e g) = g := toGL_mat g
    have e3 : (md (of (e g)).det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero _ (norm_ne_zero_iff.2 ((isUnit_iff_isUnit_det _).1 hx).ne_zero))
    simp only [ex0, dite_eq_left hx, e1, e2, inv_inv, c]
    field_simp
  · have : b x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨toGL x, congrArg of (mat_toGL (hb.inside h))⟩
    simp only [ex0, dite_eq_right hx, this, zero_mul, zero_div]

end GeneralLinearForms.Link.A
