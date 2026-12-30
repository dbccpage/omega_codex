import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.ProductCorner

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TypeCharacterMultiplicative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.St_base → GeneralLinearForms.ConverseTheoremPreliminaries.St_ty2 := by
  intro hb k _ _ m v δ ϖ hm hL hϖ u x hx
  have hB := hb.bas k
  have hp := hb.psi k
  have hd : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  obtain ⟨a, ha⟩ : ∃ a : Fin m, a.val + 1 = m := ⟨⟨m - 1, by omega⟩, by simp only; omega⟩
  obtain ⟨b, hb0⟩ : ∃ b : Fin m, b.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hu : ‖u‖ = 1 := hx.1
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  refine ⟨fun u' hx' => ?_, fun u' y hy => ?_⟩
  · have hu' : ‖u'‖ = 1 := hx'.1
    have hu0' : u' ≠ 0 := norm_ne_zero_iff.1 (by rw [hu']; exact one_ne_zero)
    have hS : ‖sup 0 x + cor δ ϖ x‖ ≤ ‖δ.val‖ :=
      (um hB v _ _).trans (max_le (sup_le' hB hx) (cor_le hB hϖ hm hx ha hb0))
    have hdiff : ‖u - u'‖ < 1 := by
      have e : u - u' = (x.val a a - u') + -(x.val a a - u) := by ring
      rw [e]
      refine (um hB v _ _).trans_lt (max_lt (dg hx' a) ?_)
      rw [norm_neg]; exact dg hx a
    rw [chi_eq, chi_eq]
    have e : (sup 0 x + cor δ ϖ x) / u' =
        (sup 0 x + cor δ ϖ x) / u + (sup 0 x + cor δ ϖ x) * (u - u') / (u * u') := by
      field_simp; ring
    have h0 : psi (ev v ((sup 0 x + cor δ ϖ x) * (u - u') / (u * u'))) = 1 := by
      refine psi_small v hL ?_
      rw [norm_div, norm_mul, norm_mul, hu, hu', mul_one, div_one]
      calc ‖sup 0 x + cor δ ϖ x‖ * ‖u - u'‖ ≤ ‖δ.val‖ * ‖u - u'‖ :=
            mul_le_mul_of_nonneg_right hS (norm_nonneg _)
        _ < ‖δ.val‖ * 1 := mul_lt_mul_of_pos_left hdiff hd
        _ = ‖δ.val‖ := mul_one _
    rw [e, ev_add' hB, hp.1, h0, mul_one]
  · have hu' : ‖u'‖ = 1 := hy.1
    have hu0' : u' ≠ 0 := norm_ne_zero_iff.1 (by rw [hu']; exact one_ne_zero)
    rw [chi_eq, chi_eq, chi_eq]
    have hR : ‖(sup 0 (x * y) - u * sup 0 y - u' * sup 0 x) +
        (cor δ ϖ (x * y) - u * cor δ ϖ y - u' * cor δ ϖ x)‖ < ‖δ.val‖ :=
      (um hB v _ _).trans_lt (max_lt (sup_lt hB hx hy) (cor_lt hB hϖ hm hx hy ha hb0))
    have e : (sup 0 (x * y) + cor δ ϖ (x * y)) / (u * u') = (sup 0 x + cor δ ϖ x) / u +
        (sup 0 y + cor δ ϖ y) / u' + ((sup 0 (x * y) - u * sup 0 y - u' * sup 0 x) +
        (cor δ ϖ (x * y) - u * cor δ ϖ y - u' * cor δ ϖ x)) / (u * u') := by
      field_simp; ring
    have h0 : psi (ev v (((sup 0 (x * y) - u * sup 0 y - u' * sup 0 x) +
        (cor δ ϖ (x * y) - u * cor δ ϖ y - u' * cor δ ϖ x)) / (u * u'))) = 1 := by
      refine psi_small v hL ?_
      rw [norm_div, norm_mul, hu, hu', mul_one, div_one]; exact hR
    rw [e, ev_add' hB, ev_add' hB, hp.1, hp.1, h0, mul_one]

end GeneralLinearForms.Proofs₂.TypeCharacterMultiplicative
