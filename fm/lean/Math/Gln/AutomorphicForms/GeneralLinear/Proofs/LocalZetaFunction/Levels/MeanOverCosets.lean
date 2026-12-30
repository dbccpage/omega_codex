import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.SatakeOfTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Classes.SpanClosure
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.EigenRelationSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaLevelSatakePreservation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.LocalZetaSatakeTranslateSums GeneralLinearForms.Proofs₂.LocalZetaClassSpan GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → SymmetricFunctions.St_cos → LevelSatakePreservedOffSet := by
  intro _ hcmp _ _ _ _ _ _ _ _ _ k _ _ v n S M β φ φ' hvS hLev hSat hφ'
  obtain ⟨μ, hμ, rfl⟩ := exists_act_eq_of_mem_translateSpan {v} φ φ' hφ'.1
  have C := hcmp k n
  refine ⟨fun y g hy => ?_, fun u hu => ?_⟩
  · obtain ⟨j1, j2, j3⟩ := C.jF v (gv v y)
    set yv : G k n := finitePlaceEmbedding v (gv v y) with hyv
    set y' : G k n := y * yv⁻¹ with hy'
    have e1 : g * y = g * y' * yv := by rw [hy']; group
    have nv : Near {v} 0 M yv := by
      refine ⟨by rw [j1]; simp, fun w hw => j3 w (by simpa using hw), fun w => ?_⟩
      by_cases hw : w = v
      · subst hw; rw [j2]; exact hy.2.2 w
      · rw [j3 w hw]; exact ⟨(KO w n).one_mem, fun a b => by simp⟩
    have n' : Near Set.univ 0 M y' := by
      refine ⟨by rw [hy', map_mul, map_inv, j1, inv_one, mul_one]; exact hy.1, fun w hw => absurd (Set.mem_univ w) hw, fun w => ?_⟩
      rw [hy', map_mul, map_inv]
      by_cases hw : w = v
      · subst hw; rw [j2, mul_inv_cancel]; exact ⟨(KO w n).one_mem, fun a b => by simp⟩
      · rw [j3 w hw, inv_one, mul_one]; exact hy.2.2 w
    have hv' : gv v y' = 1 := by rw [hy', map_mul, map_inv, j2, mul_inv_cancel]
    rw [e1, hφ'.2 yv (g * y') nv]
    clear_value y'
    unfold WhittakerRays.act
    refine Finsupp.sum_congr fun x hx => ?_
    have hc : y' * x = x * y' := by
      refine C.ext _ _ (by rw [map_mul, map_mul, (hμ x hx).1, mul_one, one_mul]) fun w => ?_
      rw [map_mul, map_mul]
      by_cases hw : w = v
      · subst hw; rw [hv', mul_one, one_mul]
      · rw [(hμ x hx).2 w (by simpa using hw), mul_one, one_mul]
    rw [mul_assoc, hc, ← mul_assoc, hLev y' (g * x) n']
  · have huv : u ≠ v := fun h => hu (h ▸ hvS)
    have e2 : WhittakerRays.act μ φ = aJ v (μ.mapDomain (gv v)) φ := by
      unfold aJ
      rw [← Finsupp.mapDomain_comp]
      have : μ.mapDomain (⇑(finitePlaceEmbedding v) ∘ ⇑(gv v)) = μ.mapDomain id := Finsupp.mapDomain_congr fun x hx => (onJ hcmp v x (hμ x hx)).symm
      rw [this, Finsupp.mapDomain_id]
    rw [e2]
    exact satake_localMeasureAction hcmp v u huv _ φ _ (hSat u hu)

end GeneralLinearForms.Proofs₂.LocalZetaLevelSatakePreservation
