import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.RotationFixedEigenforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceHeckeEigenform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.Proofs₂.RotationFixedEigenforms

theorem e_uniq {R : Type} [Ring R] (e e' : R ≃+* ℝ) : e' = e := by
  refine RingEquiv.ext fun x => ?_
  have h : (e'.toRingHom.comp e.symm.toRingHom : ℝ →+* ℝ) = RingHom.id ℝ := Subsingleton.elim _ _
  have h2 : e' (e.symm (e x)) = e x := RingHom.congr_fun h (e x)
  rwa [RingEquiv.symm_apply_apply] at h2

theorem main : ConverseTheoremPreliminaries.St_base → UniformTranslationNeighbourhood → LaplaceEigenspaceTranslationStable → ClassicalMaassForms.St_q0 → ClassicalMaassForms.St_q2 → ClassicalMaassForms.StableSpaceHasEigenform → SphericalCuspFormFromEigenfunction := by
  intro hb hnear hlap hq0 hq2 heg0 _ n τ e M c Φ hn hM hA hL hΦ
  obtain ⟨P0, hP0, hP0t⟩ := hlap n (G ℚ n) (infinitePlaceEmbedding _ e) c
  set P : Submodule ℂ (G ℚ n → ℂ) := P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e) with hP
  have tr : ∀ Ψ ∈ P, ∀ y : G ℚ n, (∀ x, Commute y (infinitePlaceEmbedding _ e x)) → (fun g => Ψ (g * y)) ∈ P := fun Ψ hΨ y hy =>
    ⟨(hP0t Ψ hΨ.1 y).2 hy, rot_tr hΨ.2 y hy⟩
  have hStb : IsStableUnderCentreAndUnramified M P := by
    intro Ψ hΨ
    refine ⟨fun z => tr Ψ hΨ _ fun x => scalar_mul_comm₂ z _, fun v y _ => tr Ψ hΨ _ fun x => ?_⟩
    exact (hq0 n τ e).2.2.2.2.1 _ x (((hq0 n τ e).2.2.2.1 _).2 ((hb.cmp ℚ n).jF v y).1)
  obtain ⟨U, hU, hUn⟩ := hnear ℚ n M ‖c‖ hn
  obtain ⟨B, hB⟩ := hA.bdd
  let Φb : AdelicBoundedContinuous ℚ n := BoundedContinuousFunction.ofNormedAddCommGroup Φ hA.cont B hB
  have hΦb : (⇑Φb : G ℚ n → ℂ) = Φ := rfl
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := heg0 ℚ n M P Φb hn hM hStb U hU
    (fun φ hv hp y hy => hUn φ (fun _ => c) ⟨φ.continuous, ⟨‖φ‖, fun g => φ.norm_coe_le_norm g⟩, hv.1.1, hv.2.1⟩ hv.2.2
      ((hq2 n τ e φ).2 hp.2) (fun τ' e' => by
        obtain rfl : τ' = τ := Subsingleton.elim _ _
        obtain rfl : e' = e := e_uniq _ _
        exact ⟨(hP0 _).1 hp.1, le_rfl⟩) y hy)
    ⟨hA.cu, hA.zi, hA.lev⟩ ⟨(hP0 _).2 hL, hA.rot⟩ (fun h0 => hΦ (by rw [← hΦb, h0]; rfl))
  exact ⟨φ, h2, h3, h4, h5, h1.2, (hP0 _).1 h1.1⟩

end GeneralLinearForms.Proofs₂.LaplaceHeckeEigenform
