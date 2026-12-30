import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergUnfolding.DeterminantPowerMeasurable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterRankinSelbergUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem lnd_eq_zero_of_NK (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (hm : St_mat) (ω : G k m) (h1 : glInfiniteComponent ω = 1) (h2 : ∀ v, NK v ω) : lnd ω = 0 := by
  unfold lnd
  rw [hl.fin _ ∅ (by rw [infinitePart_det₃, h1]; simp) (fun v _ => by
    obtain ⟨y, hy, hk⟩ := h2 v
    have h3 := norm_det_integralGL₂ hb v _ hk
    have h4 : y.val.det = 1 := by
      have := ((hm _ m).z0 y).2.2.2.2.2.2 hy
      rw [← Matrix.GeneralLinearGroup.val_det_apply, this]; rfl
    rw [Units.val_mul, Matrix.det_mul, h4, one_mul] at h3
    rw [localPart_det]; exact h3)]
  simp

theorem NK_jE_mul (hc : AdelicGLComponentProperties k m) (v : Pl k) (x : GL (Fin m) (EE k)) (ω : G k m) (h : NK v ω) : NK v (jE x * ω) := by
  obtain ⟨y, hy, hk⟩ := h
  exact ⟨y, hy, by rw [map_mul, (hc.jE x).2 v, one_mul]; exact hk⟩

end GeneralLinearForms.Proofs₂.ParameterRankinSelbergUnfolding
