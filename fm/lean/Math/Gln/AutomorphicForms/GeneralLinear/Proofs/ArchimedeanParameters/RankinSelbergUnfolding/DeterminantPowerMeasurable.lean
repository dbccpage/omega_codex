import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergUnfolding.LogDeterminantNearIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

theorem dg1 : (dg (1 : Fin m → (Ad k)ˣ) : G k m) = 1 := Units.ext (by simp [dg])

theorem exp_mul_log_norm_det_arch_embedding (hc : AdelicGLComponentProperties k m) (A : UniformInfinitePlaces k 𝕜 ι) (x : GL (Fin m) (EE k)) (w : ℂ) :
    exp (w * lnd (jE x : G k m)) = ∏ i, mp (A.gI i x).val.det w := by
  have hd : ∀ i, (A.gI i x).val.det = A.E x.val.det i := fun i => by
    have : (A.gI i x).val = ((Pi.evalRingHom (fun _ : ι => 𝕜) i).comp A.E.toRingHom).mapMatrix x.val := rfl
    rw [this, ← RingHom.map_det]; rfl
  have hne : ∀ i, md (A.E x.val.det i) ≠ 0 := fun i => by
    rw [← hd i]
    have h0 : (A.gI i x).val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (A.gI i x).isUnit).ne_zero
    exact pow_ne_zero _ (norm_ne_zero_iff.2 h0)
  rw [log_norm_det_arch_embedding hc, A.nrm, Real.log_prod (fun i _ => hne i)]
  unfold mp
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hd i]

theorem mp_meas [MeasurableSpace 𝕜] [BorelSpace 𝕜] (w : ℂ) : Measurable fun x : GL (Fin m) 𝕜 => mp x.val.det w := by
  unfold mp md
  have h1 : Continuous fun x : GL (Fin m) 𝕜 => x.val.det := Continuous.matrix_det Units.continuous_val
  have h2 : Measurable fun x : GL (Fin m) 𝕜 => Real.log (‖x.val.det‖ ^ dd 𝕜) := Real.measurable_log.comp (h1.norm.pow _).measurable
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h2).const_mul w)

end GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity
