import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TrivialExtensionData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem main : TrivialExtensionDatumExists := by
  intro k _ _ _
  have hu : ∀ w : Pl k, w.under (𝓞 k) = w := fun w => by
    ext x; simp [HeightOneSpectrum.under, Ideal.under]
  have hr : ∀ w : Pl k, w.asIdeal.ramificationIdx (𝓞 k) = 1 := fun w => by
    have := w.isPrime
    exact Ideal.ramificationIdx_eq_one _ _
  refine ⟨{ ι := RingHom.id _, ιE := AlgHom.id _ _, loc := fun w v h => ((hu w).symm.trans h) ▸ RingHom.id _,
            cont := continuous_id, alg := fun x => rfl, inf := fun x => rfl, iso := fun x => rfl,
            fin := ?_, val := ?_, θ := 1, c := 1, hψ := fun x => by simp }, rfl, rfl, rfl⟩
  · intro w v h x
    obtain rfl : w = v := (hu w).symm.trans h
    rfl
  · intro w v h x
    obtain rfl : w = v := (hu w).symm.trans h
    refine Eq.trans ?_ (congrArg (Valued.v x ^ ·) (hr w)).symm
    rw [pow_one]
    rfl

end GeneralLinearForms.Proofs₂.TrivialExtensionData
