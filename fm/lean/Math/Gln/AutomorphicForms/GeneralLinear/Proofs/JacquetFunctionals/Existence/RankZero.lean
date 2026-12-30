import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetExistenceRankZero
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

instance instSubsingletonGeneralLinearGroupFinOfNatNat : Subsingleton (GL (Fin 0) 𝕜) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩

lemma ek0 (c : 𝕜) (y : GL (Fin 0) 𝕜) : ek (c * sup 0 y) = 1 ∧ ek (-(c * sup 0 y)) = 1 := by
  have : sup 0 y = (0 : 𝕜) := by simp [sup]
  rw [this]; simp [ek]

theorem main : ExistsJacquetFamilyRankZero := by
  intro 𝕜 _ _ _ μ c _
  refine ⟨fun _ => LinearMap.proj (1 : GL (Fin 0) 𝕜), ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro L R
    refine ⟨0, 1, fun z _ f _ B hB => ?_⟩
    have := hB [] (le_refl _) 1 (by simp [IsUnitaryGL])
    simpa [wordDerivative] using this
  · intro L f _ y _
    simp only [LinearMap.proj_apply]
    rw [(ek0 c y).1]
    simp only [one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  · intro L v f hf _
    have := (hf []).1 1
    simpa [wordDerivative] using this
  · intro L f _ _
    haveI : IsEmpty {p : Fin 0 × Fin 0 // p.1 < p.2} := ⟨fun p => p.1.1.elim0⟩
    have hpi : (Measure.pi fun _ : {p : Fin 0 × Fin 0 // p.1 < p.2} => μ) = Measure.dirac (fun a => isEmptyElim a) := Measure.pi_of_empty _ _
    unfold UnipotentIntegral₂
    rw [hpi, integral_dirac]
    show f 1 = f _ * ek _
    rw [(ek0 c _).2, mul_one, Subsingleton.elim (wl 0 * nN _) 1]

end GeneralLinearForms.Proofs₂.JacquetExistenceRankZero
