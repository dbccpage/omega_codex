import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinTransform.LeibnizRule
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.KernelIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinIntegrationByParts₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.Proofs₂.MatrixDerivatives (Sm ex)
open GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear (Sm_fld_of_Sm)
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (continuous_of_smoothAt_id)
open GeneralLinearForms.Proofs₂.MellinTransformFubini (sc lc)

variable {𝕜 : Type} [RCLike 𝕜]

theorem detUnit_mul_rankOne (a b : GL (Fin 1) 𝕜) : dt (a * b) = dt a * dt b := map_mul _ _ _

theorem lie_character_det_eq_mul (hch : GeneralLinearForms.ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (ξ : CharacterEntry) (X : Matrix (Fin 1) (Fin 1) 𝕜) (g : GL (Fin 1) 𝕜) :
    lie (MonoidHom.id _) X (fun g : GL (Fin 1) 𝕜 => ch ξ (dt g)) g =
      ch ξ (dt g) * lie (MonoidHom.id _) X (fun g : GL (Fin 1) 𝕜 => ch ξ (dt g)) 1 := by
  unfold lie
  rw [← deriv_const_mul_field]
  congr 1; funext s
  simp only [MonoidHom.id_apply, one_mul]
  rw [detUnit_mul_rankOne, (((hch 𝕜).2.2.2.1 ξ).2.2 _ _).1]

theorem complexField_rankOne_eq_realField (F : GL (Fin 1) 𝕜 → ℂ) (g : GL (Fin 1) 𝕜) : elementaryLieDerivative (MonoidHom.id _) 0 0 F g =
    (fld (0, 0, false) F g - I * fld (0, 0, true) F g) / Module.finrank ℝ 𝕜 := by
  simp [elementaryLieDerivative, fld]

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → GeneralLinearForms.ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → GeneralLinearForms.ArchimedeanModels.PartialDerivativeRulesOnGroup → DetCharacterShiftsDiagonalOperators → MellinIntegrationByParts := by
  intro hch hhu hpd hchd 𝕜 _ _ _ μ φ ξ hμ hφ i0 ie ib
  obtain ⟨hB, ν, hν, hk⟩ := hhu 𝕜 μ hμ
  have s1 : Sm (fun g : GL (Fin 1) 𝕜 => ch ξ (dt g)) := (hchd 𝕜 1 ξ).1
  have sF : Sm (fun g : GL (Fin 1) 𝕜 => ch ξ (dt g) * φ g) := ((hpd 𝕜 1 _ s1).2.2.1 φ hφ).1
  have i0' : Integrable (fun t => φ (d1 t) * ch ξ t) ν := (hk _).1.1 i0
  have ie' : Integrable (fun t => elementaryLieDerivative (MonoidHom.id _) 0 0 φ (d1 t) * ch ξ t) ν := (hk _).1.1 ie
  have ib' : ∀ b : Bool, Integrable (fun t => fld (0, 0, b) φ (d1 t) * ch ξ t) ν := fun b => (hk _).1.1 (ib b)
  have key : ∀ (b : Bool) (t : 𝕜ˣ), fld (0, 0, b) (fun g : GL (Fin 1) 𝕜 => ch ξ (dt g) * φ g) (d1 t) =
      fld (0, 0, b) (fun g : GL (Fin 1) 𝕜 => ch ξ (dt g)) 1 * (φ (d1 t) * ch ξ t) + fld (0, 0, b) φ (d1 t) * ch ξ t := by
    intro b t
    unfold fld
    rw [lie_mul s1 hφ sF, lie_character_det_eq_mul hch, dt_d1_eq_self]; ring
  have iD : ∀ b : Bool, Integrable (fun t => fld (0, 0, b) (fun g : GL (Fin 1) 𝕜 => ch ξ (dt g) * φ g) (d1 t)) ν := by
    intro b
    simp_rw [key b]
    exact (i0'.const_mul _).add (ib' b)
  have iF : Integrable (fun t => ch ξ (dt (d1 t)) * φ (d1 t)) ν := by
    simp_rw [dt_d1_eq_self, mul_comm (ch ξ _)]; exact i0'
  have zero : ∀ b : Bool, ∫ t, fld (0, 0, b) (fun g : GL (Fin 1) 𝕜 => ch ξ (dt g) * φ g) (d1 t) ∂ν = 0 := fun b =>
    core ν (uu _) (continuous_auxiliaryMap_rankOne _) (fun t => ch ξ (dt (d1 t)) * φ (d1 t)) _ ((continuous_of_smoothAt_id (Sm_fld_of_Sm sF (0, 0, b))).comp d1_cont)
      (fun t s => hd sF _ t s) iF (iD b)
  have e1 : ∀ t, elementaryLieDerivative (MonoidHom.id _) 0 0 (fun g : GL (Fin 1) 𝕜 => ch ξ (dt g) * φ g) (d1 t) =
      ch ξ t * (elementaryLieDerivative (MonoidHom.id _) 0 0 φ (d1 t) + rA 𝕜 ξ * φ (d1 t)) := by
    intro t
    have := (hchd 𝕜 1 ξ).2 φ hφ 0 0 (d1 t)
    rw [dt_d1_eq_self] at this
    simpa using this
  have z : ∫ t, elementaryLieDerivative (MonoidHom.id _) 0 0 (fun g : GL (Fin 1) 𝕜 => ch ξ (dt g) * φ g) (d1 t) ∂ν = 0 := by
    simp_rw [complexField_rankOne_eq_realField]
    rw [integral_div, integral_sub (iD false) ((iD true).const_mul I), integral_const_mul, zero false, zero true]
    simp
  have fin : ∫ t, (elementaryLieDerivative (MonoidHom.id _) 0 0 φ (d1 t) * ch ξ t + rA 𝕜 ξ * (φ (d1 t) * ch ξ t)) ∂ν = 0 := by
    rw [← z]; congr 1; funext t; rw [e1]; ring
  rw [integral_add ie' (i0'.const_mul _), integral_const_mul] at fin
  rw [(hk _).2, (hk _).2]
  show ∫ t, elementaryLieDerivative (MonoidHom.id _) 0 0 φ (d1 t) * ch ξ t ∂ν = -rA 𝕜 ξ * ∫ t, φ (d1 t) * ch ξ t ∂ν
  linear_combination fin

end GeneralLinearForms.Proofs₂.MellinIntegrationByParts₂
