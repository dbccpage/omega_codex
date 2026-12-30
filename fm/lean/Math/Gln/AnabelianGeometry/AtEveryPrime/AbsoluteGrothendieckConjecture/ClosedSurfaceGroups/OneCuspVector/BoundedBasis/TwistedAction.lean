import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.BoundedBasis.TwistedAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.TwistedAction

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : PDcAtEveryPrime p h R} {n : ℕ} (hG : spectralNormMultiplicativeAtEveryPrime D.toPBAtEveryPrime n)

def twistedVectorAction₂AtEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) : Fin R → bkΦAtEveryPrime hG := (D.U σ).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ fun r => bkσAtEveryPrime hG σ (v r)

theorem norm_twistedVectorAction_le_atEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) : ‖twistedVectorAction₂AtEveryPrime hG σ v‖ ≤ ‖v‖ :=
  norm_mulVec_map_le_of_isometry _ _ (bkσ_norm_atEveryPrime hG σ) (fun r s => by
    rw [map_apply, norm_toLevelFractionField_atEveryPrime hG (D.U_A σ n r s).1]
    exact (D.levelSpectralNorm_le_levelNorm (levelRing_top_of_levelRing_atEveryPrime (D.U_A σ n r s).1)).trans (D.U_A σ n r s).2) v

theorem twistedVectorAction_inv_atEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) : twistedVectorAction₂AtEveryPrime hG σ⁻¹ (twistedVectorAction₂AtEveryPrime hG σ v) = v := by
  have e0 : ((D.U σ).map (toLevelFractionFieldAtEveryPrime hG)).map (bkσAtEveryPrime hG σ⁻¹) = ((D.U σ).map (D.a2 σ⁻¹)).map (toLevelFractionFieldAtEveryPrime hG) := by
    ext r s
    exact bkσ_j_atEveryPrime hG _ (D.U_A σ n r s).1
  have e1 : (fun r => bkσAtEveryPrime hG σ⁻¹ (twistedVectorAction₂AtEveryPrime hG σ v r)) = ((D.U σ).map (D.a2 σ⁻¹)).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ v := by
    unfold twistedVectorAction₂AtEveryPrime
    rw [map_mulVec_eq_map_mulVec_map, e0]
    congr 1
    ext r
    exact bkσ_inv_atEveryPrime hG σ _
  have e2 : (1 : Matrix (Fin R) (Fin R) (IteratedPowerSeries D.K)).map (toLevelFractionFieldAtEveryPrime hG) = 1 :=
    Matrix.map_one _ (toLevelFractionField_zero_atEveryPrime hG) (toFractionField_one_atEveryPrime hG)
  show (D.U σ⁻¹).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ (fun r => bkσAtEveryPrime hG σ⁻¹ (twistedVectorAction₂AtEveryPrime hG σ v r)) = v
  rw [e1, mulVec_mulVec, ← matrix_map_mul_toLevelFractionField_atEveryPrime hG (D.U σ⁻¹) ((D.U σ).map (D.a2 σ⁻¹)) (fun i k => (D.U_A _ n i k).1)
    (fun i k => levelRing_action_mem_atEveryPrime _ _ (D.U_A σ n i k).1), ← D.U_mul, inv_mul_cancel, D.U_one, e2, one_mulVec]

theorem norm_twistedVectorAction_atEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) : ‖twistedVectorAction₂AtEveryPrime hG σ v‖ = ‖v‖ :=
  le_antisymm (norm_twistedVectorAction_le_atEveryPrime hG σ v) (by
    have := norm_twistedVectorAction_le_atEveryPrime hG σ⁻¹ (twistedVectorAction₂AtEveryPrime hG σ v)
    rwa [twistedVectorAction_inv_atEveryPrime] at this)

theorem twist_factor_mem_A_and_sp_eq_one_atEveryPrime (σ : D.Γ) : D.A n D.F (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) ∧
    D.sp n (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) = 1 := by
  have h1 := planeConst_mem_and_gaussNorm_eq_norm_atEveryPrime (D := D.toPBAtEveryPrime) (n := n) (c := (D.ck σ)⁻¹) (D.F.inv_mem (D.io_mem_field _))
  refine ⟨levelRing_mul_atEveryPrime (levelRing_of_convergent_atEveryPrime h1.1) (D.bracket_mem_levelRing n _ _), ?_⟩
  rw [mul_comm, D.levelSpectralNorm_groupLike_mul _ (levelRing_top_of_levelRing_atEveryPrime (levelRing_of_convergent_atEveryPrime h1.1)), sp_eq_ga_of_T2_atEveryPrime h1.1.1, h1.2, norm_inv, D.norm_ck_eq_one, inv_one]

def twistedVectorActionAtEveryPrime (σ : D.Γ) : (Fin R → bkΦAtEveryPrime hG) →+ (Fin R → bkΦAtEveryPrime hG) :=
  AddMonoidHom.mk' (fun v => toLevelFractionFieldAtEveryPrime hG (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • twistedVectorAction₂AtEveryPrime hG σ v) (fun v w => smul_mulVec_map_add _ _ _ v w)

theorem twistedVectorAction_apply_atEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) :
    twistedVectorActionAtEveryPrime hG σ v = toLevelFractionFieldAtEveryPrime hG (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • twistedVectorAction₂AtEveryPrime hG σ v := rfl

theorem twistedVectorAction_smul_atEveryPrime (σ : D.Γ) (c : bkΦAtEveryPrime hG) (v : Fin R → bkΦAtEveryPrime hG) : twistedVectorActionAtEveryPrime hG σ (c • v) = bkσAtEveryPrime hG σ c • twistedVectorActionAtEveryPrime hG σ v :=
  smul_mulVec_map_smul _ _ _ c v

theorem twistedVectorAction_norm_atEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) : ‖twistedVectorActionAtEveryPrime hG σ v‖ = ‖v‖ := by
  rw [twistedVectorAction_apply_atEveryPrime, norm_smul, norm_twistedVectorAction_atEveryPrime, norm_toLevelFractionField_atEveryPrime hG (twist_factor_mem_A_and_sp_eq_one_atEveryPrime σ).1, (twist_factor_mem_A_and_sp_eq_one_atEveryPrime σ).2, one_mul]

theorem twistedVectorAction_j_atEveryPrime (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) (hv : ∀ r, D.A n D.F (v r)) :
    twistedVectorActionAtEveryPrime hG σ (fun r => toLevelFractionFieldAtEveryPrime hG (v r)) = fun r => toLevelFractionFieldAtEveryPrime hG (D.star σ v r) := by
  ext r
  have hA : ∀ s, D.A n D.F (D.U σ r s * D.a2 σ (v s)) := fun s => levelRing_mul_atEveryPrime (D.U_A σ n r s).1 (levelRing_action_mem_atEveryPrime σ _ (hv s))
  have e : D.star σ v r = (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) * ∑ s, D.U σ r s * D.a2 σ (v s) := rfl
  rw [e, toLevelFractionField_mul_atEveryPrime hG (twist_factor_mem_A_and_sp_eq_one_atEveryPrime σ).1 (levelRing_sum_atEveryPrime _ _ fun s _ => hA s), toLevelFractionField_sum_atEveryPrime hG _ _ fun s _ => hA s, twistedVectorAction_apply_atEveryPrime,
    Pi.smul_apply, smul_eq_mul]
  refine congrArg _ ?_
  show ∑ s, toLevelFractionFieldAtEveryPrime hG (D.U σ r s) * bkσAtEveryPrime hG σ (toLevelFractionFieldAtEveryPrime hG (v s)) = _
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [toLevelFractionField_mul_atEveryPrime hG (D.U_A σ n r s).1 (levelRing_action_mem_atEveryPrime σ _ (hv s)), ← bkσ_j_atEveryPrime hG σ (hv s)]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
