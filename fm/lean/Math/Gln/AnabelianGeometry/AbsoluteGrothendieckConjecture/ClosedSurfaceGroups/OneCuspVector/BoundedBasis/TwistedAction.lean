import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.TwistedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section G
variable {Φ : Type} [NormedField Φ] {R : ℕ} (U : Matrix (Fin R) (Fin R) Φ) (σ : Φ →+* Φ)

end G

section M
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PB p h} {n : ℕ} (hG : spectralNormMultiplicative D n) {m : ℕ}

end M

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : PDc p h R} {n : ℕ} (hG : spectralNormMultiplicative D.toPB n)

def twistedVectorAction₂ (σ : D.Γ) (v : Fin R → bkΦ hG) : Fin R → bkΦ hG := (D.U σ).map (toLevelFractionField hG) *ᵥ fun r => bkσ hG σ (v r)

theorem norm_twistedVectorAction_le (σ : D.Γ) (v : Fin R → bkΦ hG) : ‖twistedVectorAction₂ hG σ v‖ ≤ ‖v‖ :=
  norm_mulVec_map_le_of_isometry _ _ (bkσ_norm hG σ) (fun r s => by
    rw [map_apply, norm_toLevelFractionField hG (D.U_A σ n r s).1]
    exact (D.levelSpectralNorm_le_levelNorm (levelRing_top_of_levelRing (D.U_A σ n r s).1)).trans (D.U_A σ n r s).2) v

theorem twistedVectorAction_inv (σ : D.Γ) (v : Fin R → bkΦ hG) : twistedVectorAction₂ hG σ⁻¹ (twistedVectorAction₂ hG σ v) = v := by
  have e0 : ((D.U σ).map (toLevelFractionField hG)).map (bkσ hG σ⁻¹) = ((D.U σ).map (D.a2 σ⁻¹)).map (toLevelFractionField hG) := by
    ext r s
    exact bkσ_j hG _ (D.U_A σ n r s).1
  have e1 : (fun r => bkσ hG σ⁻¹ (twistedVectorAction₂ hG σ v r)) = ((D.U σ).map (D.a2 σ⁻¹)).map (toLevelFractionField hG) *ᵥ v := by
    unfold twistedVectorAction₂
    rw [map_mulVec_eq_map_mulVec_map, e0]
    congr 1
    ext r
    exact bkσ_inv hG σ _
  have e2 : (1 : Matrix (Fin R) (Fin R) (IteratedPowerSeries D.K)).map (toLevelFractionField hG) = 1 :=
    Matrix.map_one _ (toLevelFractionField_zero hG) (toFractionField_one hG)
  show (D.U σ⁻¹).map (toLevelFractionField hG) *ᵥ (fun r => bkσ hG σ⁻¹ (twistedVectorAction₂ hG σ v r)) = v
  rw [e1, mulVec_mulVec, ← matrix_map_mul_toLevelFractionField hG (D.U σ⁻¹) ((D.U σ).map (D.a2 σ⁻¹)) (fun i k => (D.U_A _ n i k).1)
    (fun i k => levelRing_action_mem _ _ (D.U_A σ n i k).1), ← D.U_mul, inv_mul_cancel, D.U_one, e2, one_mulVec]

theorem norm_twistedVectorAction (σ : D.Γ) (v : Fin R → bkΦ hG) : ‖twistedVectorAction₂ hG σ v‖ = ‖v‖ :=
  le_antisymm (norm_twistedVectorAction_le hG σ v) (by
    have := norm_twistedVectorAction_le hG σ⁻¹ (twistedVectorAction₂ hG σ v)
    rwa [twistedVectorAction_inv] at this)

theorem twist_factor_mem_A_and_sp_eq_one (σ : D.Γ) : D.A n D.F (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) ∧
    D.sp n (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) = 1 := by
  have h1 := planeConst_mem_and_gaussNorm_eq_norm (D := D.toPB) (n := n) (c := (D.ck σ)⁻¹) (D.F.inv_mem (D.io_mem_field _))
  refine ⟨levelRing_mul (levelRing_of_convergent h1.1) (D.bracket_mem_levelRing n _ _), ?_⟩
  rw [mul_comm, D.levelSpectralNorm_groupLike_mul _ (levelRing_top_of_levelRing (levelRing_of_convergent h1.1)), sp_eq_ga_of_T2 h1.1.1, h1.2, norm_inv, D.norm_ck_eq_one, inv_one]

def twistedVectorAction (σ : D.Γ) : (Fin R → bkΦ hG) →+ (Fin R → bkΦ hG) :=
  AddMonoidHom.mk' (fun v => toLevelFractionField hG (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • twistedVectorAction₂ hG σ v) (fun v w => smul_mulVec_map_add _ _ _ v w)

theorem twistedVectorAction_apply (σ : D.Γ) (v : Fin R → bkΦ hG) :
    twistedVectorAction hG σ v = toLevelFractionField hG (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • twistedVectorAction₂ hG σ v := rfl

theorem twistedVectorAction_smul (σ : D.Γ) (c : bkΦ hG) (v : Fin R → bkΦ hG) : twistedVectorAction hG σ (c • v) = bkσ hG σ c • twistedVectorAction hG σ v :=
  smul_mulVec_map_smul _ _ _ c v

theorem twistedVectorAction_norm (σ : D.Γ) (v : Fin R → bkΦ hG) : ‖twistedVectorAction hG σ v‖ = ‖v‖ := by
  rw [twistedVectorAction_apply, norm_smul, norm_twistedVectorAction, norm_toLevelFractionField hG (twist_factor_mem_A_and_sp_eq_one σ).1, (twist_factor_mem_A_and_sp_eq_one σ).2, one_mul]

theorem twistedVectorAction_j (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) (hv : ∀ r, D.A n D.F (v r)) :
    twistedVectorAction hG σ (fun r => toLevelFractionField hG (v r)) = fun r => toLevelFractionField hG (D.star σ v r) := by
  ext r
  have hA : ∀ s, D.A n D.F (D.U σ r s * D.a2 σ (v s)) := fun s => levelRing_mul (D.U_A σ n r s).1 (levelRing_action_mem σ _ (hv s))
  have e : D.star σ v r = (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) * ∑ s, D.U σ r s * D.a2 σ (v s) := rfl
  rw [e, toLevelFractionField_mul hG (twist_factor_mem_A_and_sp_eq_one σ).1 (levelRing_sum _ _ fun s _ => hA s), toLevelFractionField_sum hG _ _ fun s _ => hA s, twistedVectorAction_apply,
    Pi.smul_apply, smul_eq_mul]
  refine congrArg _ ?_
  show ∑ s, toLevelFractionField hG (D.U σ r s) * bkσ hG σ (toLevelFractionField hG (v s)) = _
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [toLevelFractionField_mul hG (D.U_A σ n r s).1 (levelRing_action_mem σ _ (hv s)), ← bkσ_j hG σ (hv s)]

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
