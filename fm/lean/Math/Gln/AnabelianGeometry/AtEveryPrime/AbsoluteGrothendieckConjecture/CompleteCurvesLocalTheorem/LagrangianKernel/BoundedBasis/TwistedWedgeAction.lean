import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.BoundedBasis.TwistedWedgeAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.TwistedAction

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : ConstantClassModuloVectorDataAtEveryPrime p h R} {n : ℕ} (hG : spectralNormMultiplicativeAtEveryPrime D.toPBAtEveryPrime n)

theorem A_tensorSquare_U_atEveryPrime (σ : D.Γ) (q q' : Fin (R * R)) : D.A n D.F (matrixTensorSquare (D.U σ) q q') :=
  levelRing_mul_atEveryPrime (D.U_A σ n _ _).1 (D.U_A σ n _ _).1

def twistedTensorSquareActionAtEveryPrime (σ : D.Γ) (v : Fin (R * R) → bkΦAtEveryPrime hG) : Fin (R * R) → bkΦAtEveryPrime hG :=
  (matrixTensorSquare (D.U σ)).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ fun r => bkσAtEveryPrime hG σ (v r)

theorem norm_wedgeAction_le_atEveryPrime (σ : D.Γ) (v : Fin (R * R) → bkΦAtEveryPrime hG) : ‖twistedTensorSquareActionAtEveryPrime hG σ v‖ ≤ ‖v‖ :=
  norm_mulVec_map_le_of_isometry _ _ (bkσ_norm_atEveryPrime hG σ) (fun r s => by
    have h1 : ∀ a b, ‖toLevelFractionFieldAtEveryPrime hG (D.U σ a b)‖ ≤ 1 := fun a b => by
      rw [norm_toLevelFractionField_atEveryPrime hG (D.U_A σ n a b).1]
      exact (D.levelSpectralNorm_le_levelNorm (levelRing_top_of_levelRing_atEveryPrime (D.U_A σ n a b).1)).trans (D.U_A σ n a b).2
    rw [map_apply, matrixTensorSquare, of_apply, toLevelFractionField_mul_atEveryPrime hG (D.U_A σ n _ _).1 (D.U_A σ n _ _).1, norm_mul]
    exact mul_le_one₀ (h1 _ _) (norm_nonneg _) (h1 _ _)) v

theorem wedgeAction_inv_apply_atEveryPrime (σ : D.Γ) (v : Fin (R * R) → bkΦAtEveryPrime hG) : twistedTensorSquareActionAtEveryPrime hG σ⁻¹ (twistedTensorSquareActionAtEveryPrime hG σ v) = v := by
  have e0 : ((matrixTensorSquare (D.U σ)).map (toLevelFractionFieldAtEveryPrime hG)).map (bkσAtEveryPrime hG σ⁻¹) =
      ((matrixTensorSquare (D.U σ)).map (D.a2 σ⁻¹)).map (toLevelFractionFieldAtEveryPrime hG) := by
    ext r s
    exact bkσ_j_atEveryPrime hG _ (A_tensorSquare_U_atEveryPrime σ r s)
  have e1 : (fun r => bkσAtEveryPrime hG σ⁻¹ (twistedTensorSquareActionAtEveryPrime hG σ v r)) =
      ((matrixTensorSquare (D.U σ)).map (D.a2 σ⁻¹)).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ v := by
    unfold twistedTensorSquareActionAtEveryPrime
    rw [map_mulVec_eq_map_mulVec_map, e0]
    congr 1
    ext r
    exact bkσ_inv_atEveryPrime hG σ _
  have e2 : (1 : Matrix (Fin (R * R)) (Fin (R * R)) (IteratedPowerSeries D.K)).map (toLevelFractionFieldAtEveryPrime hG) = 1 :=
    Matrix.map_one _ (toLevelFractionField_zero_atEveryPrime hG) (toFractionField_one_atEveryPrime hG)
  show (matrixTensorSquare (D.U σ⁻¹)).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ (fun r => bkσAtEveryPrime hG σ⁻¹ (twistedTensorSquareActionAtEveryPrime hG σ v r)) = v
  rw [e1, mulVec_mulVec, ← matrix_map_mul_toLevelFractionField_atEveryPrime hG (matrixTensorSquare (D.U σ⁻¹)) ((matrixTensorSquare (D.U σ)).map (D.a2 σ⁻¹))
    (fun i k => A_tensorSquare_U_atEveryPrime _ i k) (fun i k => levelRing_action_mem_atEveryPrime _ _ (A_tensorSquare_U_atEveryPrime σ i k)), matrixTensorSquare_map, ← matrixTensorSquare_mul,
    ← D.U_mul, inv_mul_cancel, D.U_one, matrixTensorSquare_one, e2, one_mulVec]

theorem norm_wedgeAction_atEveryPrime (σ : D.Γ) (v : Fin (R * R) → bkΦAtEveryPrime hG) : ‖twistedTensorSquareActionAtEveryPrime hG σ v‖ = ‖v‖ :=
  le_antisymm (norm_wedgeAction_le_atEveryPrime hG σ v) (by
    have := norm_wedgeAction_le_atEveryPrime hG σ⁻¹ (twistedTensorSquareActionAtEveryPrime hG σ v)
    rwa [wedgeAction_inv_apply_atEveryPrime] at this)

theorem A_twistFactor_and_sp_eq_one_atEveryPrime (σ : D.Γ) : D.A n D.F (kC ((D.ck σ)⁻¹ * (D.ck σ)⁻¹) * D.br (-D.κ σ)) ∧
    D.sp n (kC ((D.ck σ)⁻¹ * (D.ck σ)⁻¹) * D.br (-D.κ σ)) = 1 := by
  have h0 : (D.ck σ)⁻¹ ∈ D.F := D.F.inv_mem (D.io_mem_field _)
  have h1 := planeConst_mem_and_gaussNorm_eq_norm_atEveryPrime (D := D.toPBAtEveryPrime) (n := n) (D.F.mul_mem h0 h0)
  refine ⟨levelRing_mul_atEveryPrime (levelRing_of_convergent_atEveryPrime h1.1) (D.bracket_mem_levelRing n _ _), ?_⟩
  rw [mul_comm, D.levelSpectralNorm_groupLike_mul _ (levelRing_top_of_levelRing_atEveryPrime (levelRing_of_convergent_atEveryPrime h1.1)), sp_eq_ga_of_T2_atEveryPrime h1.1.1, h1.2, norm_mul, norm_inv, D.norm_ck_eq_one, inv_one,
    one_mul]

def twistedWedgeActionHomAtEveryPrime (σ : D.Γ) : (Fin (R * R) → bkΦAtEveryPrime hG) →+ (Fin (R * R) → bkΦAtEveryPrime hG) :=
  AddMonoidHom.mk' (fun v => toLevelFractionFieldAtEveryPrime hG (kC ((D.ck σ)⁻¹ * (D.ck σ)⁻¹) * D.br (-D.κ σ)) • twistedTensorSquareActionAtEveryPrime hG σ v)
    (fun v w => smul_mulVec_map_add _ _ _ v w)

theorem twistedWedgeAction_apply_atEveryPrime (σ : D.Γ) (v : Fin (R * R) → bkΦAtEveryPrime hG) :
    twistedWedgeActionHomAtEveryPrime hG σ v = toLevelFractionFieldAtEveryPrime hG (kC ((D.ck σ)⁻¹ * (D.ck σ)⁻¹) * D.br (-D.κ σ)) • twistedTensorSquareActionAtEveryPrime hG σ v := rfl

theorem twistedWedgeAction_smul_atEveryPrime (σ : D.Γ) (c : bkΦAtEveryPrime hG) (v : Fin (R * R) → bkΦAtEveryPrime hG) :
    twistedWedgeActionHomAtEveryPrime hG σ (c • v) = bkσAtEveryPrime hG σ c • twistedWedgeActionHomAtEveryPrime hG σ v :=
  smul_mulVec_map_smul _ _ _ c v

theorem norm_twistedWedgeAction_atEveryPrime (σ : D.Γ) (v : Fin (R * R) → bkΦAtEveryPrime hG) : ‖twistedWedgeActionHomAtEveryPrime hG σ v‖ = ‖v‖ := by
  rw [twistedWedgeAction_apply_atEveryPrime, norm_smul, norm_wedgeAction_atEveryPrime, norm_toLevelFractionField_atEveryPrime hG (A_twistFactor_and_sp_eq_one_atEveryPrime σ).1, (A_twistFactor_and_sp_eq_one_atEveryPrime σ).2, one_mul]

theorem wedge_star_apply_eq_sum_tensorSquare_atEveryPrime (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) (q : Fin (R * R)) : wg D.cu (D.star σ v) q =
    (kC ((D.ck σ)⁻¹ * (D.ck σ)⁻¹) * D.br (-D.κ σ)) * ∑ s, matrixTensorSquare (D.U σ) q s * D.a2 σ (wg D.cu v s) := by
  have h1 := congrFun (wedge_mulVec_mulVec (D.U σ) (fun r => D.a2 σ (D.cu r)) (fun r => D.a2 σ (v r))) q
  rw [D.MulVec_cusp_eq_smul] at h1
  have h2 : ∑ s, matrixTensorSquare (D.U σ) q s * D.a2 σ (wg D.cu v s) =
      (matrixTensorSquare (D.U σ) *ᵥ wg (fun r => D.a2 σ (D.cu r)) (fun r => D.a2 σ (v r))) q :=
    Finset.sum_congr rfl fun s _ => by simp only [wg, map_sub, map_mul]
  have h0 : D.ck σ ≠ 0 := norm_ne_zero_iff.1 (by rw [D.norm_ck_eq_one]; exact one_ne_zero)
  have h3 : (kC (D.ck σ)⁻¹ * kC (D.ck σ) : IteratedPowerSeries D.K) = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  rw [h2, ← h1, map_mul]
  simp only [wg, ConstantClassModuloVectorDataAtEveryPrime.star, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) *
    ((D.U σ *ᵥ fun r => D.a2 σ (v r)) q.divNat * D.cu q.modNat -
      (D.U σ *ᵥ fun r => D.a2 σ (v r)) q.modNat * D.cu q.divNat)) * h3

theorem twistedWedgeAction_map_wedge_atEveryPrime (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) (hv : ∀ q, D.A n D.F (wg D.cu v q)) :
    twistedWedgeActionHomAtEveryPrime hG σ (fun q => toLevelFractionFieldAtEveryPrime hG (wg D.cu v q)) = fun q => toLevelFractionFieldAtEveryPrime hG (wg D.cu (D.star σ v) q) := by
  ext r
  have hA : ∀ s, D.A n D.F (matrixTensorSquare (D.U σ) r s * D.a2 σ (wg D.cu v s)) := fun s =>
    levelRing_mul_atEveryPrime (A_tensorSquare_U_atEveryPrime σ r s) (levelRing_action_mem_atEveryPrime σ _ (hv s))
  rw [wedge_star_apply_eq_sum_tensorSquare_atEveryPrime, toLevelFractionField_mul_atEveryPrime hG (A_twistFactor_and_sp_eq_one_atEveryPrime σ).1 (levelRing_sum_atEveryPrime _ _ fun s _ => hA s), toLevelFractionField_sum_atEveryPrime hG _ _ fun s _ => hA s,
    twistedWedgeAction_apply_atEveryPrime, Pi.smul_apply, smul_eq_mul]
  refine congrArg _ ?_
  show ∑ s, toLevelFractionFieldAtEveryPrime hG (matrixTensorSquare (D.U σ) r s) * bkσAtEveryPrime hG σ (toLevelFractionFieldAtEveryPrime hG (wg D.cu v s)) = _
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [toLevelFractionField_mul_atEveryPrime hG (A_tensorSquare_U_atEveryPrime σ r s) (levelRing_action_mem_atEveryPrime σ _ (hv s)), ← bkσ_j_atEveryPrime hG σ (hv s)]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
