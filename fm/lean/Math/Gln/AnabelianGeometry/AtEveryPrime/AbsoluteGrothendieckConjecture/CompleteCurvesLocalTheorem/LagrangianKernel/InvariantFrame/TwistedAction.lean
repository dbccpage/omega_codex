import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.TwistedAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.WedgeVanishing

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem a2_C_atEveryPrime (σ : D.Γ) (f : PowerSeries D.K) :
    D.a2 σ (C f : IteratedPowerSeries D.K) = C (PowerSeries.map (MulSemiringAction.toRingHom D.Γ D.K σ) f) := coeffMapRescale_C _ _ _

theorem a2_kC_atEveryPrime (σ : D.Γ) (a : D.K) : D.a2 σ (kC a) = kC (σ • a) := by
  simp only [kC, RingHom.comp_apply, a2_C_atEveryPrime, PowerSeries.map_C]; rfl

theorem smul_ck_eq_self_atEveryPrime (σ τ : D.Γ) : σ • D.ck τ = D.ck τ := D.planePadicIntFixed σ _

theorem kappa_mul_cocycle₂_atEveryPrime (σ τ : D.Γ) : D.κ (σ * τ) = D.κ σ + D.act σ (D.κ τ) := by
  apply D.toPBAtEveryPrime.β_inj
  have e : D.β (D.act σ (D.κ τ)) = D.ck σ * σ • D.β (D.κ τ) := D.β_act σ _
  rw [(D.toPBAtEveryPrime.β_add _ _).1, e, D.κ_β, D.κ_β, D.κ_β, D.toPBAtEveryPrime.character_mul₃, smul_sub, smul_mul', smul_ck_eq_self_atEveryPrime, mul_smul]
  ring

theorem twistedAction_smul₂_atEveryPrime (σ : D.Γ) (a : IteratedPowerSeries D.K) (v : Fin R → IteratedPowerSeries D.K) :
    D.star σ (a • v) = D.a2 σ a • D.star σ v := by
  have e : (fun r => D.a2 σ ((a • v) r)) = D.a2 σ a • fun r => D.a2 σ (v r) := by funext r; simp
  simp only [ConstantClassModuloVectorDataAtEveryPrime.star, e, Matrix.mulVec_smul]; rw [smul_comm]

theorem twistedAction_sum₂_atEveryPrime (σ : D.Γ) (v : Fin m → Fin R → IteratedPowerSeries D.K) : D.star σ (∑ l, v l) = ∑ l, D.star σ (v l) := by
  have e : (fun r => D.a2 σ ((∑ l, v l) r)) = ∑ l, fun r => D.a2 σ (v l r) := by funext r; simp
  simp only [ConstantClassModuloVectorDataAtEveryPrime.star, e, Matrix.mulVec_sum, Finset.smul_sum]

theorem twistedAction_frameChange_atEveryPrime (σ : D.Γ) (e : Fin m → Fin R → IteratedPowerSeries D.K) (G : Matrix (Fin m) (Fin m) (PowerSeries D.K)) :
    (fun i => D.star σ (ivC e G i)) = ivC (fun i => D.star σ (e i)) (ccS σ G) := by
  funext i
  simp only [ivC, twistedAction_sum₂_atEveryPrime, twistedAction_smul₂_atEveryPrime, a2_C_atEveryPrime, ccS, Matrix.map_apply]

theorem a2_mulVec_atEveryPrime (σ : D.Γ) (U : Matrix (Fin R) (Fin R) (IteratedPowerSeries D.K)) (v : Fin R → IteratedPowerSeries D.K) :
    (fun r => D.a2 σ ((U *ᵥ v) r)) = U.map (D.a2 σ) *ᵥ fun r => D.a2 σ (v r) := by
  funext r; simp [Matrix.mulVec, dotProduct]

theorem twistedAction_mul₂_atEveryPrime (σ τ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) : D.star (σ * τ) v = D.star σ (D.star τ v) := by
  rw [ConstantClassModuloVectorDataAtEveryPrime.star.eq_1 D τ, twistedAction_smul₂_atEveryPrime, ConstantClassModuloVectorDataAtEveryPrime.star, ConstantClassModuloVectorDataAtEveryPrime.star, a2_mulVec_atEveryPrime, Matrix.mulVec_mulVec, ← D.U_mul, smul_smul]
  simp only [← D.toPBAtEveryPrime.a2_mul]
  congr 1
  rw [map_mul, a2_kC_atEveryPrime, D.toPBAtEveryPrime.planeAction_bracket, kappa_mul_cocycle₂_atEveryPrime, neg_add, D.toPBAtEveryPrime.bracket_add₃, D.toPBAtEveryPrime.character_mul₃, mul_inv, map_mul,
    smul_inv'', smul_ck_eq_self_atEveryPrime, map_neg]
  ring

theorem twistedAction_eq_a2_of_mem_De₂_atEveryPrime {σ : D.Γ} (hσ : σ ∈ D.De) (v : Fin R → IteratedPowerSeries D.K) : D.star σ v = fun r => D.a2 σ (v r) := by
  have e : D.ck σ = 1 := by simp [PBAtEveryPrime.ck, (D.Chi_act_trivial_on_De σ hσ).1]
  simp [ConstantClassModuloVectorDataAtEveryPrime.star, e, (D.Trivial_on_De σ hσ).1, (D.Trivial_on_De σ hσ).2, D.toPBAtEveryPrime.bracket_zero₂]

theorem twistedAction_one₂_atEveryPrime (v : Fin R → IteratedPowerSeries D.K) : D.star 1 v = v := by
  rw [twistedAction_eq_a2_of_mem_De₂_atEveryPrime D D.De.one_mem]; funext r; exact D.toPBAtEveryPrime.a2_one _

theorem ThP_U_mulVec_a2_atEveryPrime (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) :
    ThP D.T (D.U σ *ᵥ fun r => D.a2 σ (v r)) = D.U σ *ᵥ fun r => D.a2 σ (ThP D.T v r) := by
  funext i
  have e1 : (fun r => D.a2 σ (ThP D.T v r)) =
      (fun r => PlaneEulerOperator (D.a2 σ (v r))) + D.T.map (D.a2 σ) *ᵥ fun r => D.a2 σ (v r) := by
    rw [← a2_mulVec_atEveryPrime]; funext r
    simp only [ThP, map_add, Pi.add_apply]; congr 1; exact coeffMapRescale_planeEulerOperator _ _ _
  rw [e1, Matrix.mulVec_add, Matrix.mulVec_mulVec, D.U_T, Matrix.add_mulVec, ThP, Matrix.mulVec_mulVec]
  simp only [Pi.add_apply, ← add_assoc]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Ep_finset_sum, planeEulerOperator_mul, Finset.sum_add_distrib, Matrix.map_apply]
  ring

theorem eigQ_U_mulVec_a2_atEveryPrime (σ : D.Γ) {x : D.K} {v : Fin R → IteratedPowerSeries D.K} (hv : IsPlaneEigenvectorModulo D.T D.cu x v) :
    IsPlaneEigenvectorModulo D.T D.cu (D.ck σ * σ • x) (D.U σ *ᵥ fun r => D.a2 σ (v r)) := by
  have e2 : (fun r => D.a2 σ ((ThP D.T v - (1 + kC x * X : IteratedPowerSeries D.K) • v) r)) = (fun r => D.a2 σ (ThP D.T v r)) -
      (1 + kC (D.ck σ * σ • x) * X : IteratedPowerSeries D.K) • fun r => D.a2 σ (v r) := by
    funext r
    have eX : D.a2 σ X = kC (D.ck σ) * X := coeffMapRescale_X _ _
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_add, map_one, a2_kC_atEveryPrime, eX]; ring
  unfold IsPlaneEigenvectorModulo at hv ⊢
  rw [ThP_U_mulVec_a2_atEveryPrime, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← e2, wedge_cu_action_atEveryPrime, hv]
  simp [show (fun _ : Fin (R * R) => (0 : IteratedPowerSeries D.K)) = 0 from rfl]

theorem eigQ_ex_smul_atEveryPrime {x : D.K} {v : Fin R → IteratedPowerSeries D.K} (hv : IsPlaneEigenvectorModulo D.T D.cu x v) (b c : D.K) :
    IsPlaneEigenvectorModulo D.T D.cu (x + b) ((ex b c : IteratedPowerSeries D.K) • v) := by
  rw [eigQ_iff_eigP_wedge_cu_atEveryPrime] at hv ⊢
  rw [wedge_smul_right]; exact isThetaEigenvector_planeExp_smul hv b c

theorem eigQ_C_smul_atEveryPrime {x : D.K} {v : Fin R → IteratedPowerSeries D.K} (hv : IsPlaneEigenvectorModulo D.T D.cu x v) (f : PowerSeries D.K) :
    IsPlaneEigenvectorModulo D.T D.cu x ((C f : IteratedPowerSeries D.K) • v) := by
  rw [eigQ_iff_eigP_wedge_cu_atEveryPrime] at hv ⊢
  rw [wedge_smul_right]; exact eig_C hv f

theorem eigQ_sum_atEveryPrime {x : D.K} {v : Fin m → Fin R → IteratedPowerSeries D.K} (hv : ∀ l, IsPlaneEigenvectorModulo D.T D.cu x (v l)) :
    IsPlaneEigenvectorModulo D.T D.cu x (∑ l, v l) := by
  rw [eigQ_iff_eigP_wedge_cu_atEveryPrime, wedge_sum_right]
  exact isThetaEigenvector_sum fun l => (eigQ_iff_eigP_wedge_cu_atEveryPrime D _ _).mp (hv l)

theorem eigQ_twistedAction_atEveryPrime (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : IsPlaneEigenvectorModulo D.T D.cu D.x v) :
    IsPlaneEigenvectorModulo D.T D.cu D.x (D.star σ v) := by
  have h1 := eigQ_C_smul_atEveryPrime D (eigQ_ex_smul_atEveryPrime D (eigQ_U_mulVec_a2_atEveryPrime D σ hv) (D.β (-D.κ σ)) (D.γ (-D.κ σ))) (C (D.ck σ)⁻¹)
  rw [smul_smul, (D.toPBAtEveryPrime.β_neg _).1, D.κ_β, show ∀ a b : D.K, a + -(a - b) = b from fun a b => by ring] at h1
  simpa only [ConstantClassModuloVectorDataAtEveryPrime.star, PBAtEveryPrime.br, (D.toPBAtEveryPrime.β_neg _).1, D.κ_β, kC, RingHom.comp_apply] using h1

theorem wedge_twistedAction_atEveryPrime (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) : wg D.cu (D.star σ v) =
    (kC ((D.ck σ)⁻¹ * (D.ck σ)⁻¹) * D.br (-D.κ σ) : IteratedPowerSeries D.K) •
      (matrixTensorProduct (D.U σ) (D.U σ) *ᵥ fun q => D.a2 σ (wg D.cu v q)) := by
  rw [ConstantClassModuloVectorDataAtEveryPrime.star, wedge_smul_right, wedge_cu_action_atEveryPrime, smul_smul, map_mul, mul_right_comm]

theorem wedge_twistedAction_congr_atEveryPrime (σ : D.Γ) {u v : Fin R → IteratedPowerSeries D.K} (huv : wg D.cu u = wg D.cu v) :
    wg D.cu (D.star σ u) = wg D.cu (D.star σ v) := by rw [wedge_twistedAction_atEveryPrime, wedge_twistedAction_atEveryPrime, huv]

theorem wedge_twistedAction_of_mem_De_atEveryPrime {σ : D.Γ} (hσ : σ ∈ D.De) (v : Fin R → IteratedPowerSeries D.K) (q : Fin (R * R)) :
    wg D.cu (D.star σ v) q = D.a2 σ (wg D.cu v q) := by
  have e : D.ck σ = 1 := by simp [PBAtEveryPrime.ck, (D.Chi_act_trivial_on_De σ hσ).1]
  have h1 := D.MulVec_cusp_eq_smul σ
  rw [e, (D.Trivial_on_De σ hσ).1, one_mulVec, map_one, one_smul] at h1
  rw [twistedAction_eq_a2_of_mem_De₂_atEveryPrime D hσ, ringHom_map_wedge, h1]

theorem d_twistedAction_eq_zero₂_atEveryPrime (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : D.d v = 0) : D.d (D.star σ v) = 0 := by
  unfold ConstantClassModuloVectorDataAtEveryPrime.d at hv ⊢
  rw [ConstantClassModuloVectorDataAtEveryPrime.star, planeDifferential_smul, D.U_d, hv, map_zero, mul_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
