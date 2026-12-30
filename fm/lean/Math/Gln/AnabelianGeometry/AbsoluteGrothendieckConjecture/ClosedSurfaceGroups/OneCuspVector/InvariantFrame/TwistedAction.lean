import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.TwistedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} (D : PDc p h R)

theorem a2_C_eq_C_map (σ : D.Γ) (f : PowerSeries D.K) :
    D.a2 σ (C f : IteratedPowerSeries D.K) = C (PowerSeries.map (MulSemiringAction.toRingHom D.Γ D.K σ) f) := coeffMapRescale_C _ _ _

theorem a2_kC_eq_kC_smul (σ : D.Γ) (a : D.K) : D.a2 σ (kC a) = kC (σ • a) := by
  simp only [kC, RingHom.comp_apply, a2_C_eq_C_map, PowerSeries.map_C]; rfl

theorem smul_ck_eq (σ τ : D.Γ) : σ • D.ck τ = D.ck τ := D.planePadicIntFixed σ _

theorem kappa_mul_cocycle (σ τ : D.Γ) : D.κ (σ * τ) = D.κ σ + D.act σ (D.κ τ) := by
  apply D.toPB.β_inj
  have e : D.β (D.act σ (D.κ τ)) = D.ck σ * σ • D.β (D.κ τ) := D.β_act σ _
  rw [(D.toPB.β_add _ _).1, e, D.κ_β, D.κ_β, D.κ_β, D.toPB.character_mul₃, smul_sub, smul_mul', smul_ck_eq, mul_smul]
  ring

theorem twistedAction_smul (σ : D.Γ) (a : IteratedPowerSeries D.K) (v : Fin R → IteratedPowerSeries D.K) :
    D.star σ (a • v) = D.a2 σ a • D.star σ v := by
  have e : (fun r => D.a2 σ ((a • v) r)) = D.a2 σ a • fun r => D.a2 σ (v r) := by funext r; simp
  simp only [PDc.star, e, Matrix.mulVec_smul]; rw [smul_comm]

theorem twistedAction_sum (σ : D.Γ) (v : Fin m → Fin R → IteratedPowerSeries D.K) : D.star σ (∑ l, v l) = ∑ l, D.star σ (v l) := by
  have e : (fun r => D.a2 σ ((∑ l, v l) r)) = ∑ l, fun r => D.a2 σ (v l r) := by funext r; simp
  simp only [PDc.star, e, Matrix.mulVec_sum, Finset.smul_sum]

theorem twistedAction_ivC (σ : D.Γ) (e : Fin m → Fin R → IteratedPowerSeries D.K) (G : Matrix (Fin m) (Fin m) (PowerSeries D.K)) :
    (fun i => D.star σ (ivC e G i)) = ivC (fun i => D.star σ (e i)) (ccS σ G) := by
  funext i
  simp only [ivC, twistedAction_sum, twistedAction_smul, a2_C_eq_C_map, ccS, Matrix.map_apply]

theorem a2_mulVec_eq (σ : D.Γ) (U : Matrix (Fin R) (Fin R) (IteratedPowerSeries D.K)) (v : Fin R → IteratedPowerSeries D.K) :
    (fun r => D.a2 σ ((U *ᵥ v) r)) = U.map (D.a2 σ) *ᵥ fun r => D.a2 σ (v r) := by
  funext r; simp [Matrix.mulVec, dotProduct]

theorem twistedAction_mul (σ τ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) : D.star (σ * τ) v = D.star σ (D.star τ v) := by
  rw [PDc.star.eq_1 D τ, twistedAction_smul, PDc.star, PDc.star, a2_mulVec_eq, Matrix.mulVec_mulVec, ← D.U_mul, smul_smul]
  simp only [← D.toPB.a2_mul]
  congr 1
  rw [map_mul, a2_kC_eq_kC_smul, D.toPB.planeAction_bracket, kappa_mul_cocycle, neg_add, D.toPB.bracket_add₃, D.toPB.character_mul₃, mul_inv, map_mul,
    smul_inv'', smul_ck_eq, map_neg]
  ring

theorem twistedAction_eq_a2_of_mem_De {σ : D.Γ} (hσ : σ ∈ D.De) (v : Fin R → IteratedPowerSeries D.K) : D.star σ v = fun r => D.a2 σ (v r) := by
  have e : D.ck σ = 1 := by simp [PB.ck, (D.Chi_act_trivial_on_De σ hσ).1]
  simp [PDc.star, e, (D.Trivial_on_De σ hσ).1, (D.Trivial_on_De σ hσ).2, D.toPB.bracket_zero₂]

theorem twistedAction_one (v : Fin R → IteratedPowerSeries D.K) : D.star 1 v = v := by
  rw [twistedAction_eq_a2_of_mem_De D D.De.one_mem]; funext r; exact D.toPB.a2_one _

theorem eigP_U_mulVec_a2 (σ : D.Γ) {x : D.K} {v : Fin R → IteratedPowerSeries D.K} (hv : IsThetaEigenvector D.T x v) :
    IsThetaEigenvector D.T (D.ck σ * σ • x) (D.U σ *ᵥ fun r => D.a2 σ (v r)) := by
  intro i
  have h1 : ThP D.T (D.U σ *ᵥ fun r => D.a2 σ (v r)) i = (D.U σ *ᵥ fun r => D.a2 σ (ThP D.T v r)) i := by
    have e1 : (fun r => D.a2 σ (ThP D.T v r)) =
        (fun r => PlaneEulerOperator (D.a2 σ (v r))) + D.T.map (D.a2 σ) *ᵥ fun r => D.a2 σ (v r) := by
      rw [← a2_mulVec_eq]; funext r
      simp only [ThP, map_add, Pi.add_apply]; congr 1; exact coeffMapRescale_planeEulerOperator _ _ _
    rw [e1, Matrix.mulVec_add, Matrix.mulVec_mulVec, D.U_T, Matrix.add_mulVec, ThP, Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, ← add_assoc]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Ep_finset_sum, planeEulerOperator_mul, Finset.sum_add_distrib, Matrix.map_apply]
    ring
  have e2 : (fun r => D.a2 σ (ThP D.T v r)) = (1 + kC (D.ck σ * σ • x) * X) • fun r => D.a2 σ (v r) := by
    funext r
    have eX : D.a2 σ X = kC (D.ck σ) * X := coeffMapRescale_X _ _
    rw [hv r, map_mul, map_add, map_mul, map_one, a2_kC_eq_kC_smul, eX, map_mul, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, e2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

theorem eigP_twistedAction (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : IsThetaEigenvector D.T D.x v) : IsThetaEigenvector D.T D.x (D.star σ v) := by
  have h1 := eig_C (isThetaEigenvector_planeExp_smul (eigP_U_mulVec_a2 D σ hv) (D.β (-D.κ σ)) (D.γ (-D.κ σ))) (C (D.ck σ)⁻¹)
  rw [smul_smul, (D.toPB.β_neg _).1, D.κ_β, show ∀ a b : D.K, a + -(a - b) = b from fun a b => by ring] at h1
  simpa only [PDc.star, PB.br, (D.toPB.β_neg _).1, D.κ_β, kC, RingHom.comp_apply] using h1

theorem d_twistedAction_eq_zero (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : D.d v = 0) : D.d (D.star σ v) = 0 := by
  unfold PDc.d at hv ⊢
  rw [PDc.star, planeDifferential_smul, D.U_d, hv, map_zero, mul_zero]

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
