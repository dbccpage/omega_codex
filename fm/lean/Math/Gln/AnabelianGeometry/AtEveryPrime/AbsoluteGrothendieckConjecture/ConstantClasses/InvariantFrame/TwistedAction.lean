import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.TwistedAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Basic

namespace AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} (D : PlaneClassDataAtEveryPrime p h R)

theorem planeAction_C_atEveryPrime (σ : D.Γ) (f : PowerSeries D.K) :
    D.a2 σ (C f : IteratedPowerSeries D.K) = C (PowerSeries.map (MulSemiringAction.toRingHom D.Γ D.K σ) f) := coeffMapRescale_C _ _ _

theorem a2_kC₂_atEveryPrime (σ : D.Γ) (a : D.K) : D.a2 σ (kC a) = kC (σ • a) := by
  simp only [kC, RingHom.comp_apply, planeAction_C_atEveryPrime, PowerSeries.map_C]; rfl

theorem smul_ck_atEveryPrime (σ τ : D.Γ) : σ • D.ck τ = D.ck τ := D.planePadicIntFixed σ _

theorem kappa_mul_cocycle₃_atEveryPrime (σ τ : D.Γ) : D.κ (σ * τ) = D.κ σ + D.act σ (D.κ τ) := by
  apply D.toPBAtEveryPrime.β_inj
  have e : D.β (D.act σ (D.κ τ)) = D.ck σ * σ • D.β (D.κ τ) := D.β_act σ _
  rw [(D.toPBAtEveryPrime.β_add _ _).1, e, D.κ_β, D.κ_β, D.κ_β, D.toPBAtEveryPrime.character_mul₃, smul_sub, smul_mul', smul_ck_atEveryPrime, mul_smul]
  ring

theorem starAction_smul_atEveryPrime (σ : D.Γ) (a : IteratedPowerSeries D.K) (v : Fin R → IteratedPowerSeries D.K) :
    D.star σ (a • v) = D.a2 σ a • D.star σ v := by
  have e : (fun r => D.a2 σ ((a • v) r)) = D.a2 σ a • fun r => D.a2 σ (v r) := by funext r; simp
  simp only [PlaneClassDataAtEveryPrime.star, e, Matrix.mulVec_smul]; rw [smul_comm]

theorem starAction_sum_atEveryPrime (σ : D.Γ) (v : Fin m → Fin R → IteratedPowerSeries D.K) : D.star σ (∑ l, v l) = ∑ l, D.star σ (v l) := by
  have e : (fun r => D.a2 σ ((∑ l, v l) r)) = ∑ l, fun r => D.a2 σ (v l r) := by funext r; simp
  simp only [PlaneClassDataAtEveryPrime.star, e, Matrix.mulVec_sum, Finset.smul_sum]

theorem star_C_atEveryPrime (σ : D.Γ) (e : Fin m → Fin R → IteratedPowerSeries D.K) (G : Matrix (Fin m) (Fin m) (PowerSeries D.K)) :
    (fun i => D.star σ (ivC e G i)) = ivC (fun i => D.star σ (e i)) (ccS σ G) := by
  funext i
  simp only [ivC, starAction_sum_atEveryPrime, starAction_smul_atEveryPrime, planeAction_C_atEveryPrime, ccS, Matrix.map_apply]

theorem planeAction_mulVec_atEveryPrime (σ : D.Γ) (U : Matrix (Fin R) (Fin R) (IteratedPowerSeries D.K)) (v : Fin R → IteratedPowerSeries D.K) :
    (fun r => D.a2 σ ((U *ᵥ v) r)) = U.map (D.a2 σ) *ᵥ fun r => D.a2 σ (v r) := by
  funext r; simp [Matrix.mulVec, dotProduct]

theorem starAction_mul_atEveryPrime (σ τ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) : D.star (σ * τ) v = D.star σ (D.star τ v) := by
  rw [PlaneClassDataAtEveryPrime.star.eq_1 D τ, starAction_smul_atEveryPrime, PlaneClassDataAtEveryPrime.star, PlaneClassDataAtEveryPrime.star, planeAction_mulVec_atEveryPrime, Matrix.mulVec_mulVec, ← D.U_mul, smul_smul]
  simp only [← D.toPBAtEveryPrime.a2_mul]
  congr 1
  rw [map_mul, a2_kC₂_atEveryPrime, D.toPBAtEveryPrime.planeAction_bracket, kappa_mul_cocycle₃_atEveryPrime, neg_add, D.toPBAtEveryPrime.bracket_add₃, D.toPBAtEveryPrime.character_mul₃, mul_inv, map_mul,
    smul_inv'', smul_ck_atEveryPrime, map_neg]
  ring

theorem star_eq_a2_of_mem_De_atEveryPrime {σ : D.Γ} (hσ : σ ∈ D.De) (v : Fin R → IteratedPowerSeries D.K) : D.star σ v = fun r => D.a2 σ (v r) := by
  have e : D.ck σ = 1 := by simp [PBAtEveryPrime.ck, (D.Chi_act_trivial_on_De σ hσ).1]
  simp [PlaneClassDataAtEveryPrime.star, e, (D.Trivial_on_De σ hσ).1, (D.Trivial_on_De σ hσ).2, D.toPBAtEveryPrime.bracket_zero₂]

theorem starAction_one_atEveryPrime (v : Fin R → IteratedPowerSeries D.K) : D.star 1 v = v := by
  rw [star_eq_a2_of_mem_De_atEveryPrime D D.De.one_mem]; funext r; exact D.toPBAtEveryPrime.a2_one _

theorem isThetaEigenvector_mulVec_planeAction_atEveryPrime (σ : D.Γ) {x : D.K} {v : Fin R → IteratedPowerSeries D.K} (hv : IsThetaEigenvector D.T x v) :
    IsThetaEigenvector D.T (D.ck σ * σ • x) (D.U σ *ᵥ fun r => D.a2 σ (v r)) := by
  intro i
  have h1 : ThP D.T (D.U σ *ᵥ fun r => D.a2 σ (v r)) i = (D.U σ *ᵥ fun r => D.a2 σ (ThP D.T v r)) i := by
    have e1 : (fun r => D.a2 σ (ThP D.T v r)) =
        (fun r => PlaneEulerOperator (D.a2 σ (v r))) + D.T.map (D.a2 σ) *ᵥ fun r => D.a2 σ (v r) := by
      rw [← planeAction_mulVec_atEveryPrime]; funext r
      simp only [ThP, map_add, Pi.add_apply]; congr 1; exact coeffMapRescale_planeEulerOperator _ _ _
    rw [e1, Matrix.mulVec_add, Matrix.mulVec_mulVec, D.U_T, Matrix.add_mulVec, ThP, Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, ← add_assoc]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Ep_finset_sum, planeEulerOperator_mul, Finset.sum_add_distrib, Matrix.map_apply]
    ring
  have e2 : (fun r => D.a2 σ (ThP D.T v r)) = (1 + kC (D.ck σ * σ • x) * X) • fun r => D.a2 σ (v r) := by
    funext r
    have eX : D.a2 σ X = kC (D.ck σ) * X := coeffMapRescale_X _ _
    rw [hv r, map_mul, map_add, map_mul, map_one, a2_kC₂_atEveryPrime, eX, map_mul, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, e2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

theorem star_eig_atEveryPrime (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : IsThetaEigenvector D.T D.x v) : IsThetaEigenvector D.T D.x (D.star σ v) := by
  have h1 := eig_C (isThetaEigenvector_planeExp_smul (isThetaEigenvector_mulVec_planeAction_atEveryPrime D σ hv) (D.β (-D.κ σ)) (D.γ (-D.κ σ))) (C (D.ck σ)⁻¹)
  rw [smul_smul, (D.toPBAtEveryPrime.β_neg _).1, D.κ_β, show ∀ a b : D.K, a + -(a - b) = b from fun a b => by ring] at h1
  simpa only [PlaneClassDataAtEveryPrime.star, PBAtEveryPrime.br, (D.toPBAtEveryPrime.β_neg _).1, D.κ_β, kC, RingHom.comp_apply] using h1

theorem star_d_atEveryPrime (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : D.d v = 0) : D.d (D.star σ v) = 0 := by
  unfold PlaneClassDataAtEveryPrime.d at hv ⊢
  rw [PlaneClassDataAtEveryPrime.star, planeDifferential_smul, D.U_d, hv, map_zero, mul_zero]

end

end AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
