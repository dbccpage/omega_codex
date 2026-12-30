import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.SemilinearMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.JetCoordinates

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js AbsoluteGrothendieck.TransportRankOne.Tra MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tr_P_map {h h1 : ℕ} (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h1 → ℤ_[p]) (f : padicIntMvPowerSeries p h) :
    SenEquivariantTransport.semilinearPushforwardRingHom σ0 M (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f) = MvPowerSeries.map (GaussFieldAbelConverse.zc p) (psh p M f) := by
  rw [SenEquivariantTransport.semilinearPushforwardRingHom_apply, ← rankOneBaseCp_iota_eq_zc, SenEquivariantTransport.semilinear_pushforward_map_iota]

theorem semilinearMatrix_equivariant_mod_weight_one {h h1 R R1 n : ℕ} {act : OpenInertiaAction p h} {act1 : OpenInertiaAction p h1}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {U1 : padicInertiaSubgroup p → Matrix (Fin R1) (Fin R1) (padicIntMvPowerSeries p h1)}
    (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h1 → ℤ_[p]) (τ τ1 : padicInertiaSubgroup p)
    (hP : ∀ f, jetInertiaActionRingHom act1 τ1 (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M f) = SenEquivariantTransport.semilinearPushforwardRingHom σ0 M (jetInertiaActionRingHom act τ f))
    (δ : Fin R → Fin h → ℤ_[p]) (Φ : Matrix (Fin R1) (Fin R) (padicIntMvPowerSeries p h1)) (Y : padicIntMvPowerSeries p h1)
    (nn : Fin R1 → padicIntMvPowerSeries p h1) (W : Fin n → Fin R1 → padicIntMvPowerSeries p h1)
    (h2 : ∀ r, auxiliaryActionDatum p act1 U1 τ1 (fun i => Φ i r) - (Y • Φ *ᵥ (fun j => psh p M (U τ j r)) -
      psh p M (dZ p δ fun j => U τ j r) • nn) ∈ Submodule.span (padicIntMvPowerSeries p h1) (Set.range W)) (k : ℕ)
    (x : Fin R → padicComplexPowerSeries p h) :
    semilinearVectorAction₂ p act1 U1 τ1 (tr_G (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) (Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) x) -
      (MvPowerSeries.map (GaussFieldAbelConverse.zc p) Y •
        tr_G (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) (Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) (semilinearVectorAction₂ p act U τ x) -
      SenEquivariantTransport.semilinearPushforwardRingHom σ0 M (semilinearVectorAction₂ p act U τ x ⬝ᵥ fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r) - 1)) •
        fun i => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (nn i)) ∈ tr_Z W k := by
  have h3 := Submodule.sum_mem (tr_Z W k) (t := Finset.univ) fun r _ =>
    (tr_Z W k).smul_mem (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M (jetInertiaActionRingHom act τ (x r))) (tr_Z_span W k (h2 r))
  convert h3 using 1
  have e1 : ∀ r, (fun i => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (auxiliaryActionDatum p act1 U1 τ1 (fun i => Φ i r) i)) =
      semilinearVectorAction₂ p act1 U1 τ1 (fun i => (Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) i r) :=
    fun r => (vectorAction_map_coefficients act1 U1 τ1 _).symm
  rw [tr_G_sum _ _ x, vectorAction_eq_semilinearMatrix act1, map_sum, vectorAction_eq_semilinearMatrix act U τ x, tr_G_sum _ _ x, map_sum, sum_dotProduct, map_sum,
    Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, hP, ← vectorAction_eq_semilinearMatrix, ← e1, smul_dotProduct, smul_eq_mul, map_mul]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, tr_G_apply, Matrix.mulVec, dotProduct,
    map_sum, Matrix.map_apply, dZ, ← tr_P_map σ0 M]
  ring

theorem semilinearMatrix_senOperator_commutator {d e R d1 e1 R1 : ℕ}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {c1 : Fin (d1 + 1) → (padicRationalSpace p (d1 + 1 + e1) →+ ℂ_[p])}
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (T1 : Matrix (Fin R1) (Fin R1) (padicComplexPowerSeries p (d1 + 1 + e1)))
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {t1 : Fin (d1 + 1) → padicComplexPowerSeries p (d1 + 1 + e1)}
    (P : padicComplexPowerSeries p (d + 1 + e) →+* padicComplexPowerSeries p (d1 + 1 + e1))
    (hE : ∀ f, P (senDerivation₂ p d e c t f) = senDerivation₂ p d1 e1 c1 t1 (P f))
    (Φ : Matrix (Fin R1) (Fin R) (padicComplexPowerSeries p (d1 + 1 + e1))) (α : padicComplexPowerSeries p (d1 + 1 + e1))
    (x : Fin R → padicComplexPowerSeries p (d + 1 + e)) :
    tr_G P (Φ.map (senDerivation₂ p d1 e1 c1 t1) + T1 * Φ - Φ * T.map P - α • Φ) x =
      senThetaOperator c1 t1 T1 (tr_G P Φ x) - α • tr_G P Φ x - tr_G P Φ (senThetaOperator c t T x) := by
  have e3 : (fun r => P (senThetaOperator c t T x r)) =
      (fun r => senDerivation₂ p d1 e1 c1 t1 (P (x r))) + T.map P *ᵥ fun r => P (x r) := by
    funext r
    show P (senDerivation₂ p d e c t (x r) + T.mulVec x r) = _
    rw [map_add, hE, RingHom.map_mulVec]
    rfl
  simp only [tr_G_apply, e3, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add]
  funext i
  show _ = senDerivation₂ p d1 e1 c1 t1 _ + _ - _ - _
  simp only [Pi.sub_apply, Pi.add_apply]
  have e2 : senDerivation₂ p d1 e1 c1 t1 ((Φ *ᵥ fun r => P (x r)) i) = (Φ.map (senDerivation₂ p d1 e1 c1 t1) *ᵥ fun r => P (x r)) i +
      (Φ *ᵥ fun r => senDerivation₂ p d1 e1 c1 t1 (P (x r))) i := by
    simp only [Matrix.mulVec, dotProduct, senDerivation_sum, senDerivation_mul, Matrix.map_apply, Finset.sum_add_distrib]
  rw [e2]
  ring

theorem tr_act_d {h R : ℕ} {act : OpenInertiaAction p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {σ : padicInertiaSubgroup p}
    {δ : Fin R → Fin h → ℤ_[p]} (h1 : ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m))
    (x : Fin R → padicComplexPowerSeries p h) :
    jetInertiaActionRingHom act σ (x ⬝ᵥ fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r) - 1)) =
      semilinearVectorAction₂ p act U σ x ⬝ᵥ fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r) - 1) := by
  have h4 : ∀ r, jetInertiaActionRingHom act σ (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r) - 1)) =
      ∑ l, MvPowerSeries.map (GaussFieldAbelConverse.zc p) (U σ l r) * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ l) - 1) := fun r => by
    have h5 := congrArg (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) (h1 (Pi.single r 1))
    rw [OpenGroupFoxCalculus.omv_single_eq_column, show dZ p δ (Pi.single r 1) = th p (δ r) - 1 by simp [dZ, Pi.single_apply]] at h5
    rw [actH_map, ← h5, dZ, map_sum]
    exact Finset.sum_congr rfl fun l _ => map_mul _ _ _
  rw [vectorAction_eq_semilinearMatrix]
  simp only [tr_G_apply, dotProduct, Matrix.mulVec, map_sum, map_mul (jetInertiaActionRingHom act σ), h4, Finset.mul_sum,
    Finset.sum_mul, Matrix.map_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
