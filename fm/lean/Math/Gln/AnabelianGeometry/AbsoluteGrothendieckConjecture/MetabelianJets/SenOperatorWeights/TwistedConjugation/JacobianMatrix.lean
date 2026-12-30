import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.EndomorphismMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.FoxDerivativeIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Composition

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def liftTwistedConj (X : SurfaceGroupLiftData p) (w : X.Ph) (σ : X.H0) (y : X.Ph) : X.Ph := w * X.ρt σ y * w⁻¹

theorem pr_liftTwistedConj (X : SurfaceGroupLiftData p) (w : X.Ph) (σ : X.H0) (y : X.Ph) :
    X.pr (liftTwistedConj X w σ y) = X.pr w * X.ρ σ (X.pr y) * (X.pr w)⁻¹ := by
  simp only [liftTwistedConj, map_mul, map_inv, X.lift.2.2.2.2.2.2.2.1 σ y]

theorem liftTwistedConj_mul (X : SurfaceGroupLiftData p) (w : X.Ph) (σ : X.H0) (x y : X.Ph) :
    liftTwistedConj X w σ (x * y) = liftTwistedConj X w σ x * liftTwistedConj X w σ y := by
  simp only [liftTwistedConj, map_mul]; group

theorem continuous_liftTwistedConj (X : SurfaceGroupLiftData p) (w : X.Ph) (σ : X.H0) : Continuous (liftTwistedConj X w σ) :=
  (continuous_const.mul ((X.lift.2.2.2.2.2.2.1 : Continuous fun q : X.H0 × X.Ph => X.ρt q.1 q.2).comp
    (continuous_const.prodMk continuous_id))).mul continuous_const

theorem isHom_module_ab_comp_pr {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) : ∀ i, IsHom p (M.V.comap X.pr) fun y => M.ab (X.pr y) i :=
  fun i => ⟨(M.pair.2.2.1 i).1.comp X.lift.2.2.1.continuousOn fun _ hy => hy,
    fun x hx y hy => by
      show M.ab (X.pr (x * y)) i = M.ab (X.pr x) i + M.ab (X.pr y) i
      rw [map_mul]; exact (M.pair.2.2.1 i).2 _ hx _ hy⟩

def twistJacobian (X : SurfaceGroupLiftData p) (M : OpenSubgroupAugmentationModule X) (w : X.Ph) (σ : X.H0) : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h) :=
  Matrix.of fun l r => M.D (liftTwistedConj X w σ (M.b r : X.Ph)) l

theorem foxDerivation_liftTwistedConj_eq_mulVec {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) (w : X.Ph) (σ : X.H0) (π : Fin M.h → Fin M.h → ℤ_[p])
    (hV : ∀ y ∈ M.V, X.pr w * X.ρ σ y * (X.pr w)⁻¹ ∈ M.V)
    (hπ : ∀ z ∈ M.V, M.ab (X.pr w * X.ρ σ z * (X.pr w)⁻¹) = ∑ i, M.ab z i • π i) :
    ∀ y ∈ M.V.comap X.pr, M.D (liftTwistedConj X w σ y) = (twistJacobian X M w σ).mulVec fun r => binomialSubstRingHom π (M.D y r) := by
  intro y hy
  funext l
  have hF := M.foxDerivationMatrix
  have hm : ∀ v : M.V.comap X.pr, liftTwistedConj X w σ v ∈ M.V.comap X.pr := fun v => by
    show X.pr _ ∈ M.V
    rw [pr_liftTwistedConj]; exact hV _ v.2
  have hcont : Continuous fun v : M.V.comap X.pr => (⟨liftTwistedConj X w σ v, hm v⟩ : M.V.comap X.pr) :=
    ((continuous_liftTwistedConj X w σ).comp continuous_subtype_val).subtype_mk _
  refine crossedMap_ext_of_basis (p := p) (h := M.h) M.free (a := fun v : M.V.comap X.pr => M.ab (X.pr (liftTwistedConj X w σ v)))
    (fun v u => by
      show M.ab (X.pr (liftTwistedConj X w σ ((v : X.Ph) * u))) = _
      rw [liftTwistedConj_mul, map_mul]; exact ab_map_mul_of_isHom M.pair.2.2.1 (hm v) (hm u))
    (fun k => (AbsoluteGrothendieck.TransportRankOne.Tra.isLocallyConstant_toZModPow_of_isHom₂ (isHom_module_ab_comp_pr M) k).comp_continuous hcont)
    (E1 := fun v : M.V.comap X.pr => M.D (liftTwistedConj X w σ v) l)
    (E2 := fun v : M.V.comap X.pr => (twistJacobian X M w σ).mulVec (fun r => binomialSubstRingHom π (M.D (v : X.Ph) r)) l)
    (fun v u => by
      show M.D (liftTwistedConj X w σ ((v : X.Ph) * u)) l = _
      rw [liftTwistedConj_mul, hF.1 _ (hm v) _ (hm u)]; rfl)
    (fun v u => by
      show (twistJacobian X M w σ).mulVec (fun r => binomialSubstRingHom π (M.D ((v : X.Ph) * u) r)) l = _
      rw [hF.1 _ v.2 _ u.2]
      have e : (fun r => binomialSubstRingHom π ((M.D (v : X.Ph) + th p (M.ab (X.pr v)) • M.D (u : X.Ph)) r)) =
          (fun r => binomialSubstRingHom π (M.D (v : X.Ph) r)) +
            th p (M.ab (X.pr (liftTwistedConj X w σ v))) • fun r => binomialSubstRingHom π (M.D (u : X.Ph) r) := by
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, binomialSubstRingHom_binomialMonomial]
        rw [pr_liftTwistedConj, hπ _ v.2]
      rw [e, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl)
    (fun k => (hF.2.2.2.1 k l).comp_continuous hcont)
    (fun k => by
      have hsub : padicSeriesMaximalIdeal p M.h ^ k ≤ (padicSeriesMaximalIdeal p M.h ^ k).comap (binomialSubstRingHom π) := fun f hf => binomialSubstRingHom_mem_pow _ k hf
      have e : (fun v : M.V.comap X.pr => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k)
          ((twistJacobian X M w σ).mulVec (fun r => binomialSubstRingHom π (M.D (v : X.Ph) r)) l)) =
          (fun x : Fin M.R → padicIntMvPowerSeries p M.h ⧸ padicSeriesMaximalIdeal p M.h ^ k =>
            ∑ r, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (twistJacobian X M w σ l r) *
              Ideal.quotientMap (padicSeriesMaximalIdeal p M.h ^ k) (binomialSubstRingHom π) hsub (x r)) ∘
          fun v : M.V.comap X.pr => fun r => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.Ph) r) := by
        funext v
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Ideal.quotientMap_mk]
      rw [e]
      exact (isLocallyConstant_pi_fin fun r => hF.2.2.2.1 k r).comp _)
    (fun r => by
      show M.D (liftTwistedConj X w σ ((M.b r : M.V.comap X.pr) : X.Ph)) l =
        (twistJacobian X M w σ).mulVec (fun r' => binomialSubstRingHom π (M.D ((M.b r : M.V.comap X.pr) : X.Ph) r')) l
      rw [hF.2.1 r]
      have e : (fun r' => binomialSubstRingHom π ((Pi.single (Fin.castAdd 0 r) (1 : padicIntMvPowerSeries p M.h) : Fin M.R → _) r')) =
          Pi.single r 1 := by
        funext r'
        rcases eq_or_ne r' r with rfl | hr
        · simp [Fin.castAdd]
        · rw [Pi.single_eq_of_ne (show r' ≠ Fin.castAdd 0 r from hr), map_zero, Pi.single_eq_of_ne hr]
      rw [e, Matrix.mulVec_single_one]; rfl)
    ⟨y, hy⟩

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
