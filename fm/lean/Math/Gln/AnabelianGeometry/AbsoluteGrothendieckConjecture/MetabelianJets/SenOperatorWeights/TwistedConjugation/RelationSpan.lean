import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.Invertibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.BasisDerivative

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pushforward_coeffExtension_eq {h : ℕ} (s : padicAbsGaloisGroup p) (π : Fin h → Fin h → ℤ_[p]) (f : padicIntMvPowerSeries p h) :
    AbsoluteGrothendieck.OpenSubgroupModule.psh p s π (zA p f) = zA p (binomialSubstRingHom π f) := by
  rw [← AbsoluteGrothendieck.TransportRankOne.Tra.psh_eq]; exact SenEquivariantTransport.semilinear_pushforward_map_iota s π f

theorem sum_differential_mul_twistJacobian {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) (w : X.Ph) (σ : X.H0) (s : padicAbsGaloisGroup p) (π : Fin M.h → Fin M.h → ℤ_[p])
    (hd : ∀ y ∈ M.V.comap X.pr, dZ p M.δ (M.D y) = th p (M.ab (X.pr y)) - 1)
    (hV : ∀ y ∈ M.V, X.pr w * X.ρ σ y * (X.pr w)⁻¹ ∈ M.V)
    (hπ : ∀ z ∈ M.V, M.ab (X.pr w * X.ρ σ z * (X.pr w)⁻¹) = ∑ i, M.ab z i • π i) (r : Fin M.R) :
    ∑ l, zA p (th p (M.δ l) - 1) * zA p (twistJacobian X M w σ l r) =
      AbsoluteGrothendieck.OpenSubgroupModule.psh p s π (zA p (th p (M.δ r) - 1)) := by
  have hmem : liftTwistedConj X w σ (M.b r) ∈ M.V.comap X.pr := by
    show X.pr _ ∈ M.V
    rw [pr_liftTwistedConj]; exact hV _ (M.b r).2
  have h1 := hd _ hmem
  rw [pr_liftTwistedConj, hπ _ (M.b r).2] at h1
  have e : ∑ l, zA p (th p (M.δ l) - 1) * zA p (twistJacobian X M w σ l r) =
      zA p (dZ p M.δ (M.D (liftTwistedConj X w σ (M.b r)))) := by
    rw [dZ, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_comm]; rfl
  rw [e, h1, pushforward_coeffExtension_eq, map_sub (binomialSubstRingHom π), map_one, SenEquivariantTransport.binomialSubstRingHom_binomialMonomial, M.δ_eq r]

theorem coeffExtension_sum_smul_mem_span {h R f : ℕ} (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) (c : Fin f → padicIntMvPowerSeries p h) :
    (fun r => zA p ((∑ k, c k • ρ k) r)) ∈ Submodule.span (padicComplexPowerSeries p h) (Set.range fun k r => zA p (ρ k r)) := by
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => zA p (c k), funext fun r => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]

theorem span_twistJacobian_mulVec_relations_eq {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) (w : X.Ph) (σ : X.H0) (s : padicAbsGaloisGroup p) (π : Fin M.h → Fin M.h → ℤ_[p])
    (hs : ∀ y : X.Ph, X.pr y = 1 → M.D y ∈ Submodule.span (padicIntMvPowerSeries p M.h) (Set.range M.ρ))
    (hD : ∀ y ∈ M.V.comap X.pr, M.D (liftTwistedConj X w σ y) = (twistJacobian X M w σ).mulVec fun r => binomialSubstRingHom π (M.D y r)) :
    Submodule.span (padicComplexPowerSeries p M.h) (Set.range fun k => ((twistJacobian X M w σ).map (zA p)).mulVec fun r =>
        AbsoluteGrothendieck.OpenSubgroupModule.psh p s π (zA p (M.ρ k r))) =
      Submodule.span (padicComplexPowerSeries p M.h) (Set.range fun k r => zA p (M.ρ k r)) := by
  have hx : X.pr (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen) = 1 := (X.lift.2.2.2.2.2.1 _).mpr
    (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _)))
  have hq : ∀ k, X.pr (M.q k * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * (M.q k)⁻¹) = 1 := fun k => by simp [hx]
  have hW : ∀ z, X.pr z = 1 → z ∈ M.V.comap X.pr := fun z hz => by
    rw [Subgroup.mem_comap, hz]; exact M.V.one_mem
  have hφ : ∀ w' σ' z, X.pr z = 1 → X.pr (liftTwistedConj X w' σ' z) = 1 := fun w' σ' z hz => by
    rw [pr_liftTwistedConj, hz, map_one, mul_one, mul_inv_cancel]
  have e : (fun k => ((twistJacobian X M w σ).map (zA p)).mulVec fun r => AbsoluteGrothendieck.OpenSubgroupModule.psh p s π (zA p (M.ρ k r))) =
      fun k l => zA p (((twistJacobian X M w σ).mulVec fun r => binomialSubstRingHom π (M.ρ k r)) l) := by
    funext k l
    simp only [pushforward_coeffExtension_eq, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  rw [e]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs _ (hφ w σ _ (hq k)))
    have := coeffExtension_sum_smul_mem_span M.ρ c
    rw [hc, hD _ (hW _ (hq k)), ← M.ρ_eq] at this
    exact this
  · rintro _ ⟨k, rfl⟩
    have h1 := hφ (X.ρt σ⁻¹ w⁻¹) σ⁻¹ _ (hq k)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs _ h1)
    have h2 := hD _ (hW _ h1)
    rw [liftTwistedConj_rightInverse, ← M.ρ_eq, ← hc] at h2
    have h3 : M.ρ k = ∑ j, binomialSubstRingHom π (c j) • (twistJacobian X M w σ).mulVec fun r => binomialSubstRingHom π (M.ρ j r) := by
      rw [h2]
      funext l
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
    have := coeffExtension_sum_smul_mem_span (fun j => (twistJacobian X M w σ).mulVec fun r => binomialSubstRingHom π (M.ρ j r)) fun j => binomialSubstRingHom π (c j)
    rw [← h3] at this
    exact this

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
