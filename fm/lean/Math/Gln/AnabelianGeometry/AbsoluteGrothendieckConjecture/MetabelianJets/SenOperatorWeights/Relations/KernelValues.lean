import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.DifferencesGenerate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.BasisImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.CrossedMapUniqueness

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem linearMap_apply_mem_ideal_smul_top {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {R : ℕ} (I : Ideal A)
    (φ : (Fin R → A) →ₗ[A] M) (v : Fin R → A) (hv : ∀ i, v i ∈ I) : φ v ∈ I • (⊤ : Submodule A M) := by
  classical
  have e : v = ∑ i, v i • Pi.single i (1 : A) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]
  exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact Submodule.smul_mem_smul (hv i) trivial

theorem mem_submodule_of_approx_maxIdeal_pow_via_krull {h R : ℕ} (S : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)) (z : Fin R → padicIntMvPowerSeries p h)
    (hz : ∀ k : ℕ, ∃ s ∈ S, ∀ i, z i - s i ∈ padicSeriesMaximalIdeal p h ^ k) : z ∈ S := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := (Fin R → padicIntMvPowerSeries p h) ⧸ S) _
    (AbsoluteGrothendieck.W72.Th.th_jac (p := p) h)
  have hm : S.mkQ z ∈ (⨅ i : ℕ, (padicSeriesMaximalIdeal p h) ^ i • ⊤ : Submodule (padicIntMvPowerSeries p h) ((Fin R → padicIntMvPowerSeries p h) ⧸ S)) := by
    refine Submodule.mem_iInf _ |>.mpr fun k => ?_
    obtain ⟨s, hs, hzs⟩ := hz k
    have h0 : S.mkQ s = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hs
    have e : S.mkQ z = S.mkQ (z - s) := by rw [map_sub, h0, sub_zero]
    rw [e]
    exact linearMap_apply_mem_ideal_smul_top _ S.mkQ _ hzs
  rw [hK, Submodule.mem_bot] at hm
  exact (Submodule.Quotient.mk_eq_zero S).mp hm

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
