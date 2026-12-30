import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SublatticeBasisStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SublatticeSplittingStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SublatticeRange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SenOperatorCompatibility
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement


namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorRankOne.Stmt

noncomputable section

theorem hol_restriction_integral_series_atEveryPrime (p : ℕ) [Fact p.Prime] (hFun : FunAuxiliaryStatement p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (hlin : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) (g : padicIntMvPowerSeries p M.h) :
    Hol z.β (onZ z.G.io z.β g) := by
  refine ((hFun z.G.CC z.G.io M.h z.β z.G.io_norm hlin).2.2.2.2.2.2.2.2.2 _ fun r hr => ?_).1
  exact AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate g (le_trans (by positivity) hr.1) hr.2.1

theorem foxCalculusReduction_of_sublattice_atEveryPrime (p : ℕ) [Fact p.Prime] : FoxBasisSublatticeOfInputsAtEveryPrime p → FoxSplittingSublatticeOfInputsAtEveryPrime p → FoxCalculusReductionAtEveryPrime p := by
  intro hTh hSp hEx hFun hOnS hCL1 hEqv X M M' z k π hV hπ β0 hβ0
  subst hβ0
  have hp : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : 2 ≤ p := X.hyp.1.1
    omega
  have hle : M'.V ≤ M.V := fun v hv => ((hV v).1 hv).1
  have hlin := (hCL1 X M z).2.2.1
  have hth : ∀ a, onZ z.G.io z.β (th p a) = es (z.β a) :=
    (hFun z.G.CC z.G.io M.h z.β z.G.io_norm hlin).2.2.2.2.2.2.2.2.1
  obtain ⟨-, act, c, up, U, hP, hFx, hB, hc, -⟩ := (hEx.2.2.2 X).2.2 M |>.2.2.2.2 z
  obtain ⟨-, -, act', c', up', U', hP', hFx', hB'⟩ := M'.ex
  have hpsi := foxColumns_intertwine_senOperator_atEveryPrime hp hEqv hOnS M M' z π hle hπ hth hP hFx hB hc hP' hFx' hB'
  refine ⟨lin_comp_linearMap_eq_sum z.G.io hlin π, fun i j => ?_, fun y => range_comp_iff_exists_cong_atEveryPrime M M' k π hV hπ z.β y,
    hSp hEx hFun hOnS hCL1 hEqv X M M' z k π hV hπ, ?_⟩
  · obtain ⟨_, _, _, _, _, _, hSen'⟩ := hB'
    exact fun r hr => hSen'.2.2.1 r hr i j
  obtain ⟨m, n, q, ξ, Ψ2, Θ, Θ', hq1, hq2, hξ1, hξ2, hΨ2, hΘ, hΨΘ, hΘΘ, hdd⟩ :=
    hTh hEx hFun hCL1 X M M' z k π hV hπ
  refine ⟨m, n, q, ξ, foxColumnMatrix₂AtEveryPrime p M M' z Ψ2, Θ, Θ', hq1, hq2, hξ1, hξ2, fun r t => ?_, hΘ, hΨΘ, hΘΘ,
    fun l => ?_, hdd, fun w => theta_intertwining_of_matrix _ _ _ hpsi w⟩
  · rcases t with l | j
    · exact hol_restriction_integral_series_atEveryPrime p hFun z hlin _
    · exact hΨ2 r j
  · have e := (hCL1 X M z).2.2.2.2.2.1 _ (hle (M'.b l).2)
    rw [hπ _ (M'.b l).2] at e
    exact e

end

end AbsoluteGrothendieck.W72.Fox
