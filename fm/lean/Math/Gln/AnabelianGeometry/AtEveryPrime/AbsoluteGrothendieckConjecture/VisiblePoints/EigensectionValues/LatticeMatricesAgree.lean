import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.LatticeMatricesAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SenOperatorCompatibility
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.PairCompatibility
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements

namespace AbsoluteGrothendieck.W80.Span
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Fox AbsoluteGrothendieck.W72.Th AbsoluteGrothendieck.W80

noncomputable section

theorem lattice_description_matrices_agree_atEveryPrime (p : ℕ) [Fact p.Prime] (hEx : GenusZeroDataExistAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p)
    (hC : ClassesOfPointAtEveryPrime p) : th_Psi_atEveryPrime p := by
  intro X M M' z π hle hπ Ψ hΨ
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨act, c, up, U, hP, hFx, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨-, -, act', c', up', U', hP', hFx', hB'⟩ := M'.ex
  obtain rfl : Ψ = Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r) := Matrix.ext hΨ
  exact foxColumns_intertwine_senOperator_atEveryPrime hp (senCommutesTwistedEquivariantMap_holds_atEveryPrime p) hO M M' z π hle hπ
    (hFun _ z.G.io _ z.β z.G.io_norm (hC X M z).2.2.1).2.2.2.2.2.2.2.2.1 hP hFx hB hc hP' hFx' hB'

theorem same_main_atEveryPrime (p : ℕ) [Fact p.Prime] : CurveUniquenessReductionAtEveryPrime p := by
  intro hEx hFun hO hC X M d e ab D T π z hM hab
  have hΨ := lattice_description_matrices_agree_atEveryPrime p hEx hFun hO hC
  let M0 : ModAtEveryPrime X := ⟨M.V, d, e, M.R, M.b, ab, D, T, hM⟩
  have hT := hΨ X M M0 z π le_rfl hab
    (1 : Matrix (Fin M.R) (Fin M.R) (PowerSeries z.G.CC)) fun r l => by
    obtain ⟨-, -, _, _, _, _, -, hD, -⟩ := M.ex
    have e : M.D (M.b l) = Pi.single l 1 := hD.2.1 l
    show _ = onZ z.G.io z.β (M.D (M.b l) r)
    rw [e, ← th_J_eq, Matrix.one_apply, Pi.single_apply]
    split_ifs
    · exact (map_one _).symm
    · exact (map_zero _).symm
  have e1 : (1 : Matrix (Fin M.R) (Fin M.R) (PowerSeries z.G.CC)).map
      (fun g => PowerSeries.X * PowerSeries.derivative (R := z.G.CC) g) = 0 := Matrix.ext fun i j => by
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [e1, zero_add, Matrix.mul_one, Matrix.one_mul] at hT
  exact hT.symm

end

end AbsoluteGrothendieck.W80.Span
