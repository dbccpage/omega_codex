import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements

namespace AbsoluteGrothendieck.W72
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Fox_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ β0 : M'.B → z.G.CC, β0 = (fun a => z.β (π a)) →
    Lin z.G.io β0 ∧ (∀ i j, Tate (M'.T i j)) ∧ (∀ y, (∃ a', y = β0 a') ↔ ∃ a, Cong k a 0 ∧ y = z.β a) ∧
    (∃ x w i0, Split p β0 (M'.T.map (onS z.G.io β0)) x w ∧ x i0 = 0 ∧
      dd β0 (fun r => M'.ab (M'.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd β0 (fun r => M'.ab (M'.b r)) (w i) = 0) ∧
    IsSublatticeBasisIso k z.β z.T (fun r => M.ab (M.b r)) β0 (M'.T.map (onS z.G.io β0)) fun r => M'.ab (M'.b r)

def Eta_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M), ∃ c C : ℝ, 0 < c ∧
    ∀ (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z') (μ : ℝ), 0 < μ → (∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) →
    ∀ x' κ, z'.Cl x' → z.Cl κ → ‖x' - s.φ κ‖ ≤ μ →
      (∀ i j, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta κ i j)‖ ≤ c * μ) ∧
      (∀ i l, l ∉ Set.range s.ι → ‖s.πC (fun i' => z'.eta x' i' l) i‖ ≤ c * μ) ∧ ∀ i' l, ‖z'.eta x' i' l‖ ≤ C

def FoxCalculusReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPointAtEveryPrime p → SenCommutesTwistedEquivariantMapAtEveryPrime p → Fox_Cut_atEveryPrime p

def EtaBoundReductionAtEveryPrime : Prop := EtaExistsUnique p → EtaEmbeddingNaturality p → EtaBoundByIndex p → ClassesOfPointAtEveryPrime p → Eta_Cut_atEveryPrime p

def BUAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → EmbeddingStatement p → RestrictionToSigmaRingHom p → SplittingProperty p → FreeModuleSplittingOnSigmaAtEveryPrime p → SplittingOnTorsionTranslatesAtEveryPrime p → BaseChangeStatement p →
  FunAuxiliaryStatement p → Cmp_Cut p → Tau_Cut p → ClassesEqOnTorsionTranslatesAtEveryPrime p

def NearPointStepReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → FunAuxiliaryStatement p → SplittingProperty p → BaseChangeStatement p → ClassesOfPointAtEveryPrime p → Cmp_Cut p → Iso_Cut p →
  Fox_Cut_atEveryPrime p → Eta_Cut_atEveryPrime p → StepPropertiesAtEveryPrime p

def U_Top_atEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → EmbeddingStatement p → RestrictionToSigmaRingHom p → SplittingProperty p → FreeModuleSplittingOnSigmaAtEveryPrime p → SplittingOnTorsionTranslatesAtEveryPrime p → BaseChangeStatement p →
  FunAuxiliaryStatement p → IndependenceStatement p → ClassesEqOnTorsionTranslatesAtEveryPrime p

def StepEx_Top_atEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → EmbeddingStatement p → TransportsAndPairsExistAtEveryPrime p → StepsExistAtEveryPrime p

end

end AbsoluteGrothendieck.W72
