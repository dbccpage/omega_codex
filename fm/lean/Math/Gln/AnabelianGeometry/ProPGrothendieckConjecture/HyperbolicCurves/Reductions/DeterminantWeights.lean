import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.TripodInfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
def E2 : Prop := AL' fun p _ X Q _ _ A O _ x => A.IsProPGroupOfCurve₂ → O.Normal → ∀ (O' : Subgroup Q) d (x' : Fin d → Q) e (U : OpenSubgroup (padicAbsGaloisGroup p)) (ρ : U →* Matrix (Fin e) (Fin e) ℤ_[p]), Continuous ρ → O' ≤ O → SubgroupLayerCondition O' → Fr p O' x' → (HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → (∃ σ ∈ ρ.ker, σ.1 = X.res s) → IsTrivialOnHoms p O' κ → ActsByScalars p O' κ) →
  ∀ k [NeZero (p ^ k)] (ζ ξ : CharacterSpace₂ p O), (∀ u ∈ O, ζ.1 u ^ p ^ k = 1 ∧ ξ.1 u ^ p ^ k = 1) → Set.EqOn ζ.1 ξ.1 O' → (∃ u ∈ O', ζ.1 u ≠ 1) →
    (Matrix.of fun i j : (ZMod (p ^ k))ˣ => (Module.finrank ℂ_[p] (A.Fi O x (ζ.1 ^ (i.1 * j.1).val)) : ℚ) - Module.finrank ℂ_[p] (A.Fi O x (ξ.1 ^ (i.1 * j.1).val))).rank ≤ (d + e) ^ 2
def DeterminantWeightStatement : Prop := AC' fun p _ X _ _ _ A => A.IsProPGroupOfCurve₂ → A.CurveMapAuxCondition → (∃ V, A.IsCuspPlace V) → ∀ e (U : OpenSubgroup (padicAbsGaloisGroup p)) (ρ : U →* Matrix (Fin e) (Fin e) ℤ_[p]), Continuous ρ →
  ¬ HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → (∃ σ ∈ ρ.ker, σ.1 = X.res s) → κ ∈ MulAut.conj.range
def DeterminantWeightImplications : Prop := (E2 → DeterminantWeightStatement) ∧ (DeterminantWeightStatement → PadicLieExtensionInfiniteImage)
end ProPGrothendieck.HyperbolicCurves
