import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Statements.Part01

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Matrix
open scoped Pointwise
def AV (R : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), X.Ω → Set (Qb p) → AbsoluteValue X.Ω ℝ → Set X.Ω → Subgroup X.Au → Prop) : Prop := SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t (B : Set (Qb p)) w (T : Set X.Ω) (N : Subgroup X.Au), B.Finite → LiesOverDiscRim X t w → T.Finite → t ∈ T →
  N ≤ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → (∀ g ∈ X.PointwiseFixingSubgroup T, ∀ s ∈ N, g * s * g⁻¹ ∈ N) → (∀ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), s ∉ N → ∃ U : Subgroup X.Au, N ≤ U ∧ s ∉ U ∧ (∃ F : Set X.Ω, F.Finite ∧ X.PointwiseFixingSubgroup (F ∪ X.ConstantField₃) ≤ U) ∧ ∃ e, ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), g ^ p ^ e ∈ U) →
  (∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ N) → R p X t B w T N
def SplitTowerUnramifiedAtRimVariant : Prop := AV fun p _ X t B w T N => ∀ M : Subgroup X.Au, M ⊓ X.PointwiseFixingSubgroup X.ConstantField₃ = N → (∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup T, s • V = V → (∀ c : Qb p, ‖c‖ ≤ 1 → ‖X.res s c - c‖ < 1) → s ∈ M) → AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ⊆ N
def DD : Prop := AV fun p _ X t B w T N => AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ⊆ N → ∀ D s W (L : IntermediateField (Qb p) X.Ω), CurveTowers.F.IsSmoothWithCoordinate w D (IntermediateField.adjoin (Qb p) T) s → CurveTowers.T.L.IsDiscParameter₂ w D (IntermediateField.adjoin (Qb p) T) W s →
  (∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → V ∈ X.PP t Bᶜ) → (∀ a, a ∈ L ↔ ∀ g ∈ N, g a = a) → ∃ W', CurveTowers.T.L.IsDiscParameter₂ w D L W' s ∧ W.A ≤ W'.A ∧ ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W' V → ∃ U : Set X.Ω, U.Finite ∧ ∀ g ∈ X.PointwiseFixingSubgroup U, g • V = V →
    (∀ c : Qb p, ‖c‖ ≤ 1 → ‖X.res g c - c‖ < 1) → ∃ h ∈ N, h * g ∈ AbsoluteValueInertiaSet X w
def OfV : Prop := D0 → DD → SplitTowerUnramifiedAtRimVariant ∧ U1 ∧ (InertiaActsAlikeAtAllPoints → SplitTowerUnramifiedAtRimVariant → U2)
end ProPGrothendieck.SO.G
