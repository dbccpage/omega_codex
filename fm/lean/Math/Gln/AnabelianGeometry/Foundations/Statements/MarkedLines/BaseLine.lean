import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.FiveMarkedPoints
import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.PlaceReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.TowersAgree

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

def U0 : Prop := HSa fun p _ K _ _ n a o L A _ _ _ _ t s c => ∀ m, ∃ (y : _) (j : _), (⟨_, c, ⟨⊥, ∅⟩, s.comp (Subgroup.subtype _), m⟩ : AmbientTower₂ K).IsAdmissibleWithoutPlace ∧
  (⟨n, a, o, ⊤, y, j⟩ : MarkedLine₂ (⟨_, c, ⟨⊥, ∅⟩, s.comp (Subgroup.subtype _), m⟩ : AmbientTower₂ K)).B ∧ y.1 = algebraMap L _ t
def FiniteInvariantSetTorsion : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => (∃ J : Finset L.M, ∀ σ ∈ L.P, (∀ g ∈ J, σ g ∈ J) ∧ (IsOfFinOrder σ → (∀ τ ∈ L.P, ∀ g ∈ J, σ (τ g) = τ (σ g)) → σ = 1)) ∧
  ∀ i ∈ L.G, (∀ x, ∃ e : ℕ, (i.1 ^ p ^ e) x = x) → L.CommutesWithTowerGroup (A.s i)
def BaseLineWeights : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ (z : ValuationSubring (HE.Cl K)) (F : A.X.G) (d : ℕ), PointsDistinctAtPlace L.a z → F ∈ L.G → HE.Fr p F.1 z d → ∀ σ ∈ L.P,
  (∀ f f' : L.M, (f' : A.T) = A.s F f → A.s F (σ f : L.M) = ((σ ^ p ^ d) f' : L.M)) → IsOfFinOrder σ
def ExistsOpenSubgroupInLineGroup : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∃ H : Subgroup A.X.G, IsOpen (H : Set A.X.G) ∧ ∀ i ∈ H, i ∈ L.G ∧ ∀ w : ValuationSubring A.T, PointsDistinctAtPlace L.a (w.comap A.c) → (∀ x, A.c x ∈ w → w.valuation (L.y - A.c x) = 1) →
  HE.InertAt i.1 (w.comap A.c) → L.CommutesWithTowerGroup (A.s i) ∧ ∀ f ∈ L.M, f ∈ w → w.valuation (A.s i f - f) < 1
def IsTowerOverLargerField (p : ℕ) {K : Type} [Field K] {A : AmbientTower₂ K} (L : MarkedLine₂ A) (A' : AmbientTower₂ K) (e : A'.T →+* A.T) (Z : MarkedLine₂ A') : Prop := A'.IsAdmissibleWithoutPlace ∧ A'.X.S.Finite ∧ A.X.F ≤ A'.X.F ∧ e.fieldRange = L.M ∧ e.comp A'.c = A.c ∧
  (∀ (g : A.X.G) (g' : A'.X.G) f, g.1 = g'.1 → e (A'.s g' f) = A.s g (e f)) ∧ Z.B ∧ Z.M = ⊤ ∧ (L.y : A.T) ∈ A.ConstantAdjoinField (e Z.y) ∧ Z.G = Set.univ ∧ (∀ x ∈ FiniteMarkedPoints Z.a, x ∈ A'.X.F) ∧ (IsNonisotrivial p L.a → IsNonisotrivial p Z.a) ∧
  (∀ w, Gd A'.X.F A'.X.S w ↔ PointsDistinctAtPlace Z.a w) ∧ ∀ w (i : A'.X.G), w ≠ ⊤ → HE.InertAt i.1 w → (Gd A'.X.F A'.X.S w ∨ ∀ x, ∃ k : ℕ, (i.1 ^ p ^ k) x = x) → Z.CommutesWithTowerGroup (A'.s i)
def ExistsTowerOverLargerField : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ (H : Subgroup A.X.G) (m : ValuationSubring A.T), IsOpen (H : Set A.X.G) → ∃ A' e Z, IsTowerOverLargerField p L A' e Z ∧ e Z.y = L.y ∧ A'.nn = m.comap e ∧ ∀ g : A.X.G, g.1 ∈ A'.X.G → g ∈ H
def SpecialPointFrobeniusStatement : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ (m : ValuationSubring A.T) v (F : A.X.G) (d : ℕ), PointsDistinctAtPlace L.a (m.comap A.c) → L.IsSpecialTowerPlaceOver m v → L.MarkedPointsReduceToTwoPowerDegree p m v → F ∈ L.G → HE.Fr p F.1 (m.comap A.c) d → (∀ f ∈ L.M, A.s F f ∈ m ↔ f ∈ m) →
  ∃ A' e Z, IsTowerOverLargerField p L A' e Z ∧ A'.nn = m.comap e ∧ A'.IsAdmissibleAmbient ∧ Z.IsAdmissibleLine p
def BaseLineOrbifoldTowerReduction : Prop := OTw → U0
def FiniteInvariantSetTorsionReduction : Prop := PlacesBasicProperties → LiftsNoTwoTorsionUniformiserRoots → TowerIndicesAndGaloisNoPlace → W0 → CenterlessTorsionFixesPlaceNoPlace → MarkedLineCompactGroupExists → SpecialTowerOfProperCurve → FiniteInvariantSetTorsion
def BaseLineOfCoordinateFunctions : Prop := AuxiliaryStatementTwentyEight → AbelianisedLayerKummer.LayerHomFreeOfRankTwoGenus → TowerIndicesAndGaloisNoPlace → SpecialTowerOfProperCurve → BaseLineWeights
def BaseLineFirstReduction : Prop := PlacesBasicProperties → TripodCharacterSums.FrobeniusInertiaRelation → TowerIndicesAndGaloisNoPlace → W0 → SpecialTowerOfProperCurve → FiniteInvariantSetTorsion → BaseLineWeights → ExistsOpenSubgroupInLineGroup
def BaseLineSecondReduction : Prop := CoversAndCorrespondences → W0 → FiniteInvariantSetTorsion → ExistsOpenSubgroupInLineGroup → ExistsTowerOverLargerField
def BaseLineThirdReduction : Prop := PlacesBasicProperties → W0 → W1a → W1b → StabilizerNontrivialIffMarked → SpecializationUpCovers → ExistsOpenSubgroupInLineGroup → ExistsTowerOverLargerField → SpecialPointFrobeniusStatement
def BaseLineFinalReduction : Prop := W0 → U0 → SpecialPointFrobeniusStatement → FixedPlaceTheoremOrderTwo → UniqueTowerPlaceOfGoodPlace

end

end MarkedLineValuations
end G
end PadicSections
