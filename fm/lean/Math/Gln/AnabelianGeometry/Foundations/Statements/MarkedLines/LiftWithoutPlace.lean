import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.SubtowerWithoutPlace
import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.Lift
import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.Main

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

def W0 : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => (∃ H : Subgroup A.X.G, IsOpen (H : Set A.X.G) ∧ (H : Set A.X.G) = L.G) ∧ (∀ g ∈ L.G, ∀ f, A.s g f ∈ L.M ↔ f ∈ L.M) ∧ (∀ v, ∃ P, A.IsPlaceOverConstants₃ P ∧ A.HasValueAtPlace₇ P L.y v) ∧
  (∀ P f, A.IsPlaceOverConstants₃ P → ∃! v, A.HasValueAtPlace₇ P f v) ∧ (∀ P P' v, A.IsPlaceOverConstants₃ P → A.IsPlaceOverConstants₃ P' → A.HasValueAtPlace₇ P L.y v → A.HasValueAtPlace₇ P' L.y v → ∃ σ ∈ L.P, ∀ f : L.M, ((σ f : L.M) : A.T) ∈ P' ↔ (f : A.T) ∈ P) ∧
  (∀ P m, A.IsPlaceOverConstants₃ P → L.HasMarkedOrderAt P m → Nat.card {σ ∈ L.P | ∀ f : L.M, ((σ f : L.M) : A.T) ∈ P ↔ (f : A.T) ∈ P} = m) ∧ ∀ g, ∃ L' : MarkedLine₂ A, L'.B ∧ (L.IsAdmissibleLine p → L'.IsAdmissibleLine p) ∧ (L'.y : A.T) = A.s g L.y ∧
    (∀ f, A.s g f ∈ L'.M ↔ f ∈ L.M) ∧ ∀ P m, L'.HasMarkedOrderAt P m ↔ L.HasMarkedOrderAt (P.comap (A.s g).toRingHom) m
def CenterlessTorsionFixesPlaceNoPlace : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => (∀ θ ∈ L.P, ∀ J : Finset L.M, (∀ σ ∈ L.P, (∀ f ∈ J, σ f = f) → θ * σ = σ * θ) → θ = 1) ∧
  ∀ σ ∈ L.P, σ ≠ 1 → ∀ P P', A.IsPlaceOverConstants₃ P → A.IsPlaceOverConstants₃ P' → (∀ Q ∈ ({P, P'} : Set _), ∀ f : L.M, ((σ f : L.M) : A.T) ∈ Q ↔ (f : A.T) ∈ Q) → ∀ f ∈ L.M, f ∈ P ↔ f ∈ P'
def W1b : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ i j, i ≠ j → ∃ L' : MarkedLine₂ A, L'.B ∧ L.IsQuadraticStep₂ L' i j ∧ ∀ P m, A.IsPlaceOverConstants₃ P → L.HasMarkedOrderAt P m → L'.HasMarkedOrderAt P (if A.HasValueAtPlace₇ P L.y (L.a i) ∨ A.HasValueAtPlace₇ P L.y (L.a j) then m / 2 else m)
def W1d : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ L' : MarkedLine₂ A, L'.B → L.Cov L' → (L'.y : A.T) ∈ A.ConstantAdjoinField L.y ∨ ∃ i j, ∃ φ ∈ A.ConstantAdjoinField L'.y, i ≠ j ∧ φ ^ 2 = L.mo i j
def W1a : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ L' : MarkedLine₂ A, L'.B → L.Cov L' → (IsNonisotrivial p L.a ↔ IsNonisotrivial p L'.a) ∧ (A.IsAdmissibleAmbient → L.IsAdmissibleLine p → L'.IsAdmissibleLine p ∧ L.Sub L' ∧ L'.Sub L)
def W1c : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ (n : ℕ) (e : Fin n → Fin L.n) (o : Fin n → ℕ), Function.Injective e → (∀ r, 2 ≤ o r ∧ o r ∣ L.o (e r)) → (2 : ℚ) < ∑ r, (1 - 1 / (o r : ℚ)) →
  ∃ (a : _) (M : _) (y : _) (j : _), (⟨n, a, o, M, y, j⟩ : MarkedLine₂ A).B ∧ M ≤ L.M ∧ A.ConstantAdjoinField y = A.ConstantAdjoinField L.y ∧ (∀ r P, A.IsPlaceOverConstants₃ P → (A.HasValueAtPlace₇ P y (a r) ↔ A.HasValueAtPlace₇ P L.y (L.a (e r)))) ∧
    (A.IsAdmissibleAmbient → L.IsAdmissibleLine p → (⟨n, a, o, M, y, j⟩ : MarkedLine₂ A).IsAdmissibleLine p ∧ L.Sub ⟨n, a, o, M, y, j⟩)
def W2 : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ (i i' : Fin L.n) (la γ δ : HE.Cl K) (m : ℕ), 3 ≤ i.1 → 3 ≤ i'.1 → i ≠ i' → L.a i = some la → L.a i' = some γ → δ ^ 2 = γ * (γ - 1) * (γ - la) → 2 ≤ m → m ∣ L.o i' →
  ∃ r ∈ L.M, ∃ M ≤ L.M, r ^ 2 = L.y * (L.y - 1) * (L.y - A.c la) ∧ ∀ (k : ℕ) (ξ Γ : Pt (A.c la)), 1 ≤ k → HasAffineCoordinates ξ L.y r → HasAffineCoordinates Γ (A.c γ) (A.c δ) → (∃ η, 2 ^ k • η = ξ - Γ) ∧
    ∀ η, 2 ^ k • η = ξ - Γ → ∃ L' : MarkedLine₂ A, L'.B ∧ L'.M = M ∧ L.IsFoldAtLevel L' la γ δ r m k η ∧ (A.IsAdmissibleAmbient → L.IsAdmissibleLine p → L'.IsAdmissibleLine p ∧ L.Sub L')
def W3 : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ (i : Fin L.n) (la : HE.Cl K), 3 ≤ i.1 → L.a i = some la → ∃ L₁ L' : MarkedLine₂ A, L₁.B ∧ L'.B ∧ (∃ s t, L.IsQuadraticStep₂ L₁ s t) ∧ (∃ s t, L₁.IsQuadraticStep₂ L' s t) ∧ (L.y : A.T) = LattesDoublingMap (A.c la) L'.y ∧ la ∈ FiniteMarkedPoints L'.a
def TypeGOnTowerNoPlace : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ S : Set (MarkedLine₂ A), S.Nonempty → (∀ L' ∈ S, L'.B ∧ L.Cov L' ∧ ∀ i j, i ≠ j → ∃ L₂ ∈ S, ∃ (L₁ : MarkedLine₂ A) (s t : _), L₁.B ∧ L'.Cov L₁ ∧ L₁.IsQuadraticStep₂ L₂ s t ∧ L'.n < L₂.n ∧
  ∃ φ ∈ A.ConstantAdjoinField L₂.y, φ ^ 2 = L'.mo i j) → ∀ σ ∈ L.P, (∀ L' ∈ S, ∀ f : L.M, (f : A.T) = L'.y → σ f = f) → σ = 1
def MarkedLinePlaceLiftNoPlace : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => A.IsAdmissibleAmbient → L.IsAdmissibleLine p → ∀ g x, (A.nz g).valuation (L.y - A.c x) < 1 → ∃ P, L.IsReductionPlaceForElement g P ∧ A.HasValueAtPlace₇ P L.y (some x) ∧ ∀ P', L.IsReductionPlaceForElement g P' → A.HasValueAtPlace₇ P' L.y (some x) → ∀ f ∈ L.M, f ∈ P' ↔ f ∈ P
def MarkedLineBasicsReduction : Prop := TowerGroupProperties → TowerIndicesAndGaloisNoPlace → UniqueSubtowerOfMapNoPlace → W0
def MarkedLineLiftSecondReduction : Prop := TowerIndicesAndGaloisNoPlace → UniqueSubtowerOfMapNoPlace → UnramifiedSubtowerCriterionNoPlace → W1b
def MarkedLineLiftFourthReduction : Prop := TowerIndicesAndGaloisNoPlace → W0 → W1d
def MarkedLineLiftFirstReduction : Prop := W0 → CenterlessTorsionFixesPlaceNoPlace → SubtowerTransferWithoutPlace → W1b → W1c → W1d → W1a
def MarkedLineLiftThirdReduction : Prop := TowerIndicesAndGaloisNoPlace → UniqueSubtowerOfMapNoPlace → W0 → SubtowerTransferWithoutPlace → W1c
def LegendreCurveFoldReduction : Prop := TowerIndicesAndGaloisNoPlace → UniqueSubtowerOfMapNoPlace → UnramifiedSubtowerCriterionNoPlace → W0 → CenterlessTorsionFixesPlaceNoPlace → SubtowerTransferWithoutPlace → W3 → W2
def LattesDoublingReduction : Prop := TowerIndicesAndGaloisNoPlace → UniqueSubtowerOfMapNoPlace → UnramifiedSubtowerCriterionNoPlace → W1b → W3
def MarkedLineCentralizerReductionNoPlace : Prop := TowerIndicesAndGaloisNoPlace → W0 → CenterlessTorsionFixesPlaceNoPlace → SubtowerTransferWithoutPlace
def PlaceLiftReductionNoPlace : Prop := TowerIndicesAndGaloisNoPlace → W0 → W1a → W1b → TypeGOnTowerNoPlace → MarkedLinePlaceLiftNoPlace
def MarkedLineLiftOfTowerGoodReduction : Prop := TowerGroupProperties → OTw → AuxiliaryStatementNine → AuxiliaryStatementTwentyEight → AbelianisedLayerKummer.LayerHomFreeOfRankTwoGenus → TripodCharacterSums.FrobeniusInertiaRelation → PlacesBasicProperties → W0 → CenterlessTorsionFixesPlaceNoPlace → W1a → W1b → MarkedLineOfGoodPlace
def MarkedLineMainReductionNoPlace : Prop := W0 → MarkedLineOfGoodPlace → FixedPlaceTheoremOrderTwo → UniqueTowerPlaceOfGoodPlace

end

end MarkedLineValuations
end G
end PadicSections
