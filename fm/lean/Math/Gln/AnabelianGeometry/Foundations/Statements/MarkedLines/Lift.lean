import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.Subtower
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.Defs
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.AbelianizedLayer
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.FrobeniusAtPointOrCusp
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic

namespace PadicSections
namespace G
namespace Sa

open B HR AffineCurveCorrespondences PuncturedLineSections Classical

noncomputable section

def W0 : Prop := ForallMarkedLine fun p _ K _ _ A L => (∃ H : Subgroup A.X.G, IsOpen (H : Set A.X.G) ∧ (H : Set A.X.G) = L.G) ∧ (∀ g ∈ L.G, ∀ f, A.s g f ∈ L.M ↔ f ∈ L.M) ∧ (∀ v, ∃ P, A.IsPlaceOverConstants₃ P ∧ A.HasValueAtPlace₇ P L.y v) ∧
  (∀ P f, A.IsPlaceOverConstants₃ P → ∃! v, A.HasValueAtPlace₇ P f v) ∧ (∀ P P' v, A.IsPlaceOverConstants₃ P → A.IsPlaceOverConstants₃ P' → A.HasValueAtPlace₇ P L.y v → A.HasValueAtPlace₇ P' L.y v → ∃ σ ∈ L.P, ∀ f : L.M, ((σ f : L.M) : A.T) ∈ P' ↔ (f : A.T) ∈ P) ∧
  (∀ P m, A.IsPlaceOverConstants₃ P → L.HasMarkedOrderAt P m → Nat.card {σ ∈ L.P | ∀ f : L.M, ((σ f : L.M) : A.T) ∈ P ↔ (f : A.T) ∈ P} = m) ∧ ∀ g, ∃ L' : MarkedLine₂ A, L'.B ∧ (L.IsAdmissibleLine p → L'.IsAdmissibleLine p) ∧ (L'.y : A.T) = A.s g L.y ∧
    (∀ f, A.s g f ∈ L'.M ↔ f ∈ L.M) ∧ ∀ P m, L'.HasMarkedOrderAt P m ↔ L.HasMarkedOrderAt (P.comap (A.s g).toRingHom) m
def CenterlessTorsionFixesPlace : Prop := ForallMarkedLine fun p _ K _ _ A L => (∀ θ ∈ L.P, ∀ J : Finset L.M, (∀ σ ∈ L.P, (∀ f ∈ J, σ f = f) → θ * σ = σ * θ) → θ = 1) ∧
  ∀ σ ∈ L.P, σ ≠ 1 → ∀ P P', A.IsPlaceOverConstants₃ P → A.IsPlaceOverConstants₃ P' → (∀ Q ∈ ({P, P'} : Set _), ∀ f : L.M, ((σ f : L.M) : A.T) ∈ Q ↔ (f : A.T) ∈ Q) → ∀ f ∈ L.M, f ∈ P ↔ f ∈ P'
def W1b : Prop := ForallMarkedLine fun p _ K _ _ A L => ∀ i j, i ≠ j → ∃ L' : MarkedLine₂ A, L'.B ∧ L.IsQuadraticStep₂ L' i j ∧ ∀ P m, A.IsPlaceOverConstants₃ P → L.HasMarkedOrderAt P m → L'.HasMarkedOrderAt P (if A.HasValueAtPlace₇ P L.y (L.a i) ∨ A.HasValueAtPlace₇ P L.y (L.a j) then m / 2 else m)
def W1d : Prop := ForallMarkedLine fun p _ K _ _ A L => ∀ L' : MarkedLine₂ A, L'.B → L.Cov L' → (L'.y : A.T) ∈ A.ConstantAdjoinField L.y ∨ ∃ i j, ∃ φ ∈ A.ConstantAdjoinField L'.y, i ≠ j ∧ φ ^ 2 = L.mo i j
def W1a : Prop := ForallMarkedLine fun p _ K _ _ A L => ∀ L' : MarkedLine₂ A, L'.B → L.Cov L' → (IsNonisotrivial p L.a ↔ IsNonisotrivial p L'.a) ∧ (L.IsAdmissibleLine p → L'.IsAdmissibleLine p ∧ L.Sub L' ∧ L'.Sub L)
def W1c : Prop := ForallMarkedLine fun p _ K _ _ A L => ∀ (n : ℕ) (e : Fin n → Fin L.n) (o : Fin n → ℕ), Function.Injective e → (∀ r, 2 ≤ o r ∧ o r ∣ L.o (e r)) → (2 : ℚ) < ∑ r, (1 - 1 / (o r : ℚ)) →
  ∃ (a : _) (M : _) (y : _) (j : _), (⟨n, a, o, M, y, j⟩ : MarkedLine₂ A).B ∧ M ≤ L.M ∧ A.ConstantAdjoinField y = A.ConstantAdjoinField L.y ∧ (∀ r P, A.IsPlaceOverConstants₃ P → (A.HasValueAtPlace₇ P y (a r) ↔ A.HasValueAtPlace₇ P L.y (L.a (e r)))) ∧
    (L.IsAdmissibleLine p → (⟨n, a, o, M, y, j⟩ : MarkedLine₂ A).IsAdmissibleLine p ∧ L.Sub ⟨n, a, o, M, y, j⟩)
def W2 : Prop := ForallMarkedLine fun p _ K _ _ A L => ∀ (i i' : Fin L.n) (la γ δ : HE.Cl K) (m : ℕ), 3 ≤ i.1 → 3 ≤ i'.1 → i ≠ i' → L.a i = some la → L.a i' = some γ → δ ^ 2 = γ * (γ - 1) * (γ - la) → 2 ≤ m → m ∣ L.o i' →
  ∃ r ∈ L.M, ∃ M ≤ L.M, r ^ 2 = L.y * (L.y - 1) * (L.y - A.c la) ∧ ∀ (k : ℕ) (ξ Γ : Pt (A.c la)), 1 ≤ k → HasAffineCoordinates ξ L.y r → HasAffineCoordinates Γ (A.c γ) (A.c δ) → (∃ η, 2 ^ k • η = ξ - Γ) ∧
    ∀ η, 2 ^ k • η = ξ - Γ → ∃ L' : MarkedLine₂ A, L'.B ∧ L'.M = M ∧ L.IsFoldAtLevel L' la γ δ r m k η ∧ (L.IsAdmissibleLine p → L'.IsAdmissibleLine p ∧ L.Sub L')
def W3 : Prop := ForallMarkedLine fun p _ K _ _ A L => ∀ (i : Fin L.n) (la : HE.Cl K), 3 ≤ i.1 → L.a i = some la → ∃ L₁ L' : MarkedLine₂ A, L₁.B ∧ L'.B ∧ (∃ s t, L.IsQuadraticStep₂ L₁ s t) ∧ (∃ s t, L₁.IsQuadraticStep₂ L' s t) ∧ (L.y : A.T) = LattesDoublingMap (A.c la) L'.y ∧ la ∈ FiniteMarkedPoints L'.a
def TypeGOnTower : Prop := ForallMarkedLine fun p _ K _ _ A L => ∀ S : Set (MarkedLine₂ A), S.Nonempty → (∀ L' ∈ S, L'.B ∧ L.Cov L' ∧ ∀ i j, i ≠ j → ∃ L₂ ∈ S, ∃ (L₁ : MarkedLine₂ A) (s t : _), L₁.B ∧ L'.Cov L₁ ∧ L₁.IsQuadraticStep₂ L₂ s t ∧ L'.n < L₂.n ∧
  ∃ φ ∈ A.ConstantAdjoinField L₂.y, φ ^ 2 = L'.mo i j) → ∀ σ ∈ L.P, (∀ L' ∈ S, ∀ f : L.M, (f : A.T) = L'.y → σ f = f) → σ = 1
def MarkedLinePlaceLift : Prop := ForallMarkedLine fun p _ K _ _ A L => L.IsAdmissibleLine p → ∀ g x, (A.nz g).valuation (L.y - A.c x) < 1 → ∃ P, L.IsReductionPlaceForElement g P ∧ A.HasValueAtPlace₇ P L.y (some x) ∧ ∀ P', L.IsReductionPlaceForElement g P' → A.HasValueAtPlace₇ P' L.y (some x) → ∀ f ∈ L.M, f ∈ P' ↔ f ∈ P
def MarkedLineOfGoodPlace : Prop := HSa fun p _ K _ _ n a o L A _ _ _ _ t s c => ∀ m, HasGoodPlaceWithFixedPoint p a s c (algebraMap L _ t) m → ∃ (X : Cv K) (Z : MarkedLine₂ (⟨_, c, X, s.comp X.G.subtype, m⟩ : AmbientTower₂ K)),
  (⟨_, c, X, s.comp X.G.subtype, m⟩ : AmbientTower₂ K).IsAdmissibleAmbient ∧ Z.IsAdmissibleLine p ∧ Z.M = ⊤ ∧ IsNonisotrivial p Z.a
def FixedPlaceTheoremOrderTwo : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => l = 2 → 512 ∣ p - 1 → ∀ A : AmbientTower₂ K, A.IsAdmissibleAmbient → A.FixedPlaceTheorem₂ p 2
def MarkedLineBasicsReduction : Prop := TowerGroupProperties → TowerIndicesAndGalois → UniqueSubtowerOfMap → W0
def MarkedLineLiftSecondReduction : Prop := TowerIndicesAndGalois → UniqueSubtowerOfMap → UnramifiedSubtowerCriterion → W1b
def MarkedLineLiftFourthReduction : Prop := TowerIndicesAndGalois → W0 → W1d
def MarkedLineLiftFirstReduction : Prop := W0 → CenterlessTorsionFixesPlace → SubtowerTransferProperty → W1b → W1c → W1d → W1a
def MarkedLineLiftThirdReduction : Prop := TowerIndicesAndGalois → UniqueSubtowerOfMap → W0 → SubtowerTransferProperty → W1c
def LegendreCurveFoldReduction : Prop := TowerIndicesAndGalois → UniqueSubtowerOfMap → UnramifiedSubtowerCriterion → W0 → CenterlessTorsionFixesPlace → SubtowerTransferProperty → W3 → W2
def LattesDoublingReduction : Prop := TowerIndicesAndGalois → UniqueSubtowerOfMap → UnramifiedSubtowerCriterion → W1b → W3
def MarkedLineCentralizerReduction : Prop := TowerIndicesAndGalois → W0 → CenterlessTorsionFixesPlace → SubtowerTransferProperty
def PlaceLiftReduction : Prop := TowerGroupProperties → AuxiliaryStatementNine → TowerIndicesAndGalois → W0 → MarkedLinePlaceLift
def MarkedLineLiftOfTowerGoodReduction : Prop := TowerGroupProperties → OTw → AuxiliaryStatementNine → AuxiliaryStatementTwentyEight → AbelianisedLayerKummer.LayerHomFreeOfRankTwoGenus → TripodCharacterSums.FrobeniusInertiaRelation → PlacesBasicProperties → W0 → CenterlessTorsionFixesPlace → W1a → W1b → MarkedLineOfGoodPlace
def MarkedLineMainReduction : Prop := W0 → MarkedLineOfGoodPlace → FixedPlaceTheoremOrderTwo → UniqueTowerPlaceOfGoodPlace

end

end Sa
end G
end PadicSections
