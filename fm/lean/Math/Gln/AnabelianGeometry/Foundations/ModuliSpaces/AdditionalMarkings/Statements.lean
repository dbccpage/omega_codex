import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.Defs
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.LevelQuotient

namespace PadicSections
namespace G
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section
def ForAllCurvePairs (P : ∀ (p l g n : ℕ) (k k' : Type) [Field k] [Field k'] (X : Cu k n) (X' : Cu k' n) (_ : k ≃+* k) (_ : k' ≃+* k')
    (_ : X.A ≃+* X.A) (_ : X'.A ≃+* X'.A), Prop) : Prop :=
  ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (k k' : Type) [Field k] [Field k'] [IsAlgClosed k] [IsAlgClosed k']
    [CharP k p] [CharP k' p] (X : Cu k n) (X' : Cu k' n), IsHyperbolicCurveData k X.L X.A g X.S → IsHyperbolicCurveData k' X'.L X'.A g X'.S →
    ∀ (z : k ≃+* k) (z' : k' ≃+* k') φ φ', X.FixesLabelledPlacesOver φ z → X'.FixesLabelledPlacesOver φ' z' → P p l g n k k' X X' z z' φ φ'
def E0z : Prop := ForAllCurvePairs fun _ l _ _ k _ _ _ X _ _ _ φ _ => (∃ ψ : X.T l ≃+* X.T l, ∀ y, ((ψ y : X.T l) : X.A) = φ y) ∧
  (∀ j, IsOpen (FrattiniFrame.frattiniSeries₂ (X.TowerGroup₂ l) l j : Set (X.TowerGroup₂ l))) ∧ (∀ σ : X.TowerGroup₂ l, (∀ j, σ ∈ FrattiniFrame.frattiniSeries₂ (X.TowerGroup₂ l) l j) → σ = 1) ∧
  ∃ rs : X.G →* X.TowerGroup₂ l, Continuous rs ∧ Function.Surjective rs ∧ (∀ σ y, ((rs σ y : X.T l) : X.A) = σ y) ∧
    (∀ V, rs '' X.Can 1 1 V = {σ | ∃ W : towerPlace k X.L X.A l (Set.range X.S), twOverSet k X.L {V} _ W.1 ∧ σ ∈ twStab W}) ∧
    ∀ N : Subgroup X.G, N.Normal → IsOpen (N : Set X.G) → (∃ a, N.index = l ^ a) →
      (rs.ker ≤ N ↔ ∀ V ∉ Set.range X.S, X.Can 1 1 V ⊆ N)
def MarkedQuotientMatching : Prop := ForAllCurvePairs fun _ l _ n _ _ _ _ X X' _ _ φ φ' => ∀ (j : ℕ) (τ : TestDatum l n), τ.b = 0 → τ.r = 0 →
  Nat.card τ.Γ ≤ j → MtJ l X X' j φ φ' → cnt X τ 1 φ = cnt X' τ 1 φ'
def E3z : Prop := ForAllCurvePairs fun p l g _ k k' _ _ X X' z _ φ φ' => PadicSections.V.IsAlgebraicOverFiniteField k' → ∀ d, 1 ≤ d → X'.IsFrobeniusOfExponent₂ (p ^ d) φ' →
  (∀ a (c : k), c ^ l ^ a = 1 → z c = c ^ p ^ d) → (∀ x : X.L, {y | ∃ m : ℕ, (⇑φ)^[m] (algebraMap X.L X.A x) = y}.Finite) →
  OuterActionsMatch l X X' φ φ' → HasCurveCyclicQuotientCounts k X.L X.A l g X.S ∧ ∀ O : ValuationSubring k, (∀ c, z c ∈ O ↔ c ∈ O) → InO k X.L X.A l X.S O
def E5z : Prop := ForAllCurvePairs fun _ l _ n k _ _ _ X _ _ _ _ _ => ∃ τ₁ : TestDatum l n, τ₁.b = 0 ∧ τ₁.r = 0 ∧ ∀ τ : TestDatum l n, τ.b = 0 → τ.r = 0 →
  ∃ a, ∀ (z : k ≃+* k) φ, X.FixesLabelledPlacesOver φ z → cnt X τ₁ 1 φ = cnt X τ₁ 1 1 → cnt X τ 1 (φ ^ l ^ a) = cnt X τ 1 1
def MarkedMatchingOverClosedField : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p],
  (∃ s : Finset k, Algebra.IsAlgebraic (Subfield.closure (s : Set k)) k) → ∀ X : Cu k n, IsHyperbolicCurveData k X.L X.A g X.S →
  HasCurveCyclicQuotientCounts k X.L X.A l g X.S → ∀ O : ValuationSubring k, InO k X.L X.A l X.S O →
  ∃ (Xb : Cu (IsLocalRing.ResidueField O) n) (W : ValuationSubring (twT k X.L X.A l (Set.range X.S)))
    (r : W →+* twT (IsLocalRing.ResidueField O) Xb.L Xb.A l (Set.range Xb.S))
    (be : towerGaloisGroup₂ k X.L X.A l (Set.range X.S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O) Xb.L Xb.A l (Set.range Xb.S)), GoodReductionData (Ab := Xb.A) l n g X.S O W Xb.S r be ∧
    ∀ (z : k ≃+* k) φ, X.FixesLabelledPlacesOver φ z → (∀ c, z c ∈ O ↔ c ∈ O) →
    ∃ (zb : IsLocalRing.ResidueField O ≃+* IsLocalRing.ResidueField O) (φb : _), Xb.FixesLabelledPlacesOver φb zb ∧ OuterActionsMatch l X Xb φ φb ∧
      (∀ c (h : c ∈ O) (h' : z c ∈ O), zb (IsLocalRing.residue O ⟨c, h⟩) = IsLocalRing.residue O ⟨z c, h'⟩) ∧
      ∀ (x x' : X.L) (h : algebraMap X.L _ x ∈ W) (y : Xb.L), φ (algebraMap _ _ x) = algebraMap _ _ x' → r ⟨_, h⟩ = algebraMap _ _ y →
        ∃ (h' : algebraMap X.L _ x' ∈ W) (y' : Xb.L), r ⟨_, h'⟩ = algebraMap _ _ y' ∧ φb (algebraMap _ _ y) = algebraMap _ _ y'
def E6M : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (k k₁ : Type) [Field k] [Field k₁] [CharP k p], PadicSections.V.IsAlgebraicOverFiniteField k →
  ∀ (X : ℕ → Cu k (n + 1)) (φ : ∀ i, (X i).A ≃+* (X i).A) (d : ℕ → ℕ) (x : ∀ i, ℕ → (X i).L) (y : ℕ → CanonicalBasisIndex g n → k), (∀ i, InRigidRange g (X i) ∧ (X i).IsFrobeniusOfExponent₂ (p ^ d i) (φ i) ∧ (X i).IsCanonicalBasis g (x i) (y i)) →
  ∀ (U : Ultrafilter ℕ) (J : k₁ →+* UltralimitFunctionField.UP U fun _ => k) (y₁ : CanonicalBasisIndex g n → k₁), (U : Filter ℕ) ≤ Filter.cofinite → IsAlgClosed k₁ →
    (∀ a, J (y₁ a) = UltralimitFunctionField.mk U fun i => y i a) → (∃ (X₁ : Cu k₁ (n + 1)) (x₁ : _), InRigidRange g X₁ ∧ X₁.IsCanonicalBasis g x₁ y₁) ∧
    ∀ (X₁ : Cu k₁ (n + 1)) x₁, InRigidRange g X₁ → X₁.IsCanonicalBasis g x₁ y₁ → ∀ (z : k₁ ≃+* k₁) ψ, X₁.FixesLabelledPlacesOver ψ z →
      (∀ c (f : ℕ → k), J c = UltralimitFunctionField.mk U f → J (z c) = UltralimitFunctionField.mk U fun i => f i ^ p ^ d i) →
      ∀ j, ∀ᶠ i in (U : Filter ℕ), MtJ l X₁ (X i) j ψ (φ i)
end
end AdditionalMarkingTuples
end G
end PadicSections
