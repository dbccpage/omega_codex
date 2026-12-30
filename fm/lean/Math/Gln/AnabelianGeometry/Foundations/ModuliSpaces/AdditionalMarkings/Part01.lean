import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.Statements
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.PlaceAbove

namespace PadicSections
namespace G
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section
section
variable {k k' : Type} [Field k] [Field k'] {n : ℕ} (l : ℕ) (X : Cu k n) (X' : Cu k' n)
def Fo (φ : X.A ≃+* X.A) : Prop := ∀ x : X.L, {y | ∃ m : ℕ, (⇑φ)^[m] (algebraMap X.L X.A x) = y}.Finite
def Dt (g c Q : ℕ) (φ : X.A ≃+* X.A) : Prop := ∃ (ψ : X.T l ≃+* X.T l) (lam : X.TowerGroup₂ l →* Multiplicative (Fin (2 * g) → ZMod (l ^ c)))
    (M : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod (l ^ c))), IsTowerLift₂ l X φ ψ ∧ Function.Surjective lam ∧
    (∀ σ, lam σ = 1 ↔ ∀ χ : X.TowerGroup₂ l →* Multiplicative (ZMod (l ^ c)), IsOpen (χ.ker : Set (X.TowerGroup₂ l)) →
      (∀ W : towerPlace k X.L X.A l (Set.range X.S), twOverSet k X.L (Set.range X.S) _ W.1 → twStab W ≤ χ.ker) → χ σ = 1) ∧
    (∀ σ σ', twIsConj ψ σ σ' → (lam σ').toAdd = M.mulVec (lam σ).toAdd) ∧ M.det ^ 2 = (Q : ZMod (l ^ c)) ^ (2 * g)
def DtF : Prop := ForAllCurvePairs fun p l g _ k _ _ _ X _ _ _ φ _ => PadicSections.V.IsAlgebraicOverFiniteField k → ∀ d, 1 ≤ d → X.IsFrobeniusOfExponent₂ (p ^ d) φ → ∀ c, Dt l X g c (p ^ d) φ
def DtJ : Prop := ForAllCurvePairs fun _ l g _ _ _ _ _ X X' _ _ φ φ' => ∀ c Q, MtJ l X X' c φ φ' → Dt l X' g c Q φ' → Dt l X g c Q φ
def E2d : Prop := ForAllCurvePairs fun _ l g _ _ _ _ _ X X' _ _ φ φ' => 1 ≤ g → ∀ Q, 2 ≤ Q → Nat.Coprime Q l → (∀ c, Dt l X g c Q φ) →
  (∀ c, Dt l X' g c Q φ') → Eqv l X X' φ φ' → ∃ M, 1 ≤ M ∧ OuterActionsMatch l X X' (φ ^ M) (φ' ^ M)
def E2u : Prop := ForAllCurvePairs fun p l g _ k k' _ _ X X' z _ φ φ' => PadicSections.V.IsAlgebraicOverFiniteField k' → ∀ d, 1 ≤ d → (∀ a (c : k), c ^ l ^ a = 1 → z c = c ^ p ^ d) →
  X'.IsFrobeniusOfExponent₂ (p ^ d) φ' → (∀ c, Dt l X g c (p ^ d) φ) → Eqv l X X' φ φ' → ∃ M, 1 ≤ M ∧ OuterActionsMatch l X X' (φ ^ M) (φ' ^ M)
def MtA : Prop := ForAllCurvePairs fun p l g n _ _ _ _ X X' _ _ φ φ' => OuterActionsMatch l X X' φ φ' → OuterActionsMatch l X' X φ' φ ∧ (∀ M : ℕ, OuterActionsMatch l X X' (φ ^ M) (φ' ^ M)) ∧
  ∀ (k₂ : Type) [Field k₂] [IsAlgClosed k₂] [CharP k₂ p] (X₂ : Cu k₂ n) φ₂, IsHyperbolicCurveData k₂ X₂.L X₂.A g X₂.S →
    (OuterActionsMatch l X' X₂ φ' φ₂ → OuterActionsMatch l X X₂ φ φ₂) ∧ ∀ j, MtJ l X' X₂ j φ' φ₂ → MtJ l X X₂ j φ φ₂
def FgJ : Prop := ForAllCurvePairs fun _ l _ _ k k' _ _ X X' _ _ φ φ' => ∀ s (P : Fin (s + 1) → HPlace k X.L) (P' : Fin (s + 1) → HPlace k' X'.L),
  Function.Injective (X.ad P).S → Function.Injective (X'.ad P').S → ∀ j, MtJ l (X.ad P) (X'.ad P') j φ φ' → MtJ l X X' j φ φ'
def E4m : Prop := ForAllCurvePairs fun p l _ _ k k' _ _ X X' _ _ φ φ' => PadicSections.V.IsAlgebraicOverFiniteField k → PadicSections.V.IsAlgebraicOverFiniteField k' → ∀ d, 1 ≤ d → X.IsFrobeniusOfExponent₂ (p ^ d) φ →
  X'.IsFrobeniusOfExponent₂ (p ^ d) φ' → OuterActionsMatch l X X' φ φ' → ∃ (s : k ≃+* k') (θ : X.L ≃+* X'.L), IsLabelledHomOver X X' s θ
def Pw : Prop := ForAllCurvePairs fun _ _ _ _ _ _ _ _ X _ z _ φ _ => ∀ φ₂, X.FixesLabelledPlacesOver φ₂ z → Fo X φ → Fo X φ₂ →
  ∃ M, 1 ≤ M ∧ ∀ x : X.L, (φ ^ M) (algebraMap _ _ x) = (φ₂ ^ M) (algebraMap _ _ x)
def BC : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (k k' : Type) [Field k] [Field k'] [IsAlgClosed k] [IsAlgClosed k'] [CharP k p]
  (X : Cu k n), IsHyperbolicCurveData k X.L X.A g X.S → HasCurveCyclicQuotientCounts k X.L X.A l g X.S → ∀ s : k →+* k', ∃ (Y : Cu k' n) (θ : X.L →+* Y.L), IsHyperbolicCurveData k' Y.L Y.A g Y.S ∧
  IsLabelledHomOver X Y s θ ∧ IntermediateField.adjoin k' (Set.range θ) = ⊤ ∧ ∀ (z : k ≃+* k) (z' : k' ≃+* k') φ, (∀ c, z' (s c) = s (z c)) →
    X.FixesLabelledPlacesOver φ z → ∃ φ', Y.FixesLabelledPlacesOver φ' z' ∧ OuterActionsMatch l X Y φ φ' ∧ ∀ x y : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y → φ' (algebraMap _ _ (θ x)) = algebraMap _ _ (θ y)
def Tb : Prop := ∀ (F E : Type) [Field F] [Field E] [IsAlgClosed F] [IsAlgClosed E] (J : F →+* E) (a : E),
  {b | ∃ σ : E ≃+* E, (∀ c, σ (J c) = J c) ∧ σ a = b}.Finite → a ∈ Set.range J
end
end
end AdditionalMarkingTuples
end G
end PadicSections
