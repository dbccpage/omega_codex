import Gln.AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.FixedClasses
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.GroupCondition
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.Unipotence

namespace PadicSections
namespace G
namespace FrobeniusMatchingMonomialMatrix
open B HR LabelledCurveModuli FixedPointSeriesCongruence
noncomputable section
def Up {k k' : Type} [Field k] [Field k'] {n : ℕ} (X : Cu k n) (X' : Cu k' n) (θ : X.L →+* X'.L)
    (up : HPlace k X.L → HPlace k' X'.L) : Prop := ∀ V V', up V = V' ↔ ∀ f, f ∈ V.1 ↔ θ f ∈ V'.1
def B1d : Prop := H2 fun _ _ _ _ k k' _ _ X X' _ _ _ _ => ∀ (s : k →+* k') (θ : X.L →+* X'.L), IsLabelledHomOver X X' s θ →
  IntermediateField.adjoin k' (Set.range θ) = ⊤ → ∃ up, Up X X' θ up ∧ (∀ V f, valAt (up V) (θ f) = s (valAt V f)) ∧
    (∀ V t, IsUnif V t → IsUnif (up V) (θ t)) ∧
    ∀ V' f a, f ∉ Set.range (algebraMap k X.L) → valAt V' (θ f) = s a → V' ∈ Set.range up
def B1b : Prop := H2 fun _ l _ n k k' _ _ X X' _ _ φ φ' => ∀ (s : k →+* k') (θ : X.L →+* X'.L), IsLabelledHomOver X X' s θ →
  IntermediateField.adjoin k' (Set.range θ) = ⊤ → (∀ x y : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y →
    φ' (algebraMap _ _ (θ x)) = algebraMap _ _ (θ y)) → ∀ up, Up X X' θ up → ∀ (τ : TestDatum l n) ζ, IsPrimitiveRoot ζ (l ^ τ.b) →
  ∀ 𝒜 e, cw X τ ζ φ 𝒜 e = cw X' τ (s ζ) φ' ((up ∘ ·) '' 𝒜) e
def B1l : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (k : Type) [Field k] [CharP k p], PadicSections.V.IsAlgebraicOverFiniteField k →
  ∀ (τ : TestDatum l (n + 1)) (X : ℕ → Cu k (n + 1)) (φ : ∀ i, (X i).A ≃+* (X i).A) (d : ℕ → ℕ) (x : ∀ i, ℕ → (X i).L)
    (y : ℕ → CanonicalBasisIndex g n → k) (ζ : ℕ → k), (∀ i, InRigidRange g (X i) ∧ (X i).IsFrobeniusOfExponent₂ (p ^ d i) (φ i) ∧ (X i).IsCanonicalBasis g (x i) (y i) ∧
      IsPrimitiveRoot (ζ i) (l ^ τ.b)) → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
  (∀ᶠ i in (U : Filter ℕ), ζ i ^ p ^ d i = ζ i) → ∀ (ρ : ℕ) (E : Fin ρ → ∀ i, HPlace k (X i).L) (π : Equiv.Perm (Fin ρ)),
  (∀ᶠ i in (U : Filter ℕ), Function.Injective (Sum.elim (X i).S fun a => E a i) ∧ ∀ a, (X i).CarriesPlaceTo₂ (φ i) (E a i) (E (π a) i)) →
  ∃ (Y : Cu (UltralimitFunctionField.UP U fun _ => k) (n + 1)) (xs : ℕ → Y.L) (z : (UltralimitFunctionField.UP U fun _ => k) ≃+* UltralimitFunctionField.UP U fun _ => k) (ψ : Y.A ≃+* Y.A)
    (pl : (∀ i, HPlace k (X i).L) → HPlace (UltralimitFunctionField.UP U fun _ => k) Y.L), InRigidRange g Y ∧ Y.IsCanonicalBasis g xs (fun a => UltralimitFunctionField.mk U fun i => y i a) ∧
    Y.FixesLabelledPlacesOver ψ z ∧ (∀ f : ℕ → k, z (UltralimitFunctionField.mk U f) = UltralimitFunctionField.mk U fun i => f i ^ p ^ d i) ∧ Function.Surjective pl ∧
    (∀ V V', pl V = pl V' ↔ ∀ᶠ i in (U : Filter ℕ), V i = V' i) ∧ (∀ c, pl (fun i => (X i).S c) = Y.S c) ∧
    (∀ V j, valAt (pl V) (xs j) = UltralimitFunctionField.mk U fun i => valAt (V i) (x i j)) ∧ ∀ (𝒜 : Set (Fin τ.r → Fin ρ)) e, ∀ᶠ i in (U : Filter ℕ),
      cw (X i) τ (ζ i) (φ i) (((fun a => E a i) ∘ ·) '' 𝒜) e = cw Y τ (UltralimitFunctionField.mk U ζ) ψ (((fun a => pl (E a)) ∘ ·) '' 𝒜) e
def PlaceAboveImplication : Prop := E0 → GroupConditionFirstClause → B1d → B1b
def PlaceAboveLabelImplication : Prop := E0 → B1a → B1l
def PlaceAboveImplication₂ : Prop := B1d → B1b → B1l → B1

end
end FrobeniusMatchingMonomialMatrix
end G
end PadicSections
