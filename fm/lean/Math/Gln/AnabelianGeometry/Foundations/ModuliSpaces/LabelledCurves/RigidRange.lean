import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.CanonicalBasis
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
def InRigidRange {k : Type} [Field k] {n : ℕ} (g : ℕ) (X : Cu k (n + 1)) : Prop := IsAlgClosed k ∧ 2 * g + 2 ≤ n ∧ IsHyperbolicCurveData k X.L X.A g X.S
def IsLabelledHomOver {k k' : Type} [Field k] [Field k'] {n : ℕ} (X : Cu k n) (X' : Cu k' n) (s : k →+* k') (θ : X.L →+* X'.L) : Prop :=
  (∀ c, θ (algebraMap _ _ c) = algebraMap _ _ (s c)) ∧ ∀ i f, f ∈ (X.S i).1 ↔ θ f ∈ (X'.S i).1
variable (k k' : Type) [Field k] [Field k'] (g n : ℕ) (X : Cu k (n + 1)) (X' : Cu k' (n + 1))
def C1 : Prop := InRigidRange g X → ∃ x y, X.IsCanonicalBasis g x y
def C2 : Prop := InRigidRange g X → ∀ x y x' y', X.IsCanonicalBasis g x y → X.IsCanonicalBasis g x' y' → x = x' ∧ y = y'
def C4 : Prop := InRigidRange g X → ∀ x y, X.IsCanonicalBasis g x y → x 0 = 1 ∧
  (∀ f, (∀ V : HPlace k X.L, V ≠ X.S 0 → f ∈ V.1) ↔ f ∈ Submodule.span k (Set.range x)) ∧
  IntermediateField.adjoin k (x '' Set.Iic (2 * g + 1)) = ⊤ ∧
  (∀ V V' : HPlace k X.L, V ≠ X.S 0 → V' ≠ X.S 0 → (∀ j ≤ 2 * g + 1, ∃ a, ValAt V (x j) a ∧ ValAt V' (x j) a) → V = V') ∧
  ∀ i j, ∃ c : ℕ →₀ k, (∀ a, c a ∈ Subring.closure (Set.range y)) ∧ x i * x j = c.sum fun a t => t • x a
def C5 : Prop := InRigidRange g X → InRigidRange g X' → ∀ (s : k →+* k') (θ : X.L →+* X'.L), IsLabelledHomOver X X' s θ →
  IntermediateField.adjoin k' (Set.range θ) = ⊤ → ∀ x y, X.IsCanonicalBasis g x y → X'.IsCanonicalBasis g (θ ∘ x) (s ∘ y)
def C3 : Prop := InRigidRange g X → InRigidRange g X' → ∀ (s : k →+* k') x y x', X.IsCanonicalBasis g x y → X'.IsCanonicalBasis g x' (s ∘ y) →
  ∃ θ : X.L →+* X'.L, IsLabelledHomOver X X' s θ ∧ θ ∘ x = x' ∧ (Function.Surjective s → Function.Surjective θ)
def C6 : Prop := ∀ p : ℕ, p.Prime → CharP k p → IsAlgClosed k → InRigidRange g X' → ∀ (s : k →+* k') (y : CanonicalBasisIndex g n → k) x',
  X'.IsCanonicalBasis g x' (s ∘ y) → ∃ (X : Cu k (n + 1)) (x : _), InRigidRange g X ∧ X.IsCanonicalBasis g x y
def C7 : Prop := ∀ F : FrattiniFrame.Fam, GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (n : ℕ) (h : F.n = n + 1), 2 * F.g + 2 ≤ n →
  ∀ (U : Ultrafilter ℕ) (ix : ℕ → F.I) (D : FamilyLimitIsomorphism.GeneralUltralimitData F U ix) (x : ∀ i, ℕ → F.L (ix i)) (y : ℕ → CanonicalBasisIndex F.g n → F.k),
  (U : Filter ℕ) ≤ Filter.cofinite →
  (∀ i, (⟨F.L (ix i), F.A (ix i), F.S (ix i) ∘ Fin.cast h.symm⟩ : Cu F.k (n + 1)).IsCanonicalBasis F.g (x i) (y i)) →
  let Xs : Cu (UltralimitFunctionField.UP U (FamilyLimitIsomorphism.kS F)) (n + 1) := ⟨D.Sf, D.As, fun c => D.pl (FamilyLimitIsomorphism.GeneralLabelSequence F ix (Fin.cast h.symm c))⟩
  InRigidRange F.g Xs ∧ ∃ xs : ℕ → D.Sf, (∀ j, D.iota (xs j) = UltralimitFunctionField.mk U fun i => x i j) ∧ Xs.IsCanonicalBasis F.g xs fun a => UltralimitFunctionField.mk U fun i => y i a
def C9 : Prop := InRigidRange g X → ∀ x y, X.IsCanonicalBasis g x y → ∀ z : k ≃+* k, ((∀ a, z (y a) = y a) → ∃ φ, X.FixesLabelledPlacesOver φ z) ∧
  ∀ φ, X.FixesLabelledPlacesOver φ z → (∀ a, z (y a) = y a) ∧ ∀ j, φ (algebraMap _ _ (x j)) = algebraMap _ _ (x j)

end
end LabelledCurveModuli
end G
end PadicSections
