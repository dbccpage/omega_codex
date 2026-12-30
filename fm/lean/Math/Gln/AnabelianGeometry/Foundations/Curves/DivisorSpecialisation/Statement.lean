import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.LegendreCurvePoints
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
def IsRationalValuationSubring {k K : Type} [Field k] [Field K] [Algebra k K] (V : ValuationSubring K) : Prop :=
  V ≠ ⊤ ∧ (∀ c : k, algebraMap k K c ∈ V) ∧ ∀ a ∈ V, ∃ c : k, V.valuation (a - algebraMap k K c) < 1
def IsDivisorReduction₂ {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra K L] [Algebra F L]
    (V : ValuationSubring K) (E : HDiv K L) (E' : HDiv k F) : Prop :=
  ∀ P, E' P = ∑ R ∈ E.support.filter (fun R => IsCompositePlace V R P), E R
def IsConstantFieldExtension₂ (k F K L : Type) [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra K L] [Algebra F L] : Prop :=
  IsAlgClosed k ∧ IsAlgClosed K ∧ IsFunField k F ∧ IsFunField K L ∧ PadicSections.V.IsConstantFieldExtension k F K L ∧
  (∀ c, algebraMap F L (algebraMap k F c) = algebraMap K L (algebraMap k K c)) ∧
  (∀ W : HPlace k F, (∃! W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1) ∧
    ∀ W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1 → ∀ t, IsUnif W t → IsUnif W' (algebraMap F L t)) ∧
  ∀ ι : F →ₐ[k] K, ∃! Q : HPlace K L, ∀ z, Val Q (algebraMap F L z) (ι z)
def DivisorOfReduction : Prop := ∀ (k F K L : Type) [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra K L] [Algebra F L],
  IsConstantFieldExtension₂ k F K L → ∀ V : ValuationSubring K, IsRationalValuationSubring (k := k) V → ∀ (g : L) (D : HDiv K L), IsPrincipalDivisorOf g D →
    ∃ (g' : F) (D' : HDiv k F), IsPrincipalDivisorOf g' D' ∧ IsDivisorReduction₂ V D D'
def PlacesSeparateUnderReduction₂ : Prop := ∀ (k F K L : Type) [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra K L] [Algebra F L],
  IsConstantFieldExtension₂ k F K L → ∀ R R' : HPlace K L, R ≠ R' → ∃ X : Finset K, (∀ x ∈ X, x ≠ 0) ∧
    ∀ V : ValuationSubring K, IsRationalValuationSubring (k := k) V → (∀ x ∈ X, V.valuation x = 1) →
      ∀ P P' : HPlace k F, IsCompositePlace V R P → IsCompositePlace V R' P' → P ≠ P'
def ReductionDimensionBound : Prop := ∀ (k F K L : Type) [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra K L] [Algebra F L],
  IsConstantFieldExtension₂ k F K L → ∀ (o : HPlace k F) (o' : HPlace K L), o'.1.comap (algebraMap F L) = o.1 → ∀ (N : ℤ) (E : HDiv K L), 0 ≤ E →
    ∃ X : Finset K, (∀ x ∈ X, x ≠ 0) ∧ ∀ V : ValuationSubring K, IsRationalValuationSubring (k := k) V → (∀ x ∈ X, V.valuation x = 1) →
      ∀ E' : HDiv k F, IsDivisorReduction₂ V E E' →
        Module.finrank k (LSp (N • Finsupp.single o 1 - E')) ≤ Module.finrank K (LSp (N • Finsupp.single o' 1 - E))
def ExistsRationalValuationOver₂ : Prop := ∀ (k L' K : Type) [Field k] [Field L'] [Field K] [Algebra k L'] [Algebra k K], IsAlgClosed k → IsAlgClosed K →
  IsFunField k L' → ∀ (ι : L' →ₐ[k] K) (X : Finset K), (∀ x ∈ X, x ≠ 0) →
    ∀ᶠ U : HPlace k L' in Filter.cofinite, ∃ V : ValuationSubring K, IsRationalValuationSubring (k := k) V ∧ V.comap ι.toRingHom = U.1 ∧
      ∀ x ∈ X, V.valuation x = 1
end PadicSections.G.LocalCurveModels
