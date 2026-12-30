import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.LegendreCurvePoints
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf OnK)
def X0g : Prop := ∀ (κ F K : Type) [Field κ] [Field F] [Field K] [Algebra κ F] [Algebra κ K],
  IsAlgClosed κ → IsAlgClosed K → IsFunField κ F → ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra F L),
    IsFunField K L ∧ PadicSections.V.IsConstantFieldExtension κ F K L ∧ ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)
def X1g : Prop := ∀ (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L],
  IsAlgClosed κ → IsAlgClosed K → IsFunField κ F → IsFunField K L → PadicSections.V.IsConstantFieldExtension κ F K L →
  (∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) →
  (∃ φ : Pic κ F →+ Pic K L, Function.Injective φ ∧ ∀ W : HPlace κ F, (∃! W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1) ∧
    ∀ W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1 → (∀ t, IsUnif W t → IsUnif W' (algebraMap F L t)) ∧
      φ (QuotientAddGroup.mk (Finsupp.single W 1)) = QuotientAddGroup.mk (Finsupp.single W' 1)) ∧
  (∀ ι : F →ₐ[κ] K, ∃! Q : HPlace K L, ∀ z, Val Q (algebraMap F L z) (ι z)) ∧
  ∀ (s : F ≃+* F) (g : K ≃+* K), (∀ c, ∃ c', s (algebraMap κ F c) = algebraMap κ F c' ∧ g (algebraMap κ K c) = algebraMap κ K c') →
    (∀ c', ∃ c, g (algebraMap κ K c) = algebraMap κ K c') →
    ∃ s' : ConstantPreservingAut₃ K L, OnK s' g ∧ ∀ z, s'.σ (algebraMap F L z) = algebraMap F L (s z)
def ExistsPlaceOver₂ : Prop := ∀ (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L],
  IsAlgClosed κ → IsFunField κ F → PadicSections.V.IsConstantFieldExtension κ F K L →
  (∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) →
  ∀ W : HPlace κ F, ∃ W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1
end PadicSections.G.LocalCurveModels
