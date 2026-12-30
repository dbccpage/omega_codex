import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.GenusStatements

noncomputable section

namespace PadicSections
namespace G

open B

def TrivialInertiaOverReduction : Prop :=
  ∀ (k₁ E E' : Type) [Field k₁] [Field E] [Field E'] [Algebra k₁ E] [Algebra k₁ E'] [Algebra E E']
    [IsScalarTower k₁ E E'] [IsAlgClosed k₁] (p l : ℕ), p.Prime → l.Prime → p ≠ l → CharP k₁ p →
    FiniteDimensional E E' → IsGalois E E' → IsPGroup l (E' ≃ₐ[E] E') → IsFunField k₁ E' →
    ∀ O : ValuationSubring k₁, GrdRankOne O → ∀ W : ValuationSubring E',
    ∀ hW : valuationLiesOverAlong (algebraMap k₁ E') O W, ¬ Function.Surjective (grdOneResHom (algebraMap k₁ E') O W hW) →
    ∀ σ : E' ≃ₐ[E] E', (∀ y, σ y ∈ W ↔ y ∈ W) → (∀ y ∈ W, W.valuation (σ y - y) < 1) → σ = 1

set_option synthInstance.maxHeartbeats 400000 in
def ResidueExtensionUnramified : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ hle : N ≤ IntermediateField.fixedField (grdOneH0 (l := l) N),
  ∀ (v : ValuationSubring N) (gv : ℤ) (hv : valuationLiesOverAlong (grdOneIota (k₁ := k₁) N) O v),
    (letI := (grdOneResHom (grdOneIota (k₁ := k₁) N) O v hv).toAlgebra;
      IsFunField (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField v) ∧
      IsGenus (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField v) gv) →
    ∀ (u : ValuationSubring (IntermediateField.fixedField (grdOneH0 (l := l) N))) (hu : u.comap (IntermediateField.inclusion hle).toRingHom = v),
    ∀ hu0 : valuationLiesOverAlong (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N))) O u,
      letI := (grdOneResHom (IntermediateField.inclusion hle).toRingHom v u (fun c => by rw [← hu]; rfl)).toAlgebra;
      letI := (grdOneResHom (grdOneIota (k₁ := k₁) N) O v hv).toAlgebra;
      letI := (grdOneResHom (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N))) O u hu0).toAlgebra;
        ∀ (P : HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField v))
          (P' : HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField u)),
          P'.1.comap (algebraMap (IsLocalRing.ResidueField v) (IsLocalRing.ResidueField u)) = P.1 →
          ∀ t, IsUnif P t → IsUnif P' (algebraMap (IsLocalRing.ResidueField v) (IsLocalRing.ResidueField u) t)

end G
end PadicSections
