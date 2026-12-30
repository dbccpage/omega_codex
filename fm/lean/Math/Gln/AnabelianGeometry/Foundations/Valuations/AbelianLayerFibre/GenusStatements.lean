import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.Statements

noncomputable section

namespace PadicSections
namespace G

open B

def UnramifiedAbelianHurwitz : Prop :=
  ∀ (k E E' : Type) [Field k] [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'] (p l : ℕ) (g : ℤ), IsAlgClosed k → p.Prime → CharP k p → l.Prime →
    l ≠ p → IsFunField k E → IsGenus k E g → FiniteDimensional E E' → IsGalois E E' →
    (∀ σ τ : E' ≃ₐ[E] E', σ * τ = τ * σ) → (∀ σ : E' ≃ₐ[E] E', σ ^ l = 1) →
    (∀ (P : HPlace k E) (P' : HPlace k E'), P'.1.comap (algebraMap E E') = P.1 →
      ∀ t, IsUnif P t → IsUnif P' (algebraMap E E' t)) →
    IsFunField k E' ∧ IsGenus k E' ((Module.finrank E E' : ℤ) * (g - 1) + 1)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
def GoodRingResidueExtension : Prop :=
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
    ∃ hu0 : valuationLiesOverAlong (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N))) O u,
      (grdOneResHom (IntermediateField.inclusion hle).toRingHom v u (fun c => by rw [← hu]; rfl)).comp
          (grdOneResHom (grdOneIota (k₁ := k₁) N) O v hv) =
        grdOneResHom (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N))) O u hu0 ∧
      (letI := (grdOneResHom (IntermediateField.inclusion hle).toRingHom v u (fun c => by rw [← hu]; rfl)).toAlgebra;
        letI := (grdOneResHom (grdOneIota (k₁ := k₁) N) O v hv).toAlgebra;
        letI := (grdOneResHom (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N))) O u hu0).toAlgebra;
        FiniteDimensional (IsLocalRing.ResidueField v) (IsLocalRing.ResidueField u) ∧
        IsGalois (IsLocalRing.ResidueField v) (IsLocalRing.ResidueField u) ∧
        (∀ σ τ : IsLocalRing.ResidueField u ≃ₐ[IsLocalRing.ResidueField v] IsLocalRing.ResidueField u,
          σ * τ = τ * σ) ∧
        (∀ σ : IsLocalRing.ResidueField u ≃ₐ[IsLocalRing.ResidueField v] IsLocalRing.ResidueField u,
          σ ^ l = 1) ∧
        Module.finrank (IsLocalRing.ResidueField v) (IsLocalRing.ResidueField u) = l ^ (2 * gv.toNat) ∧
        ∀ (P : HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField v))
          (P' : HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField u)),
          P'.1.comap (algebraMap (IsLocalRing.ResidueField v) (IsLocalRing.ResidueField u)) = P.1 →
          ∀ t, IsUnif P t → IsUnif P' (algebraMap (IsLocalRing.ResidueField v) (IsLocalRing.ResidueField u) t))

end G
end PadicSections
