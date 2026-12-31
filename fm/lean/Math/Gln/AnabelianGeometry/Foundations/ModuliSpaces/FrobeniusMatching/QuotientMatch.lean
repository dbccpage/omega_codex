import Gln.AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.PlaceAbove
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.UltraproductAutomorphism

namespace PadicSections
namespace G
namespace FrobeniusMatchingMonomialMatrix
open B HR LabelledCurveModuli FixedPointSeriesCongruence UltraproductAutomorphism
noncomputable section

def FrobeniusMatchPermutedLabels : Prop := ∀ F : FrattiniFrame.Fam, GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
  ∀ (ix : ℕ → F.I) (D : FamilyLimitIsomorphism.GeneralUltralimitData F U ix) (π : Equiv.Perm (Fin F.n)) (φ : ∀ i, F.A (ix i) ≃+* F.A (ix i)),
  (∀ i (x : F.L (ix i)), ∃ y : F.L (ix i), φ i (algebraMap _ _ x) = algebraMap _ _ y) →
  (∀ i (y : F.L (ix i)), ∃ x : F.L (ix i), φ i (algebraMap _ _ x) = algebraMap _ _ y) →
  (∀ i (a : F.k), ∃ b : F.k, φ i (algebraMap _ _ (algebraMap F.k (F.L (ix i)) a)) =
    algebraMap _ _ (algebraMap F.k (F.L (ix i)) b)) →
  (∀ᶠ i in (U : Filter ℕ), ∀ c (x y : F.L (ix i)), φ i (algebraMap _ _ x) = algebraMap _ _ y →
    (x ∈ (F.S (ix i) c).1 ↔ y ∈ (F.S (ix i) (π c)).1)) →
  ∀ Φ : D.As ≃+* D.As, (∀ a, D.J (Φ a) = upMap (R := fun i => F.A (ix i)) φ (D.J a)) →
  (∀ x : D.Sf, ∃ y : D.Sf, Φ (algebraMap _ _ x) = algebraMap _ _ y) →
  (∀ y : D.Sf, ∃ x : D.Sf, Φ (algebraMap _ _ x) = algebraMap _ _ y) →
  ∃ α : MulAut F.Q,
    (∀ (ψ : twT (UltralimitFunctionField.UP U (FamilyLimitIsomorphism.kS F)) D.Sf D.As F.l (UltralimitFunctionField.Sst (FamilyLimitIsomorphism.GeneralLabelSequence F ix) D.Sf D.pl) ≃+*
        twT (UltralimitFunctionField.UP U (FamilyLimitIsomorphism.kS F)) D.Sf D.As F.l (UltralimitFunctionField.Sst (FamilyLimitIsomorphism.GeneralLabelSequence F ix) D.Sf D.pl)),
      (∀ y, ((ψ y : _) : D.As) = Φ y) → ∀ σ σ', twIsConj ψ σ σ' → D.nuL σ' = α (D.nuL σ)) ∧
    ∀ᶠ i in (U : Filter ℕ), ∀ (ψ : twT F.k (F.L (ix i)) (F.A (ix i)) F.l (Set.range (F.S (ix i))) ≃+*
        twT F.k (F.L (ix i)) (F.A (ix i)) F.l (Set.range (F.S (ix i)))),
      (∀ y, ((ψ y : _) : F.A (ix i)) = φ i y) → ∀ σ σ', twIsConj ψ σ σ' → F.nu (ix i) σ' = α (F.nu (ix i) σ)

def QuotientMatchImplication : Prop := E0 → B1a → FrobeniusMatchPermutedLabels → B1l

end
end FrobeniusMatchingMonomialMatrix
end G
end PadicSections
