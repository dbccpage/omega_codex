import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.LargeSetStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.CountableModel

noncomputable section

namespace PadicSections
namespace G
namespace CountableModelExistence

open B FrattiniFrame FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField

def C0X : Prop :=
  ∀ (KK F : Type) [Field KK] [Field F] [Algebra KK F], IsAlgClosed KK → IsFunField KK F →
  ∀ (Y : Set KK) (Z : Set (HPlace KK F)) (X : Set F), Y.Countable → Z.Countable → X.Countable →
    ∃ (k1 F1 : Type) (_ : Field k1) (_ : Field F1) (_ : Algebra k1 KK) (_ : Algebra k1 F1)
      (_ : Algebra F1 F) (_ : Algebra k1 F) (_ : IsScalarTower k1 KK F) (_ : IsScalarTower k1 F1 F),
      IsModel k1 KK F1 F ∧ Countable k1 ∧ Y ⊆ Set.range (algebraMap k1 KK) ∧
        (∀ V ∈ Z, ¬ Off (F1 := F1) V) ∧ X ⊆ Set.range (algebraMap F1 F)

def NuFix : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (ix : ℕ → F.I) (D : GeneralUltralimitData F U ix), ∃ X : Set D.Sf, X.Countable ∧
      ∀ σ : D.Sf ≃+* D.Sf, (∀ x ∈ X, σ x = x) → ∃ th : D.As ≃+* D.As,
        (∀ a : D.Sf, th (algebraMap D.Sf D.As a) = algebraMap D.Sf D.As (σ a)) ∧
        ∀ (g g' : towerGaloisGroup₂ (UP U (kS F)) D.Sf D.As F.l (Sst (GeneralLabelSequence F ix) D.Sf D.pl)),
          (∀ (y y' : twT (UP U (kS F)) D.Sf D.As F.l (Sst (GeneralLabelSequence F ix) D.Sf D.pl)),
            (y' : D.As) = th (y : D.As) →
              ((g' y' : twT _ _ _ _ _) : D.As) = th ((g y : twT _ _ _ _ _) : D.As)) →
          D.nuL g' = D.nuL g

end CountableModelExistence
end G
end PadicSections
