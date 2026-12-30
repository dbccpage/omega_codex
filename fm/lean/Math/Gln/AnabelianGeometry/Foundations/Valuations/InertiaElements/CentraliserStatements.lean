import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.InertiaNormaliser
import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.ConstantResidues

noncomputable section

namespace PadicSections
namespace G

def InertiaCentralizingConjugate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K']
    [Algebra F K'], B.IsFunField F K' → ∀ (r r' : ℕ) (s : ValuationSubring (HE.Cl K'))
    (ta si : HE.GK K'), r.Prime → r'.Prime → r ≠ p → r' ≠ p → HE.IsProLElement r ta → HE.InertAt ta s →
    (∀ x, HE.InertAt x s → HE.IsProLElement r x → ∃ g, HE.InertAt g s ∧
      g * x * g⁻¹ ∈ closure (Subgroup.zpowers ta : Set (HE.GK K'))) →
    HE.InertAt si s → HE.IsProLElement r' si → ∃ g, HE.InertAt g s ∧ Commute (g * si * g⁻¹) ta

def RatFuncZModIsFunctionField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], B.IsFunField (ZMod p) (RatFunc (ZMod p))

def FunctionFieldGaloisInertia : Prop :=
  ∀ (p : ℕ) (ka E : Type) [Field ka] [Field E] [Algebra ka E], GaloisInertiaProperties p ka E (HE.Cl E)

end G
end PadicSections
