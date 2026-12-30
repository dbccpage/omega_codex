import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.RationalPlace
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.RamifiedAtConductor

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def TameConductorNoRationalPlace : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (xi : HE.GK K →* (PadicAlgCl l)ˣ), IsOpen ((xi.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) →
    (∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ g, xi g ^ n = 1) →
  ∀ (M' : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M' ch →
    GalOf pi M' ch xi → (∀ x0 : B.HPlace ka K, x0 ∉ M' → x0.deg ≠ 1) →
  ∀ x ∈ M', (∀ u : Ide ka K, IsLocU x u → ch u = 1) →
  ∀ w : ValuationSubring (HE.Cl K), HE.below w = x.1 → ∀ i, HE.InertAt i w → xi i = 1

theorem tameConductorDescent_of_noRationalPlace (hN : TameConductorNoRationalPlace) : TameConductorDescent := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi xi hopen hord M' ch hch hG x hx hloc w hw i hi
  by_cases hr : ∃ x0 : B.HPlace ka K, x0 ∉ M' ∧ x0.deg = 1
  · obtain ⟨x0, hx0, hd⟩ := hr
    exact character_eq_one_on_inertia_of_rational_place hp hlp hK pi hpi xi M' ch hch hG x hloc x0 hx0 hd w hw i hi
  · push Not at hr
    exact hN l p hp hlp ka K hK pi hpi xi hopen hord M' ch hch hG hr x hx hloc w hw i hi

theorem etRamT_holds : EtRamT := tame_character_ramified_at_conductor tameClassFieldCharacter_bId reciprocity_holds₂

theorem primeToPCharacterConductor_of_noRationalPlace (hN : TameConductorNoRationalPlace) : PrimeToPCharacterConductor :=
  primeToPCharacterConductor_of_descent tameClassFieldCharacter_bId reciprocity_holds₂ (tameConductorDescent_of_noRationalPlace hN)

theorem tameCharacterConductor_of_noRationalPlace (hN : TameConductorNoRationalPlace) : TameCharacterConductor :=
  tameCharacterConductor_of_descent tameClassFieldCharacter_bId reciprocity_holds₂ (tameConductorDescent_of_noRationalPlace hN)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
