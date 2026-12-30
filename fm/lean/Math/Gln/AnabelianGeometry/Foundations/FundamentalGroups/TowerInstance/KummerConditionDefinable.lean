import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableZeros
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

def satisfiesCuspKummerCondition (F : Fam) (ch : F.Q →* Multiplicative (ZMod (F.l ^ F.b))) (μ : Fin F.n → ℤ) (o : MarkedFamilyMember F) : Prop :=
  ∃ f : F.L o.i, f ≠ 0 ∧ IsDivOf F.k (F.L o.i) f (∑ i, Finsupp.single (F.S o.i i) (μ i)) ∧
    ∃ y : twT F.k (F.L o.i) (F.A o.i) F.l (Set.range (F.S o.i)), y ^ (F.l ^ F.b) = algebraMap (F.L o.i) _ f ∧
      ∀ si, si y = algebraMap (F.L o.i) _ (algebraMap F.k (F.L o.i) (F.ze o.i)) ^
        (Multiplicative.toAdd (ch (F.nu o.i si))).val * y

def cuspKummerConditionDefinable : Prop :=
  ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → F.b ≤ F.m → ∀ (ch : F.Q →* Multiplicative (ZMod (F.l ^ F.b))) (μ : Fin F.n → ℤ),
    ∃ ta ∈ definableFunctionRing F 0, ∀ o : MarkedFamilyMember F, o.s = 0 → (ta o = 0 ↔ satisfiesCuspKummerCondition F ch μ o)

end HR
end G
end PadicSections
