import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.InductiveStep

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

def ODv : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Γ : Subgroup (HE.GK K)) (c : HE.Cl K), IsOpen (Γ : Set (HE.GK K)) →
  (∀ e : ℕ, ∃ r : HE.Cl K, r ^ l ^ e = c ∧ ∀ g ∈ Γ, g r = r) → c ∈ HE.kSet (K := K) p
def OrbifoldStepOfDivisibleElements : Prop := ODv → OrbifoldStepOfKummerCover

end PuncturedLineSections
end G
end PadicSections
