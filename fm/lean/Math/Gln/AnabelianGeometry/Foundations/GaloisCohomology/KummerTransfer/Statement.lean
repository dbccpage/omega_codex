import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements

namespace PadicSections
namespace G

def KummerTransferCharAtPlace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : Subgroup (HE.RatFuncZModGaloisGroup p)), IsOpenNormalSubgroup N →
  ∀ W : ValuationSubring (HE.RatFuncZModClosure p), (∃ x : HE.RatFuncZModGaloisGroup p, x ≠ 1 ∧ HE.InertAt x W) →
    (∀ c : HE.RatFuncZModGaloisGroup p, HE.CKeeps c W → c ∈ N) →
    ∃ r₁ : ℕ, ∀ r : ℕ, ∀ hr : r.Prime, r₁ < r →
      ∃ (be : HE.RatFuncZModGaloisGroup p → ZMod r) (φ : ProfiniteInteger → ZMod r), IsOpenKernelCharOn r N be ∧
        (∀ a : ProfiniteInteger, a.1 ⟨r, hr.pos⟩ ≠ 0 → φ a ≠ 0) ∧
        ∀ g y : HE.RatFuncZModGaloisGroup p, y ∈ N → IsProRElement r y → HE.CKeeps y (HE.act g W) →
          (g ∉ N → be y = 0) ∧ (g ∈ N → ∀ a : ProfiniteInteger, HE.CDegIs p y a → be y = φ a)

end G
end PadicSections
