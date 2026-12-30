import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.WeakStatement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ApproximationStatement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ConjugateDegrees
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.RootsOfUnityStabilizer
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.KummerCharacter
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ConstantRoots

namespace PadicSections
namespace G
namespace KummerFromApproximation

open Classical in
noncomputable def kummerLogOfDegree {R : Type} [Field R] (p r : ℕ) (ζ β₀ : R) (Nβ : ℕ+) (a : ProfiniteInteger) : ZMod r :=
  if hx : ∃ k : ZMod r, ζ ^ k.val = β₀ ^ (p ^ (a.1 Nβ).val - 1) then hx.choose else 1

theorem kummerLogOfDegree_eq {R : Type} [Field R] {p r : ℕ} [NeZero r] {ζ : R} (hζ : IsPrimitiveRoot ζ r)
    (β₀ : R) (Nβ : ℕ+) (a : ProfiniteInteger) (k : ZMod r) (hk : ζ ^ k.val = β₀ ^ (p ^ (a.1 Nβ).val - 1)) :
    kummerLogOfDegree p r ζ β₀ Nβ a = k := by
  have hx : ∃ k : ZMod r, ζ ^ k.val = β₀ ^ (p ^ (a.1 Nβ).val - 1) := ⟨k, hk⟩
  unfold kummerLogOfDegree
  rw [dif_pos hx]
  have h1 : ζ ^ hx.choose.val = ζ ^ k.val := hx.choose_spec.trans hk.symm
  exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h1)

end KummerFromApproximation
end G
end PadicSections
