import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.PowerSumPositivity
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.RootOfUnitySums
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.PowerSums

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isHecke_mul {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {a b : Ide ka K →* Rˣ} (ha : IsHecke M a) (hb : IsHecke M b) : IsHecke M (a * b) := by
  obtain ⟨⟨na, hna, ha1⟩, ha2, ha3⟩ := ha
  obtain ⟨⟨nb, hnb, hb1⟩, hb2, hb3⟩ := hb
  refine ⟨⟨na * nb, Nat.mul_pos hna hnb, fun x => ?_⟩, fun x hx => ?_, fun x hx hM => ?_⟩
  · rw [MonoidHom.mul_apply, mul_pow, pow_mul, ha1, one_pow, mul_comm na, pow_mul, hb1, one_pow,
      mul_one]
  · rw [MonoidHom.mul_apply, ha2 x hx, hb2 x hx, mul_one]
  · rw [MonoidHom.mul_apply, ha3 x hx hM, hb3 x hx hM, mul_one]

theorem isHecke_pow₂ {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {a : Ide ka K →* Rˣ} (ha : IsHecke M a) (i : ℕ) : IsHecke M (a ^ i) := by
  induction i with
  | zero =>
    refine ⟨⟨1, one_pos, fun x => by simp⟩, fun x _ => by simp, fun x _ _ => by simp⟩
  | succ i ih => rw [pow_succ]; exact isHecke_mul ih ha

theorem isHecke_of_isHecke_empty {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {a : Ide ka K →* Rˣ} (ha : IsHecke ∅ a) : IsHecke M a :=
  ⟨ha.1, ha.2.1, fun x hx _ => ha.2.2 x hx (fun v hv => absurd hv (Finset.notMem_empty v))⟩

theorem coe_mul_pow_ideleCharacter_apply {R : Type} [CommRing R] (th ch0 : Ide ka K →* Rˣ) (i : ℕ)
    (y : Ide ka K) : (((th * ch0 ^ i) y : Rˣ) : R) = (th y : R) * (ch0 y : R) ^ i := by
  simp [MonoidHom.mul_apply, MonoidHom.pow_apply]

end FunctionFieldLFunctionRoots
end G
end PadicSections
