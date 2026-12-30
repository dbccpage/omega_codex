import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.DiagonalIdele

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem uniformizerIdele_add {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (pi : B.HPlace ka K → Kˣ) (D E : B.HDiv ka K) :
    piE pi (D + E) = piE pi D * piE pi E := by
  apply Subtype.ext; funext v
  simp [piE, zpow_add]

theorem uniformizerIdele_single_natCast {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (pi : B.HPlace ka K → Kˣ) (v : B.HPlace ka K) (n : ℕ) :
    piE pi (Finsupp.single v ((n : ℤ))) = piE pi (Finsupp.single v 1) ^ n := by
  induction n with
  | zero => apply Subtype.ext; funext w; simp [piE]
  | succ n ih =>
    rw [pow_succ, ← ih, ← uniformizerIdele_add, ← Finsupp.single_add]
    push_cast; rfl

def divisorNormHom {ka K ka1 K1 : Type} [Field ka] [Field K] [Algebra ka K] [Field ka1] [Field K1]
    [Algebra ka1 K1] (bel : B.HPlace ka1 K1 → B.HPlace ka K) (r : B.HPlace ka1 K1 → ℕ) :
    B.HDiv ka1 K1 →+ B.HDiv ka K :=
  Finsupp.liftAddHom fun w => (Finsupp.singleAddHom (bel w)).comp (AddMonoidHom.mulRight (r w : ℤ))

theorem divisorNormHom_apply {ka K ka1 K1 : Type} [Field ka] [Field K] [Algebra ka K] [Field ka1]
    [Field K1] [Algebra ka1 K1] (bel : B.HPlace ka1 K1 → B.HPlace ka K) (r : B.HPlace ka1 K1 → ℕ)
    (D : B.HDiv ka1 K1) :
    divisorNormHom bel r D = D.sum fun w n => Finsupp.single (bel w) (n * (r w : ℤ)) := by
  rw [divisorNormHom, Finsupp.liftAddHom_apply]; rfl

theorem divisorNormHom_single {ka K ka1 K1 : Type} [Field ka] [Field K] [Algebra ka K] [Field ka1]
    [Field K1] [Algebra ka1 K1] (bel : B.HPlace ka1 K1 → B.HPlace ka K) (r : B.HPlace ka1 K1 → ℕ)
    (w : B.HPlace ka1 K1) :
    divisorNormHom bel r (Finsupp.single w 1) = Finsupp.single (bel w) (r w : ℤ) := by
  simp [divisorNormHom]

end FunctionFieldLFunctionRoots
end G
end PadicSections
