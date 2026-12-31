import Mathlib
import Gln.AnabelianGeometry.Foundations.FrobeniusConjugacy

noncomputable section

namespace PadicSections
namespace G
namespace FrobSigA

open Polynomial

variable (p : ℕ) [Fact p.Prime]

abbrev fsK : Type := RatFunc (ZMod p)
abbrev fsC : Type := AlgebraicClosure (fsK p)
abbrev primeFieldAlgebraicClosure : IntermediateField (ZMod p) (fsC p) := algebraicClosure (ZMod p) (fsC p)

instance fsC_charP : CharP (fsC p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (fsC p)).injective p

def closureIndeterminate : fsC p := algebraMap (fsK p) (fsC p) RatFunc.X

theorem fs_tr : Transcendental (primeFieldAlgebraicClosure p) (closureIndeterminate p) := by
  have h1 : Transcendental (ZMod p) (closureIndeterminate p) :=
    (transcendental_algebraMap_iff (algebraMap (fsK p) (fsC p)).injective).2
      (RatFunc.transcendental_X (K := ZMod p))
  exact h1.extendScalars (primeFieldAlgebraicClosure p)

def fsι0 : (primeFieldAlgebraicClosure p)[X] →+* fsC p := (aeval (closureIndeterminate p)).toRingHom

theorem fsι0_inj : Function.Injective (fsι0 p) :=
  (transcendental_iff_injective.1 (fs_tr p))

def fsψ0 : (primeFieldAlgebraicClosure p)[X] →+* fsC p := (fsι0 p).comp (mapRingHom (frobenius (primeFieldAlgebraicClosure p) p))

theorem fsψ0_inj : Function.Injective (fsψ0 p) :=
  (fsι0_inj p).comp (map_injective _ (frobenius (primeFieldAlgebraicClosure p) p).injective)

def fsι : RatFunc (primeFieldAlgebraicClosure p) →+* fsC p :=
  RatFunc.liftRingHom (fsι0 p) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (fsι0_inj p))

def fsψ : RatFunc (primeFieldAlgebraicClosure p) →+* fsC p :=
  RatFunc.liftRingHom (fsψ0 p) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (fsψ0_inj p))

theorem fsι_alg (q : (primeFieldAlgebraicClosure p)[X]) : fsι p (algebraMap _ _ q) = fsι0 p q := by
  rw [show algebraMap (primeFieldAlgebraicClosure p)[X] (RatFunc (primeFieldAlgebraicClosure p)) q =
    algebraMap (primeFieldAlgebraicClosure p)[X] (RatFunc (primeFieldAlgebraicClosure p)) q / algebraMap (primeFieldAlgebraicClosure p)[X] (RatFunc (primeFieldAlgebraicClosure p)) 1 by simp]
  unfold fsι
  rw [RatFunc.liftRingHom_apply_div]
  simp

theorem fsψ_alg (q : (primeFieldAlgebraicClosure p)[X]) : fsψ p (algebraMap _ _ q) = fsψ0 p q := by
  rw [show algebraMap (primeFieldAlgebraicClosure p)[X] (RatFunc (primeFieldAlgebraicClosure p)) q =
    algebraMap (primeFieldAlgebraicClosure p)[X] (RatFunc (primeFieldAlgebraicClosure p)) q / algebraMap (primeFieldAlgebraicClosure p)[X] (RatFunc (primeFieldAlgebraicClosure p)) 1 by simp]
  unfold fsψ
  rw [RatFunc.liftRingHom_apply_div]
  simp

end FrobSigA
end G
end PadicSections

end
