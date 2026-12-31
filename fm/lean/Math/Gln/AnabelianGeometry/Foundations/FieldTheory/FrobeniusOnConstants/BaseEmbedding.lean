import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FrobSigA

open Polynomial

variable (p : ℕ) [Fact p.Prime]

def zmodPolyToRatFunc : (ZMod p)[X] →+* RatFunc (primeFieldAlgebraicClosure p) :=
  (algebraMap (primeFieldAlgebraicClosure p)[X] (RatFunc (primeFieldAlgebraicClosure p))).comp (mapRingHom (algebraMap (ZMod p) (primeFieldAlgebraicClosure p)))

theorem zmodPolyToRatFunc_inj : Function.Injective (zmodPolyToRatFunc p) :=
  (IsFractionRing.injective (primeFieldAlgebraicClosure p)[X] (RatFunc (primeFieldAlgebraicClosure p))).comp
    (map_injective _ (algebraMap (ZMod p) (primeFieldAlgebraicClosure p)).injective)

def fsm : fsK p →+* RatFunc (primeFieldAlgebraicClosure p) :=
  RatFunc.liftRingHom (zmodPolyToRatFunc p) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (zmodPolyToRatFunc_inj p))

theorem ratFuncEmbedding_X : fsm p RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, show algebraMap (ZMod p)[X] (fsK p) Polynomial.X =
    algebraMap (ZMod p)[X] (fsK p) Polynomial.X / algebraMap (ZMod p)[X] (fsK p) 1 by simp]
  unfold fsm
  rw [RatFunc.liftRingHom_apply_div]
  simp [zmodPolyToRatFunc]

theorem fs_ext (f g : fsK p →+* fsC p) (h : f RatFunc.X = g RatFunc.X) : f = g := by
  apply IsFractionRing.ringHom_ext (A := (ZMod p)[X])
  intro q
  have hc : f.comp (algebraMap (ZMod p)[X] (fsK p)) = g.comp (algebraMap (ZMod p)[X] (fsK p)) := by
    apply Polynomial.ringHom_ext
    · intro a
      have := RingHom.congr_fun (Subsingleton.elim
        ((f.comp (algebraMap (ZMod p)[X] (fsK p))).comp C)
        ((g.comp (algebraMap (ZMod p)[X] (fsK p))).comp C)) a
      simpa using this
    · simpa [RatFunc.algebraMap_X] using h
  exact RingHom.congr_fun hc q

theorem fs_ιm : (fsι p).comp (fsm p) = algebraMap (fsK p) (fsC p) := by
  apply fs_ext
  rw [RingHom.comp_apply, ratFuncEmbedding_X, ← RatFunc.algebraMap_X, fsι_alg]
  simp [fsι0, closureIndeterminate]

theorem fs_ψm : (fsψ p).comp (fsm p) = algebraMap (fsK p) (fsC p) := by
  apply fs_ext
  rw [RingHom.comp_apply, ratFuncEmbedding_X, ← RatFunc.algebraMap_X, fsψ_alg]
  simp [fsψ0, fsι0, closureIndeterminate]

end FrobSigA
end G
end PadicSections

end
