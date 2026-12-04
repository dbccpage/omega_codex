import MUBFullBridge.PhysicalKernelCoordinates

/-!
# The four-basis exterior measurement matrix

Rows are the first five rays of each of four quaternionic bases. Columns are
the 66 increasing pairs of ambient complex coordinates. Each weighted row
uses the same six-entry centering trace.
-/

namespace MUBFullBridge.MeasurementFrame

noncomputable section

open MUBFullBridge.QuaternionicBridge
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

abbrev Pair12 := MinorPair 12

def ketIndex : Fin 12 ≃ KetIndex := (finSumFinEquiv (m := 6) (n := 6)).symm

/-- One physical measurement acting on each unordered ambient minor. -/
def physicalCovector (b : RayVector) (p : Pair12) : ℂ :=
  conj (rayMinor b (ketIndex p.1.1) (ketIndex p.1.2))

def tracePair (k : Fin 6) : Pair12 :=
  ⟨(Fin.castAdd 6 k, Fin.natAdd 6 k), by change k.val < 6 + k.val; omega⟩

def traceEntry (p : Pair12) : ℂ := ∑ k, if p = tracePair k then 1 else 0

/-- Six for coordinate rows and one for Fourier rows. -/
def rowWeight (r : Fin 20) : ℝ := if (physicalBasisIndex r).val = 0 then 6 else 1

/-- The centered exterior measurement matrix on the fixed four bases. -/
def frame : Matrix (Fin 20) Pair12 ℂ := fun r p =>
  (rowWeight r : ℂ) * physicalCovector (physicalMeasurement r) p - traceEntry p

end
end MUBFullBridge.MeasurementFrame
