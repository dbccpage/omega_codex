import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance

universe u

namespace PadicSections
namespace K

open B V

section Def

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def ClPair_Rep (N : ℕ) (x y : PicardZero k F) (z : k) : Prop :=
  ∃ (D D' : DegreeZeroDivisors k F) (f f' : F), f ≠ 0 ∧ f' ≠ 0 ∧ IsDivOf k F f (N • (D : HDiv k F)) ∧
    IsDivOf k F f' (N • (D' : HDiv k F)) ∧
    Disjoint (D : HDiv k F).support (D' : HDiv k F).support ∧
    DegreeZeroClass D = x ∧ DegreeZeroClass D' = y ∧
    z = ValueProdOnDivisor f (D' : HDiv k F) / ValueProdOnDivisor f' (D : HDiv k F)

variable (k F) in
def WeilPairingWellDefined (N : ℕ) : Prop :=
  ∀ (x y : PicardZero k F) (z z' : k), ClPair_Rep N x y z → ClPair_Rep N x y z' → z = z'

open Classical in
noncomputable def ClPair_e (N : ℕ) (x y : PicardZero k F) : k :=
  if h : ∃ z : k, ClPair_Rep N x y z then h.choose else 1

end Def

end K
end PadicSections
