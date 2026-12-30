import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.Rho
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology

noncomputable section

section Src
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def firstGaussVariable₂AtEveryPrime : s.G.CC := s.G.θ (Fin.castAdd M.e 0)

def transverseGaussVariableAtEveryPrime (l : Fin s.S.e) : s.G.CC := s.G.θ (Fin.natAdd (M.d + 1) (Fin.cast s.O.he l))

def levelSubstScalarAtEveryPrime (n : ℕ) : Fin s.S.g → s.G.CC :=
  Fin.cons ((p : s.G.CC) ^ n * firstGaussVariable₂AtEveryPrime s) fun l => (p : s.G.CC) ^ n * s.S.vr' l * transverseGaussVariableAtEveryPrime s l

def rhoAtEveryPrime (n : ℕ) : s.S.Ainf →+* IteratedPowerSeries s.G.CC := leafRingToPlane s.S (levelSubstScalarAtEveryPrime s n)

def levelLeafSeriesToPlaneAtEveryPrime (n : ℕ) : s.S.PS →+* IteratedPowerSeries s.G.CC := leafSeriesToPlane s.S (levelSubstScalarAtEveryPrime s n)

def scaledLatticeVector₄AtEveryPrime (n : ℕ) (b : M.B) : padicRationalSpace p s.S.h := ((p ^ n : ℕ) : ℚ_[p])⁻¹ • fun i => toV p b (Fin.cast s.O.hh i)

end Src

end

end AbsoluteGrothendieck.ConstantClassPlane.Rho
