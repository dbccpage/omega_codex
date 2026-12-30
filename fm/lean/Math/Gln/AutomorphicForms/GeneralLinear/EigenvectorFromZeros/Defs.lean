import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def hs {A : Type} [Ring A] (e : ℕ → A) (m : ℕ) : ℕ → A
  | 0 => 1
  | j + 1 => ∑ i : Fin (j + 1), if i.val < m then (-1) ^ i.val * e (i.val + 1) * hs e m (j - i.val) else 0
termination_by j => j
decreasing_by omega

section
variable {R : Type} [CommRing R] {m : ℕ}
def row (x : Fin m → R) : GL (Fin (m + 1)) R := transposeInverse₃ (col m (-x))
def HasLastRowZeroOffDiagonal (x : GL (Fin (m + 1)) R) : Prop := ∀ b : Fin (m + 1), b.val < m → x.val (Fin.last m) b = 0
end

end GeneralLinearForms.EigenvectorFromZeros
