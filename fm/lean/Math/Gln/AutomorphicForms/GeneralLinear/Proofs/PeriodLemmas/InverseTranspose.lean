import Gln.AutomorphicForms.GeneralLinear.PeriodLemmas.FactorizableFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.CosetOrbitCount

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeriodInverseTranspose
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

section mat
variable {R : Type} [CommRing R] {n : ℕ}

theorem inverseTranspose_mul₇ (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := Units.ext (transpose_mul _ _)
theorem inverseTranspose_inverseTranspose₆ (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := Units.ext (by simp [transposeInverse₃])

end mat

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem inverseTranspose_mem_integralGL₃ (hc : AdelicAnalysis.St_cmp) (v : Pl k) (u : GL (Fin n) (v.adicCompletion k)) (hu : u ∈ KO v n) :
    transposeInverse₃ u ∈ KO v n := by
  rw [(hc k n).ko] at hu ⊢
  exact fun a b => ⟨(hu b a).2, (hu b a).1⟩

theorem tinv_jFin_eq_jFin_tinv (v : Pl k) (g : GL (Fin n) (v.adicCompletion k)) :
    transposeInverse₃ (finitePlaceEmbedding v g : G k n) = finitePlaceEmbedding v (transposeInverse₃ g) := by
  apply Units.ext
  ext a b
  simp [transposeInverse₃, finitePlaceEmbedding, emb, Matrix.one_apply, eq_comm]
