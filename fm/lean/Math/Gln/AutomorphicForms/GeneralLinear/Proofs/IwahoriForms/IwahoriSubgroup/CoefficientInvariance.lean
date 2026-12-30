import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.IwahoriHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.HeckeEigenvalue
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Strong
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.Different

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriCoefficientInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (uni_jFin sup_jFin comm1 dif_iff)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem sum_int (B : AdeleComponentProperties k) (v : Pl k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  ((B.nrm v _).1).2 (sum_mem fun i hi => ((B.nrm v _).1).1 (h i hi))

theorem block_one_apply_eq_zero_of_le {R : Type} [CommRing R] (b : Blk n 1 → R) (a b' : Fin n) (h : b' ≤ a) : blk b a b' = 0 := by
  simp only [blk, of_apply]
  rw [dif_neg]
  rintro ⟨h1, h2⟩
  have := Fin.le_def.1 h
  omega

theorem uni_Uni {R : Type} [CommRing R] (b : Blk n 1 → R) : Uni (uni b : GL (Fin n) R) := by
  intro a b' hab
  show (1 + blk b) a b' = _
  rw [Matrix.add_apply, Matrix.one_apply, block_one_apply_eq_zero_of_le b a b' hab, add_zero]

theorem sup_le (B : AdeleComponentProperties k) (v : Pl k) (b : Blk n 1 → v.adicCompletion k) (hb : ∀ p, ‖b p‖ ≤ 1) :
    ‖SymmetricFunctions.sup 0 (uni b : GL (Fin n) (v.adicCompletion k))‖ ≤ 1 := by
  unfold SymmetricFunctions.sup
  refine sum_int B v _ _ fun a _ => sum_int B v _ _ fun b' _ => ?_
  split_ifs with h
  · show ‖(1 + blk b) a b'‖ ≤ 1
    have hne : a ≠ b' := fun e => by rw [e] at h; omega
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]
    simp only [blk, of_apply]
    split_ifs
    · exact hb _
    · rw [norm_zero]; exact zero_le_one
  · rw [norm_zero]; exact zero_le_one

variable [AdeleTopologyProperties k]

theorem coefficient_mul_right_of_invariant (hco1 : St_co1) (c : k) (φ : G k n → ℂ) (z : G k n) (h : ∀ g, φ (g * z) = φ g) (g : G k n) :
    co c 0 φ (g * z) = co c 0 φ g := by
  rw [← (hco1 k n c).rt 0 φ z g]
  congr 1; funext x; exact h x

end GeneralLinearForms.Proofs₂.IwahoriCoefficientInvariance
