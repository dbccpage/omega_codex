import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.UnipotentConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalUnipotentCongruence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance

section mat
variable {R : Type} [CommRing R] {n : ℕ}
theorem uni_add (x y : Blk n 1 → R) : (uni (x + y) : GL (Fin n) R) = uni x * uni y := by
  refine Units.ext ?_
  show 1 + blk (x + y) = (1 + blk x) * (1 + blk y)
  have : blk (x + y) = blk x + blk y := by
    ext a c; simp only [blk, of_apply, Matrix.add_apply]; split_ifs <;> simp
  rw [this, add_mul, mul_add, mul_add, blk_mul, one_mul, one_mul, mul_one, add_zero]; abel
end mat

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem blk_le (x : Blk n 1 → v.adicCompletion k) {r : ℝ} (r0 : 0 ≤ r) (h : ∀ p, ‖x p‖ ≤ r) (a c : Fin n) : ‖(blk x : Matrix (Fin n) (Fin n) _) a c‖ ≤ r := by
  simp only [blk, of_apply]
  split_ifs
  · exact h _
  · simpa using r0

theorem uni_kl (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (x : Blk n 1 → v.adicCompletion k) {t : v.adicCompletion k} (h1 : ∀ p, ‖x p‖ ≤ 1) (h2 : ∀ p, ‖x p‖ ≤ ‖t‖) : (uni x : GL (Fin n) _) ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have e1 : (uni x : GL (Fin n) (v.adicCompletion k)).val - 1 = blk x := by show 1 + blk x - 1 = _; simp
  have e2 : ((uni x : GL (Fin n) (v.adicCompletion k))⁻¹).val - 1 = -blk x := by show 1 - blk x - 1 = _; simp
  refine ⟨GeneralLinearForms.Proofs₂.WhittakerUnipotentConjugation.mem_integralGL_of_norm_sub_one_le Bs C (fun a c => by rw [e1]; exact blk_le x zero_le_one h1 a c) (fun a c => by rw [e2, Matrix.neg_apply, norm_neg]; exact blk_le x zero_le_one h1 a c), fun a c => ?_⟩
  rw [e1]; exact blk_le x (norm_nonneg _) h2 a c

end GeneralLinearForms.Proofs₂.LocalUnipotentCongruence
