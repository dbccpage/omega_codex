import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdeleNormBasics
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem nrm_def (v : Pl k) (x : v.adicCompletion k) :
    ‖x‖ = WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (Valued.v x) := FinitePlace.norm_def v x

theorem nrm_int (v : Pl k) (x : v.adicCompletion k) : ‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers k := by
  rw [Valued.toNormedField.norm_le_one_iff, HeightOneSpectrum.mem_adicCompletionIntegers]

theorem nrm_le (v : Pl k) (x y : v.adicCompletion k) : ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y := by
  rw [nrm_def, nrm_def, NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le

theorem nrm_exp (v : Pl k) (x : v.adicCompletion k) (j : ℤ) : Valued.v x = WithZero.exp (-j) ↔ ‖x‖ = q v ^ (-j) := by
  have e : ((WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (WithZero.exp (-j)) : NNReal) : ℝ) = q v ^ (-j) := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    have u : WithZero.unzero (WithZero.exp_ne_zero : WithZero.exp (-j) ≠ 0) = Multiplicative.ofAdd (-j) := rfl
    rw [u]; simp [q]
  rw [nrm_def, ← e, NNReal.coe_inj]
  exact (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).injective.eq_iff.symm

theorem nrm_add (v : Pl k) (x y : v.adicCompletion k) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  rcases le_total (Valued.v x) (Valued.v y) with h | h
  · exact le_max_of_le_right ((nrm_le v _ _).2 ((Valued.v.map_add x y).trans (max_le h le_rfl)))
  · exact le_max_of_le_left ((nrm_le v _ _).2 ((Valued.v.map_add x y).trans (max_le le_rfl h)))

theorem nrm_nat (v : Pl k) (N : ℕ) : ‖(N : v.adicCompletion k)‖ ≤ 1 := by
  rw [nrm_int]; exact natCast_mem _ N

theorem nrm_q (v : Pl k) : ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k)‖ < 1 := by
  have := (FinitePlace.norm_lt_one_iff_mem (K := k) v ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k)).2 (Ideal.absNorm_mem _)
  simpa [FinitePlace.embedding_apply] using this

theorem small (S : Finset (Pl k)) (ε : Pl k → ℝ) (h : ∀ v, 0 < ε v) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ v ∈ S, ‖(N : v.adicCompletion k)‖ ≤ ε v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert w S hw ih =>
    obtain ⟨N, hN, hS⟩ := ih
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (h w) (nrm_q w)
    have h0 : Ideal.absNorm w.asIdeal ≠ 0 := (HeightOneSpectrum.one_lt_absNorm w).ne_bot
    refine ⟨Ideal.absNorm w.asIdeal ^ m * N, mul_ne_zero (pow_ne_zero _ h0) hN, fun v hv => ?_⟩
    push_cast
    rw [norm_mul]
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (nrm_nat _ N)).trans hm.le
    · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hS v hv)
      have := nrm_nat v (Ideal.absNorm w.asIdeal ^ m)
      simpa using this

end GeneralLinearForms.Proofs₂.AdeleNormBasics
