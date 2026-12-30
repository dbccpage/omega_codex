import Gln.ForMathlib.Analysis.SpecialFunctions.ExpTwoPiI

noncomputable section
namespace AlgebraicNumberTheory
open NumberField AnalyticNumberTheory
open scoped Classical nonZeroDivisors

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

abbrev inverseDifferent (K : Type) [Field K] [NumberField K] : FractionalIdeal (𝓞 K)⁰ K :=
  FractionalIdeal.dual ℤ ℚ 1

theorem inverseDifferent_mul_differentIdeal : inverseDifferent K * ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
  rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)]
  exact mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

theorem exists_trace_eq_int_of_mem_inverseDifferent {x : K} (hx : x ∈ inverseDifferent K) : ∃ n : ℤ, Algebra.trace ℚ K x = n := by
  rw [FractionalIdeal.mem_dual (one_ne_zero' (FractionalIdeal (𝓞 K)⁰ K))] at hx
  obtain ⟨n, hn⟩ := hx 1 (FractionalIdeal.one_mem_one _)
  exact ⟨n, by simpa [Algebra.traceForm_apply] using hn.symm⟩

theorem mem_inverseDifferent_of_trace {x : K} (h : ∀ a : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K ((a : K) * x) = n) : x ∈ inverseDifferent K := by
  rw [FractionalIdeal.mem_dual (one_ne_zero' (FractionalIdeal (𝓞 K)⁰ K))]
  intro a ha
  obtain ⟨a', rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨n, hn⟩ := h a'
  refine ⟨n, ?_⟩
  rw [Algebra.traceForm_apply, mul_comm, hn]
  simp

def MulMemInverseDifferent (m : Ideal (𝓞 K)) (y : K) : Prop := ∀ z ∈ m, (z : K) * y ∈ inverseDifferent K

theorem MulMemInverseDifferent.mul_left {m : Ideal (𝓞 K)} {y : K} (h : MulMemInverseDifferent m y) (a : 𝓞 K) : MulMemInverseDifferent m ((a : K) * y) := by
  intro z hz
  have := h (z * a) (m.mul_mem_right a hz)
  push_cast at this
  rwa [mul_assoc] at this

def traceChar (y : K) (x : 𝓞 K) : ℂ := expTwoPiI ((Algebra.trace ℚ K ((x : K) * y) : ℚ) : ℂ)

theorem traceChar_add (y : K) (a b : 𝓞 K) : traceChar y (a + b) = traceChar y a * traceChar y b := by
  simp only [traceChar, map_add, add_mul]
  push_cast
  exact expTwoPiI_add _ _

theorem traceChar_congr {m : Ideal (𝓞 K)} {y : K} (h : MulMemInverseDifferent m y) {a b : 𝓞 K} (hab : a - b ∈ m) :
    traceChar y a = traceChar y b := by
  have e : traceChar y (a - b) = 1 := by
    obtain ⟨n, hn⟩ := exists_trace_eq_int_of_mem_inverseDifferent (h _ hab)
    rw [traceChar, hn]
    simpa using expTwoPiI_intCast n
  have := traceChar_add y (a - b) b
  rwa [sub_add_cancel, e, one_mul] at this

theorem traceChar_mul (y : K) (a b : 𝓞 K) : traceChar y (a * b) = traceChar ((b : K) * y) a := by
  simp only [traceChar]; push_cast; rw [mul_assoc]

theorem norm_traceChar (y : K) (a : 𝓞 K) : ‖traceChar y a‖ = 1 :=
  (norm_expTwoPiI _).trans (by simp)

end AlgebraicNumberTheory
