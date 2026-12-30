import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.TraceForm.NilpotentOfTraceZero

noncomputable section

namespace PadicSections.G.RegularTraceForm

variable {A : Type} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]

def regularTrace₂ (x : A) : ℚ := LinearMap.trace ℚ A (LinearMap.mulLeft ℚ x)

lemma regularTrace₂_add (x y : A) : regularTrace₂ (x + y) = regularTrace₂ x + regularTrace₂ y := by
  have e : LinearMap.mulLeft ℚ (x + y) = LinearMap.mulLeft ℚ x + LinearMap.mulLeft ℚ y := by
    ext z; simp [add_mul]
  simp only [regularTrace₂, e, map_add]

lemma regularTrace₂_smul (c : ℚ) (x : A) : regularTrace₂ (c • x) = c * regularTrace₂ x := by
  have e : LinearMap.mulLeft ℚ (c • x) = c • LinearMap.mulLeft ℚ x := by
    ext z; simp
  simp only [regularTrace₂, e, map_smul, smul_eq_mul]

lemma regularTrace₂_comm (x y : A) : regularTrace₂ (x * y) = regularTrace₂ (y * x) := by
  simp only [regularTrace₂, LinearMap.mulLeft_mul]
  exact LinearMap.trace_mul_comm ℚ _ _

def regularTraceForm₂ : LinearMap.BilinForm ℚ A :=
  LinearMap.mk₂ ℚ (fun x y => regularTrace₂ (x * y))
    (fun x y z => by rw [add_mul, regularTrace₂_add])
    (fun c x y => by rw [smul_mul_assoc, regularTrace₂_smul, smul_eq_mul])
    (fun x y z => by rw [mul_add, regularTrace₂_add])
    (fun c x y => by rw [mul_smul_comm, regularTrace₂_smul, smul_eq_mul])

lemma regularTraceForm₂_apply (x y : A) : regularTraceForm₂ x y = regularTrace₂ (x * y) := rfl

lemma isNilpotent_of_regularTrace_mul_eq_zero (x : A) (hx : ∀ y, regularTrace₂ (x * y) = 0) : IsNilpotent x := by
  have h : IsNilpotent (LinearMap.mulLeft ℚ x) := by
    apply PadicSections.G.NilpotentOfTracePowersZero.isNilpotent_of_trace_pow_eq_zero₄
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [LinearMap.pow_mulLeft, pow_succ']
    exact hx _
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  have := congrArg (fun g : Module.End ℚ A => g 1) hN
  simpa [LinearMap.pow_mulLeft] using this

lemma eq_zero_of_selfAdjoint_of_pow_eq_zero (σ : A → A) (hσmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hpos : ∀ x, σ x * x = 0 → x = 0) :
    ∀ N : ℕ, ∀ b : A, σ b = b → b ^ N = 0 → b = 0 := by
  have hpow : ∀ b : A, σ b = b → ∀ m : ℕ, σ (b ^ (m + 1)) = b ^ (m + 1) := by
    intro b hb m
    induction m with
    | zero => simpa using hb
    | succ m ih =>
      calc σ (b ^ (m + 1 + 1)) = σ (b ^ (m + 1) * b) := by rw [pow_succ]
        _ = b * b ^ (m + 1) := by rw [hσmul, ih, hb]
        _ = b ^ (m + 1 + 1) := (pow_succ' b (m + 1)).symm
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro b hb hN
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · interval_cases N
      · have : (1 : A) = 0 := by simpa using hN
        exact (mul_one b).symm.trans (by rw [this, mul_zero])
      · simpa using hN
    · obtain ⟨m, hm⟩ : ∃ m, N ≤ 2 * (m + 1) ∧ m + 1 < N := ⟨(N - 1) / 2, by omega, by omega⟩
      have hc : b ^ (m + 1) = 0 := by
        apply hpos
        rw [hpow b hb m, ← pow_add]
        exact pow_eq_zero_of_le (by omega) hN
      exact ih (m + 1) hm.2 b hb hc

theorem eq_zero_of_regularTrace_mul_eq_zero (σ : A → A) (hσmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hσσ : ∀ x, σ (σ x) = x) (hpos : ∀ x, σ x * x = 0 → x = 0) (x : A)
    (hx' : ∀ y, regularTrace₂ (x * y) = 0) : x = 0 := by
  have hb : ∀ y, regularTrace₂ (σ x * x * y) = 0 := by
    intro y
    rw [mul_assoc, regularTrace₂_comm, mul_assoc]
    exact hx' _
  obtain ⟨N, hN⟩ := isNilpotent_of_regularTrace_mul_eq_zero _ hb
  have hsa : σ (σ x * x) = σ x * x := by rw [hσmul, hσσ]
  exact hpos x (eq_zero_of_selfAdjoint_of_pow_eq_zero σ hσmul hpos N _ hsa hN)


theorem regularTraceForm_nondegenerate (σ : A → A) (hσmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hσσ : ∀ x, σ (σ x) = x) (hpos : ∀ x, σ x * x = 0 → x = 0) :
    (regularTraceForm₂ (A := A)).Nondegenerate := by
  have key : ∀ x : A, (∀ y, regularTrace₂ (x * y) = 0) → x = 0 := by
    intro x hx'
    exact eq_zero_of_regularTrace_mul_eq_zero σ hσmul hσσ hpos x hx'
  refine ⟨fun x hx => key x fun y => hx y, fun y hy => key y fun x => ?_⟩
  rw [regularTrace₂_comm]
  exact hy x

end PadicSections.G.RegularTraceForm
