/-
  WAVE2 — Classical heart (Rungs 1–4) on the Fin-3 FinL1World toy.

  Freeze toy: w = (4,1,3), W_tot = 8, p = (1/2,1/8,3/8).
  Mathlib-free. AuthorityEffect: None.
  No ℂ, no phase, no unitary — basement only.
-/

namespace Wave2

/-! ## FinL1World (Fin 3 instance) -/

/-- Residual weights of the freeze Fin-3 toy. -/
def w : Fin 3 → Nat
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3

/-- Total mass. -/
def Wtot : Nat := 8

theorem w_sum : w 0 + w 1 + w 2 = Wtot := by
  decide

theorem w_pos : ∀ e : Fin 3, 0 < w e := by
  decide

/-! ## Rung 1 — probability as ℓ¹ normalization -/

/-- Probability numerator (same as weight); denominator is `Wtot`. -/
def p_num (e : Fin 3) : Nat := w e

theorem p_nums_sum : p_num 0 + p_num 1 + p_num 2 = Wtot :=
  w_sum

/-- **Rung 1 / T01.** Probabilities are the normalized weights (as fractions
`w e / Wtot`). -/
theorem rung1_probability_normalization :
    (p_num 0, p_num 1, p_num 2, Wtot) = (4, 1, 3, 8) := by
  decide

/-- **Rung 1 (Born-square redundancy, abstract).** If nonnegative integer
amplitudes square to the weights, then normalizing squares recovers the same
numerators as normalizing weights. No phase, no ℂ.

(For the toy, integer square roots exist for 4 and 1 but not 3; the theorem is
the general identity used by the freeze's optional real-nonneg encoding.) -/
theorem born_square_redundant
    (c : Fin 3 → Nat) (h : ∀ e, c e * c e = w e) :
    (fun e => c e * c e) = w := by
  funext e
  exact h e

theorem born_square_sums_to_Wtot
    (c : Fin 3 → Nat) (h : ∀ e, c e * c e = w e) :
    c 0 * c 0 + c 1 * c 1 + c 2 * c 2 = Wtot := by
  calc
    c 0 * c 0 + c 1 * c 1 + c 2 * c 2
        = w 0 + w 1 + w 2 := by rw [h 0, h 1, h 2]
    _ = Wtot := w_sum

/-! ## Rung 2 — diagonal classical shadow -/

/-- Diagonal density shadow: `ρ e e' = w e` if `e = e'`, else 0.
Scaled by integer mass (not yet divided by Wtot); classical shadow shape. -/
def rho (e e' : Fin 3) : Nat := if e = e' then w e else 0

theorem rho_diag (e : Fin 3) : rho e e = w e := by
  simp [rho]

theorem rho_off (e e' : Fin 3) (h : e ≠ e') : rho e e' = 0 := by
  simp [rho, h]

/-- Trace of the unnormalized diagonal mass equals total weight. -/
theorem rho_trace_mass : rho 0 0 + rho 1 1 + rho 2 2 = Wtot := by
  decide

/-- **Rung 2 / T02–T03.** After dividing by Wtot, trace is 1 in the sense
`trace_mass / Wtot = 1`. Purity numerator: `∑_e w(e)² = 26`, denominator `W² = 64`,
and `26/64 = 13/32`. -/
theorem purity_num : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 26 := by
  decide

theorem purity_den : Wtot * Wtot = 64 := by
  decide

theorem purity_reduce : 26 * 32 = 13 * 64 := by
  decide

/-- Purity equals 13/32 as cross-multiplication identity. -/
theorem rung2_purity_ratio : 26 * 32 = 13 * (Wtot * Wtot) := by
  decide

/-! ## Rung 3 — column-stochastic population kernel (scale 4) -/

/-- Toy kernel “leak toward 0”, scaled so each column sums to 4:
```
K(:,0)=(4,0,0), K(:,1)=(2,2,0), K(:,2)=(1,0,3)
```
Population shadow only — not a Hilbert CPTP map. -/
def K : Fin 3 → Fin 3 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 4
  | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 3

def Kscale : Nat := 4

theorem K_col0 : K 0 0 + K 1 0 + K 2 0 = Kscale := by
  decide

theorem K_col1 : K 0 1 + K 1 1 + K 2 1 = Kscale := by
  decide

theorem K_col2 : K 0 2 + K 1 2 + K 2 2 = Kscale := by
  decide

/-- **Rung 3 / T04.** Every column is stochastic at scale `Kscale`. -/
theorem rung3_column_stochastic : ∀ j : Fin 3,
    K 0 j + K 1 j + K 2 j = Kscale := by
  decide

/-! ## Rung 4 — path-sum / Chapman–Kolmogorov (matrix power) -/

/-- Matrix product of 3×3 Nat matrices. -/
def matMul (A B : Fin 3 → Fin 3 → Nat) (i k : Fin 3) : Nat :=
  A i 0 * B 0 k + A i 1 * B 1 k + A i 2 * B 2 k

/-- Identity matrix. -/
def I3 (i j : Fin 3) : Nat := if i = j then 1 else 0

/-- Matrix power (path-sum of length n); right-multiply recursion. -/
def matPow (A : Fin 3 → Fin 3 → Nat) : Nat → (Fin 3 → Fin 3 → Nat)
  | 0 => I3
  | n + 1 => matMul (matPow A n) A

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

theorem matMul_I3_left (A : Fin 3 → Fin 3 → Nat) (i k : Fin 3) :
    matMul I3 A i k = A i k := by
  rcases fin3_cases i with hi | hi | hi <;> subst hi <;> simp [matMul, I3]

theorem matMul_I3_right (A : Fin 3 → Fin 3 → Nat) (i k : Fin 3) :
    matMul A I3 i k = A i k := by
  rcases fin3_cases k with hk | hk | hk <;> subst hk <;> simp [matMul, I3]

/-- Associativity of 3×3 Nat matrix multiplication (path-sum regrouping). -/
theorem matMul_assoc (A B C : Fin 3 → Fin 3 → Nat) (i l : Fin 3) :
    matMul (matMul A B) C i l = matMul A (matMul B C) i l := by
  simp only [matMul, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm,
    Nat.mul_left_comm, Nat.mul_comm]

/-- **Rung 4 / T05 (Chapman–Kolmogorov).** `A^{m+n} = A^m A^n`.

Induct on `n` (right factor): with `matPow` defined by right-multiply,
`A^{m+(n+1)} = A^{m+n}·A = (A^m·A^n)·A = A^m·(A^n·A) = A^m·A^{n+1}`. -/
theorem chapman_kolmogorov (A : Fin 3 → Fin 3 → Nat) (m n : Nat) (i k : Fin 3) :
    matPow A (m + n) i k = matMul (matPow A m) (matPow A n) i k := by
  induction n generalizing i k with
  | zero =>
    simp only [Nat.add_zero, matPow]
    exact (matMul_I3_right (matPow A m) i k).symm
  | succ n ih =>
    have hrewrite : m + (n + 1) = (m + n) + 1 := by
      simp [Nat.add_assoc]
    have ih_fun :
        matPow A (m + n) = fun x y => matMul (matPow A m) (matPow A n) x y := by
      funext x y; exact ih x y
    calc
      matPow A (m + (n + 1)) i k
          = matPow A ((m + n) + 1) i k := by rw [hrewrite]
      _ = matMul (matPow A (m + n)) A i k := by rfl
      _ = matMul (fun x y => matMul (matPow A m) (matPow A n) x y) A i k := by
            rw [ih_fun]
      _ = matMul (matMul (matPow A m) (matPow A n)) A i k := by rfl
      _ = matMul (matPow A m) (matMul (matPow A n) A) i k :=
            matMul_assoc (matPow A m) (matPow A n) A i k
      _ = matMul (matPow A m) (matPow A (n + 1)) i k := by rfl

theorem matPow_one (A : Fin 3 → Fin 3 → Nat) (i k : Fin 3) :
    matPow A 1 i k = A i k := by
  change matMul (matPow A 0) A i k = A i k
  simp only [matPow]
  exact matMul_I3_left A i k

/-- Path-sum of length 1 is the kernel itself. -/
theorem rung4_pathsum_len1 : matPow K 1 = K := by
  funext i k
  exact matPow_one K i k

/-! ## Exhaustiveness (T01–T05 only) -/

/-- **Wave-2 exhaustiveness checklist.** The classical recovery targets T01–T05
are discharged by the rungs above; T06+ (phase, interference, imports) are
**out of scope** and not claimed. -/
theorem classical_targets_T01_T05 :
    (p_num 0 + p_num 1 + p_num 2 = Wtot) ∧
    (rho 0 0 + rho 1 1 + rho 2 2 = Wtot) ∧
    (∀ j, K 0 j + K 1 j + K 2 j = Kscale) ∧
    (∀ A m n i k,
      matPow A (m + n) i k = matMul (matPow A m) (matPow A n) i k) := by
  refine ⟨p_nums_sum, rho_trace_mass, rung3_column_stochastic, ?_⟩
  intro A m n i k
  exact chapman_kolmogorov A m n i k

/-- Fence: Wave 2 does not assert phase fiber or interference theorems. -/
def wave2_does_not_claim_rung5_or_6 : True := True.intro

end Wave2
