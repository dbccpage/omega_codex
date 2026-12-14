import GameApi
import Game.MPS

/-! Facts about the operators, handed to the player. -/

/-- `X_sq : X * X = 1`. Flipping a bit twice does nothing. -/
TheoremDoc QI.X_sq as "X_sq" in "Pauli"

/-- `Z_sq : Z * Z = 1`. -/
TheoremDoc QI.Z_sq as "Z_sq" in "Pauli"

/-- `X_mul_Z : X * Z = -(Z * X)`. The operators `X` and `Z` anticommute. -/
TheoremDoc QI.X_mul_Z as "X_mul_Z" in "Pauli"

/-- `Y_def : Y = I • (X * Z)`. The definition of `Y`. -/
TheoremDoc QI.Y_def as "Y_def" in "Pauli"

/-- `H_def : H = c • (X + Z)`. The definition of the Hadamard operator. -/
TheoremDoc QI.H_def as "H_def" in "Pauli"

/-- `c_norm : c * c * 2 = 1`. The normalisation of `c = 1/√2`. -/
TheoremDoc QI.c_norm as "c_norm" in "Pauli"

/-! Results the player proves. -/

/-- `Z_X_Z : Z * X * Z = -X`. Conjugating `X` by `Z` flips its sign. -/
TheoremDoc QI.Z_X_Z as "Z_X_Z" in "Pauli"

/-- `X_mul_Y : X * Y = I • Z`. -/
TheoremDoc QI.X_mul_Y as "X_mul_Y" in "Pauli"

/-- `Y_sq : Y * Y = 1`. -/
TheoremDoc QI.Y_sq as "Y_sq" in "Pauli"

/-- `X_add_Z_sq : (X + Z) * (X + Z) = (2 : ℂ) • 1`. -/
TheoremDoc QI.X_add_Z_sq as "X_add_Z_sq" in "Pauli"

/-- `H_sq : H * H = 1`. -/
TheoremDoc QI.H_sq as "H_sq" in "Pauli"

/-- `H_X_H : H * X * H = Z`. The Hadamard operator exchanges `X` and `Z`. -/
TheoremDoc QI.H_X_H as "H_X_H" in "Pauli"

/-! General rules of algebra. -/

/-- `one_mul : 1 * A = A`. -/
TheoremDoc QI.one_mul as "one_mul" in "Algebra"

/-- `mul_one : A * 1 = A`. -/
TheoremDoc QI.mul_one as "mul_one" in "Algebra"

/--
`mul_assoc : A * B * C = A * (B * C)`.

Lean reads `A * B * C` as `(A * B) * C`. Use `rw [mul_assoc]` to move the brackets to the
right and `rw [← mul_assoc]` to move them to the left.
-/
TheoremDoc QI.mul_assoc as "mul_assoc" in "Algebra"

/-- `mul_neg : A * -B = -(A * B)`. A minus sign leaves the right factor. -/
TheoremDoc QI.mul_neg as "mul_neg" in "Algebra"

/-- `neg_mul : -A * B = -(A * B)`. A minus sign leaves the left factor. -/
TheoremDoc QI.neg_mul as "neg_mul" in "Algebra"

/-- `neg_neg : - -A = A`. -/
TheoremDoc QI.neg_neg as "neg_neg" in "Algebra"

/-- `mul_add : A * (B + C) = A * B + A * C`. -/
TheoremDoc QI.mul_add as "mul_add" in "Algebra"

/-- `add_mul : (A + B) * C = A * C + B * C`. -/
TheoremDoc QI.add_mul as "add_mul" in "Algebra"

/-- `add_comm : A + B = B + A`. -/
TheoremDoc QI.add_comm as "add_comm" in "Algebra"

/-! Rules for numbers multiplying operators. The dot `•` is typed `\smul`. -/

/-- `mul_smul_comm : A * (z • B) = z • (A * B)`. A number leaves the right factor. -/
TheoremDoc QI.mul_smul_comm as "mul_smul_comm" in "Scalars"

/-- `smul_mul_assoc : (z • A) * B = z • (A * B)`. A number leaves the left factor. -/
TheoremDoc QI.smul_mul_assoc as "smul_mul_assoc" in "Scalars"

/-- `smul_mul_smul_comm : (z • A) * (w • B) = (z * w) • (A * B)`. -/
TheoremDoc QI.smul_mul_smul_comm as "smul_mul_smul_comm" in "Scalars"

/-- `smul_smul : z • w • A = (z * w) • A`. -/
TheoremDoc QI.smul_smul as "smul_smul" in "Scalars"

/-- `one_smul : (1 : ℂ) • A = A`. -/
TheoremDoc QI.one_smul as "one_smul" in "Scalars"

/-- `neg_smul : -z • A = -(z • A)`. -/
TheoremDoc QI.neg_smul as "neg_smul" in "Scalars"

/-- `smul_neg : z • -A = -(z • A)`. -/
TheoremDoc QI.smul_neg as "smul_neg" in "Scalars"

/-- `I_mul_I : I * I = -1`. -/
TheoremDoc QI.I_mul_I as "I_mul_I" in "Scalars"

/-! Two-Qubit World: operators. -/

/-- `kron_mul : (A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D)`. The mixed-product rule. -/
TheoremDoc QI.kron_mul as "kron_mul" in "Tensor product"

/-- `one_kron_one : 1 ⊗ 1 = 1`. -/
TheoremDoc QI.one_kron_one as "one_kron_one" in "Tensor product"

/-- `neg_kron : (-A) ⊗ B = -(A ⊗ B)`. -/
TheoremDoc QI.neg_kron as "neg_kron" in "Tensor product"

/-- `kron_neg : A ⊗ (-B) = -(A ⊗ B)`. -/
TheoremDoc QI.kron_neg as "kron_neg" in "Tensor product"

/-- `trace_kron : trace (A ⊗ B) = trace A * trace B`. -/
TheoremDoc QI.trace_kron as "trace_kron" in "Tensor product"

/-- `adjoint_kron : (A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`. -/
TheoremDoc QI.adjoint_kron as "adjoint_kron" in "Tensor product"

/-- `kron_sq`: if `A * A = 1` and `B * B = 1` then `(A ⊗ B) * (A ⊗ B) = 1`. -/
TheoremDoc QI.kron_sq as "kron_sq" in "Tensor product"

/-- `kron_anti_anti`: if `A * B = -(B * A)` and `C * D = -(D * C)` then `(A ⊗ C) * (B ⊗ D) = (B ⊗ D) * (A ⊗ C)`. -/
TheoremDoc QI.kron_anti_anti as "kron_anti_anti" in "Tensor product"

/-- `trace_kron_mul : trace ((A ⊗ B) * (C ⊗ D)) = trace (A * C) * trace (B * D)`. -/
TheoremDoc QI.trace_kron_mul as "trace_kron_mul" in "Tensor product"

/-- `XX_comm_ZZ : (X ⊗ X) * (Z ⊗ Z) = (Z ⊗ Z) * (X ⊗ X)`. -/
TheoremDoc QI.XX_comm_ZZ as "XX_comm_ZZ" in "Tensor product"

/-- `kron_unitary`: if `Uᴴ * U = 1 ∧ U * Uᴴ = 1` and `Vᴴ * V = 1 ∧ V * Vᴴ = 1` then `(U ⊗ V)ᴴ * (U ⊗ V) = 1 ∧ (U ⊗ V) * (U ⊗ V)ᴴ = 1`. -/
TheoremDoc QI.kron_unitary as "kron_unitary" in "Tensor product"

/-! Two-Qubit World: states. -/

/-- `X_ket0 : X *ᵥ ket0 = ket1`. -/
TheoremDoc QI.X_ket0 as "X_ket0" in "States"

/-- `X_ket1 : X *ᵥ ket1 = ket0`. -/
TheoremDoc QI.X_ket1 as "X_ket1" in "States"

/-- `Z_ket0 : Z *ᵥ ket0 = ket0`. -/
TheoremDoc QI.Z_ket0 as "Z_ket0" in "States"

/-- `Z_ket1 : Z *ᵥ ket1 = -ket1`. -/
TheoremDoc QI.Z_ket1 as "Z_ket1" in "States"

/-- `kron_mulVec : (A ⊗ B) *ᵥ (u ⊗ᵥ v) = (A *ᵥ u) ⊗ᵥ (B *ᵥ v)`. -/
TheoremDoc QI.kron_mulVec as "kron_mulVec" in "States"

/-- `neg_kprod : (-u) ⊗ᵥ v = -(u ⊗ᵥ v)`. -/
TheoremDoc QI.neg_kprod as "neg_kprod" in "States"

/-- `kprod_neg : u ⊗ᵥ (-v) = -(u ⊗ᵥ v)`. -/
TheoremDoc QI.kprod_neg as "kprod_neg" in "States"

/-- `Phi_def : Phi = c • (ket0 ⊗ᵥ ket0 + ket1 ⊗ᵥ ket1)`. The definition of the Bell state. -/
TheoremDoc QI.Phi_def as "Phi_def" in "States"

/-- `mulVec_smul : A *ᵥ (z • u) = z • (A *ᵥ u)`. -/
TheoremDoc QI.mulVec_smul as "mulVec_smul" in "States"

/-- `mulVec_add : A *ᵥ (u + v) = A *ᵥ u + A *ᵥ v`. -/
TheoremDoc QI.mulVec_add as "mulVec_add" in "States"

/-- `XX_Phi : (X ⊗ X) *ᵥ Phi = Phi`. -/
TheoremDoc QI.XX_Phi as "XX_Phi" in "States"

/-! Rules of addition used for cancelling terms. -/

/-- `add_assoc : A + B + C = A + (B + C)`. Lean reads `A + B + C` as `(A + B) + C`. -/
TheoremDoc QI.add_assoc as "add_assoc" in "Algebra"

/-- `add_neg_cancel_left : A + (-A + B) = B`. -/
TheoremDoc QI.add_neg_cancel_left as "add_neg_cancel_left" in "Algebra"

/-- `neg_add_cancel_left : -A + (A + B) = B`. -/
TheoremDoc QI.neg_add_cancel_left as "neg_add_cancel_left" in "Algebra"

/-- `two_smul : (2 : ℂ) • A = A + A`. -/
TheoremDoc QI.two_smul as "two_smul" in "Scalars"

/-! Matrix Product State World. -/

/-- `wprod_nil : wprod A [] = 1`. The word product of the empty chain. -/
TheoremDoc QI.wprod_nil as "wprod_nil" in "MPS"

/-- `wprod_cons : wprod A (s :: w) = A s * wprod A w`. -/
TheoremDoc QI.wprod_cons as "wprod_cons" in "MPS"

/-- `wprod_append : wprod A (u ++ v) = wprod A u * wprod A v`. -/
TheoremDoc QI.wprod_append as "wprod_append" in "MPS"

/-- `amp_def : amp A w = trace (wprod A w)`. The amplitude on a ring. -/
TheoremDoc QI.amp_def as "amp_def" in "MPS"

/-- `amp_rotate : amp A (s :: w) = amp A (w ++ [s])`. Translation invariance. -/
TheoremDoc QI.amp_rotate as "amp_rotate" in "MPS"

/-- `gauge_wprod`: if `T * T' = 1`, `T' * T = 1` and `B s = T * A s * T'` for all `s`, then `wprod B w = T * wprod A w * T'`. -/
TheoremDoc QI.gauge_wprod as "gauge_wprod" in "MPS"

/-- `gauge_amp`: under the assumptions of `gauge_wprod`, `amp B w = amp A w`. -/
TheoremDoc QI.gauge_amp as "gauge_amp" in "MPS"

/-- `ghz_zero : ghz 0 = P0`. -/
TheoremDoc QI.ghz_zero as "ghz_zero" in "MPS"

/-- `ghz_one : ghz 1 = P1`. -/
TheoremDoc QI.ghz_one as "ghz_one" in "MPS"

/-- `wprod_idem`: if `A s * A s = A s` then `wprod A (List.replicate (n + 1) s) = A s`. -/
TheoremDoc QI.wprod_idem as "wprod_idem" in "MPS"

/-- `ghz_amp : amp ghz (List.replicate (n + 1) 0) = 1 ∧ amp ghz (0 :: 1 :: w) = 0`. -/
TheoremDoc QI.ghz_amp as "ghz_amp" in "MPS"


/-- `canonical`: if `∑ s, (A s)ᴴ * A s = 1` then `trace (∑ s, A s * X * (A s)ᴴ) = trace X`. -/
TheoremDoc QI.canonical as "canonical" in "MPS"

/-- `prob_def : prob A w = amp A w * conj (amp A w)`. -/
TheoremDoc QI.prob_def as "prob_def" in "MPS"

/-- `dbl_def : dbl A w = wprod A w ⊗ conj (wprod A w)`. -/
TheoremDoc QI.dbl_def as "dbl_def" in "MPS"

/-- `prob_eq : prob A w = trace (dbl A w)`. -/
TheoremDoc QI.prob_eq as "prob_eq" in "MPS"

/-- `dbl_cons : dbl A (s :: w) = (A s ⊗ conj (A s)) * dbl A w`. -/
TheoremDoc QI.dbl_cons as "dbl_cons" in "MPS"

/-- `E_def : E A = ∑ s, A s ⊗ conj (A s)`. The transfer matrix. -/
TheoremDoc QI.E_def as "E_def" in "MPS"

/-- `dbl_sum : wsum n (dbl A) = E A ^ n`. -/
TheoremDoc QI.dbl_sum as "dbl_sum" in "MPS"

/-- `norm_sq : wsum n (prob A) = trace (E A ^ n)`. The squared norm on a ring of `n` sites. -/
TheoremDoc QI.norm_sq as "norm_sq" in "MPS"

/-- `List.nil_append : [] ++ v = v`. -/
TheoremDoc List.nil_append as "List.nil_append" in "Lists"

/-- `List.cons_append : (s :: u) ++ v = s :: (u ++ v)`. -/
TheoremDoc List.cons_append as "List.cons_append" in "Lists"

/-- `List.replicate_zero : List.replicate 0 s = []`. -/
TheoremDoc List.replicate_zero as "List.replicate_zero" in "Lists"

/-- `List.replicate_succ : List.replicate (n + 1) s = s :: List.replicate n s`. -/
TheoremDoc List.replicate_succ as "List.replicate_succ" in "Lists"

/-- `trace_mul_comm : trace (A * B) = trace (B * A)`. The trace is cyclic. -/
TheoremDoc QI.trace_mul_comm as "trace_mul_comm" in "Tensor product"

/-- `trace_zero : trace 0 = 0`. -/
TheoremDoc QI.trace_zero as "trace_zero" in "Tensor product"

/-- `trace_conj : trace (conj A) = conj (trace A)`. -/
TheoremDoc QI.trace_conj as "trace_conj" in "Tensor product"

/-- `conj_mul : conj (A * B) = conj A * conj B`. Entrywise conjugation keeps the order of the factors. -/
TheoremDoc QI.conj_mul as "conj_mul" in "Tensor product"

/-- `conj_one : conj 1 = 1`. -/
TheoremDoc QI.conj_one as "conj_one" in "Tensor product"

/-- `P0_sq : P0 * P0 = P0`. -/
TheoremDoc QI.P0_sq as "P0_sq" in "Pauli"

/-- `P1_sq : P1 * P1 = P1`. -/
TheoremDoc QI.P1_sq as "P1_sq" in "Pauli"

/-- `P0_mul_P1 : P0 * P1 = 0`. -/
TheoremDoc QI.P0_mul_P1 as "P0_mul_P1" in "Pauli"

/-- `P1_mul_P0 : P1 * P0 = 0`. -/
TheoremDoc QI.P1_mul_P0 as "P1_mul_P0" in "Pauli"

/-- `trace_P0 : trace P0 = 1`. -/
TheoremDoc QI.trace_P0 as "trace_P0" in "Pauli"

/-- `trace_P1 : trace P1 = 1`. -/
TheoremDoc QI.trace_P1 as "trace_P1" in "Pauli"

/-- `zero_mul : 0 * A = 0`. -/
TheoremDoc QI.zero_mul as "zero_mul" in "Algebra"

/-- `mul_zero : A * 0 = 0`. -/
TheoremDoc QI.mul_zero as "mul_zero" in "Algebra"

/-- `pow_zero : A ^ 0 = 1`. -/
TheoremDoc QI.pow_zero as "pow_zero" in "Algebra"

/-- `pow_succ' : A ^ (n + 1) = A * A ^ n`. -/
TheoremDoc QI.pow_succ' as "pow_succ'" in "Algebra"

/-- `trace_finSum : trace (∑ s, f s) = ∑ s, trace (f s)`. -/
TheoremDoc QI.trace_finSum as "trace_finSum" in "Sums"

/-- `finSum_mul : (∑ s, f s) * B = ∑ s, f s * B`. -/
TheoremDoc QI.finSum_mul as "finSum_mul" in "Sums"

/-- `mul_finSum : B * (∑ s, f s) = ∑ s, B * f s`. -/
TheoremDoc QI.mul_finSum as "mul_finSum" in "Sums"

/-- `finSum_congr h : (∑ s, f s) = ∑ s, g s`, where `h : ∀ s, f s = g s`. Rewrites every term of a sum. -/
TheoremDoc QI.finSum_congr as "finSum_congr" in "Sums"

/-- `wsum_zero : wsum 0 f = f []`. The empty chain has one configuration. -/
TheoremDoc QI.wsum_zero as "wsum_zero" in "Sums"

/-- `wsum_succ_mul h n : wsum (n + 1) f = (∑ s, g s) * wsum n f`, where `h : ∀ s w, f (s :: w) = g s * f w`. -/
TheoremDoc QI.wsum_succ_mul as "wsum_succ_mul" in "Sums"

/-- `trace_wsum : trace (wsum n f) = wsum n fun w => trace (f w)`. -/
TheoremDoc QI.trace_wsum as "trace_wsum" in "Sums"

/-- `wsum_congr h : wsum n f = wsum n g`, where `h : ∀ w, f w = g w`. -/
TheoremDoc QI.wsum_congr as "wsum_congr" in "Sums"

/-! Logic World and Induction World. -/

/-- `X_cancel`: if `X * A = X * B` then `A = B`. -/
TheoremDoc QI.X_cancel as "X_cancel" in "Pauli"

/-- `comm_sq : A * B = B * A → A * (B * B) = B * B * A`. -/
TheoremDoc QI.comm_sq as "comm_sq" in "Algebra"

/-- `comm_of_conj`: if `X * A * X = A` then `X * A = A * X`. -/
TheoremDoc QI.comm_of_conj as "comm_of_conj" in "Pauli"

/-- `H_swap : H * X * H = Z ∧ H * Z * H = X`. -/
TheoremDoc QI.H_swap as "H_swap" in "Pauli"

/-- `inv_mul`: if `A * A = 1 ∧ B * B = 1` then `B * A * (A * B) = 1 ∧ A * B * (B * A) = 1`. -/
TheoremDoc QI.inv_mul as "inv_mul" in "Algebra"

/-- `syndrome : S * F = -(F * S) → ∀ ψ, S *ᵥ ψ = ψ → S *ᵥ (F *ᵥ ψ) = -(F *ᵥ ψ)`. An anticommuting error flips the eigenvalue. -/
TheoremDoc QI.syndrome as "syndrome" in "States"

/-- `mulVec_mulVec : A *ᵥ (B *ᵥ ψ) = (A * B) *ᵥ ψ`. -/
TheoremDoc QI.mulVec_mulVec as "mulVec_mulVec" in "States"

/-- `one_mulVec : 1 *ᵥ ψ = ψ`. -/
TheoremDoc QI.one_mulVec as "one_mulVec" in "States"

/-- `neg_mulVec : (-A) *ᵥ ψ = -(A *ᵥ ψ)`. -/
TheoremDoc QI.neg_mulVec as "neg_mulVec" in "States"

/-- `pow_add : A ^ (m + n) = A ^ m * A ^ n`. -/
TheoremDoc QI.pow_add as "pow_add" in "Algebra"

/-- `sum_cyclic A B M : trace (∑ s, A s * M * B s) = trace ((∑ s, B s * A s) * M)`. -/
TheoremDoc QI.sum_cyclic as "sum_cyclic" in "Sums"

/-- `Nat.zero_add : 0 + n = n`, for natural numbers. -/
TheoremDoc Nat.zero_add as "Nat.zero_add" in "Lists"

/-- `succ_add : (m + 1) + n = (m + n) + 1`, for natural numbers. -/
TheoremDoc QI.succ_add as "succ_add" in "Lists"

/-! Quantum Circuit World. -/

/-- `CNOT_def : CNOT = P0 ⊗ 1 + P1 ⊗ X`. The first qubit is the control. -/
TheoremDoc QI.CNOT_def as "CNOT_def" in "Circuits"

/-- `CNOT_ket0 : CNOT *ᵥ (ket0 ⊗ᵥ v) = ket0 ⊗ᵥ v`. -/
TheoremDoc QI.CNOT_ket0 as "CNOT_ket0" in "Circuits"

/-- `CNOT_ket1 : CNOT *ᵥ (ket1 ⊗ᵥ v) = ket1 ⊗ᵥ (X *ᵥ v)`. -/
TheoremDoc QI.CNOT_ket1 as "CNOT_ket1" in "Circuits"

/-- `CNOT_sq : CNOT * CNOT = 1`. -/
TheoremDoc QI.CNOT_sq as "CNOT_sq" in "Circuits"

/-- `CNOT_X : CNOT * (X ⊗ 1) = (X ⊗ X) * CNOT`. -/
TheoremDoc QI.CNOT_X as "CNOT_X" in "Circuits"

/-- `bell_undo : (H ⊗ 1) * CNOT * (CNOT * (H ⊗ 1)) = 1 ∧ CNOT * (H ⊗ 1) * ((H ⊗ 1) * CNOT) = 1`. -/
TheoremDoc QI.bell_undo as "bell_undo" in "Circuits"

/-- `H_ket0 : H *ᵥ ket0 = c • (ket0 + ket1)`. -/
TheoremDoc QI.H_ket0 as "H_ket0" in "Circuits"

/-- `bell_prep : CNOT *ᵥ ((H ⊗ 1) *ᵥ (ket0 ⊗ᵥ ket0)) = Phi`. -/
TheoremDoc QI.bell_prep as "bell_prep" in "Circuits"

/-- `decode_X : (H ⊗ 1) * CNOT * (X ⊗ 1) * CNOT * (H ⊗ 1) = Z ⊗ X`. -/
TheoremDoc QI.decode_X as "decode_X" in "Circuits"

/-- `dense : ((H ⊗ 1) * CNOT) *ᵥ Phi = ket0 ⊗ᵥ ket0 ∧ ((H ⊗ 1) * CNOT) *ᵥ ((X ⊗ 1) *ᵥ Phi) = ket0 ⊗ᵥ ket1`. -/
TheoremDoc QI.dense as "dense" in "Circuits"

/-- `P0_ket0 : P0 *ᵥ ket0 = ket0`. -/
TheoremDoc QI.P0_ket0 as "P0_ket0" in "States"

/-- `P0_ket1 : P0 *ᵥ ket1 = 0`. -/
TheoremDoc QI.P0_ket1 as "P0_ket1" in "States"

/-- `P1_ket0 : P1 *ᵥ ket0 = 0`. -/
TheoremDoc QI.P1_ket0 as "P1_ket0" in "States"

/-- `P1_ket1 : P1 *ᵥ ket1 = ket1`. -/
TheoremDoc QI.P1_ket1 as "P1_ket1" in "States"

/-- `P0_add_P1 : P0 + P1 = 1`. -/
TheoremDoc QI.P0_add_P1 as "P0_add_P1" in "Pauli"

/-- `X_mul_P0 : X * P0 = P1 * X`. -/
TheoremDoc QI.X_mul_P0 as "X_mul_P0" in "Pauli"

/-- `X_mul_P1 : X * P1 = P0 * X`. -/
TheoremDoc QI.X_mul_P1 as "X_mul_P1" in "Pauli"

/-- `Z_mul_P0 : Z * P0 = P0`. -/
TheoremDoc QI.Z_mul_P0 as "Z_mul_P0" in "Pauli"

/-- `Z_mul_P1 : Z * P1 = -P1`. -/
TheoremDoc QI.Z_mul_P1 as "Z_mul_P1" in "Pauli"

/-- `add_mulVec : (A + B) *ᵥ ψ = A *ᵥ ψ + B *ᵥ ψ`. -/
TheoremDoc QI.add_mulVec as "add_mulVec" in "States"

/-- `smul_mulVec : (z • A) *ᵥ ψ = z • (A *ᵥ ψ)`. -/
TheoremDoc QI.smul_mulVec as "smul_mulVec" in "States"

/-- `zero_kprod : 0 ⊗ᵥ v = 0`. -/
TheoremDoc QI.zero_kprod as "zero_kprod" in "States"

/-- `kprod_zero : u ⊗ᵥ 0 = 0`. -/
TheoremDoc QI.kprod_zero as "kprod_zero" in "States"

/-- `add_kprod : (u + u') ⊗ᵥ v = u ⊗ᵥ v + u' ⊗ᵥ v`. -/
TheoremDoc QI.add_kprod as "add_kprod" in "States"

/-- `kprod_add : u ⊗ᵥ (v + v') = u ⊗ᵥ v + u ⊗ᵥ v'`. -/
TheoremDoc QI.kprod_add as "kprod_add" in "States"

/-- `smul_kprod : (z • u) ⊗ᵥ v = z • (u ⊗ᵥ v)`. -/
TheoremDoc QI.smul_kprod as "smul_kprod" in "States"

/-- `kprod_smul : u ⊗ᵥ (z • v) = z • (u ⊗ᵥ v)`. -/
TheoremDoc QI.kprod_smul as "kprod_smul" in "States"

/-- `zero_kron : 0 ⊗ B = 0`. -/
TheoremDoc QI.zero_kron as "zero_kron" in "Tensor product"

/-- `kron_zero : A ⊗ 0 = 0`. -/
TheoremDoc QI.kron_zero as "kron_zero" in "Tensor product"

/-- `add_kron : (A + A') ⊗ B = A ⊗ B + A' ⊗ B`. -/
TheoremDoc QI.add_kron as "add_kron" in "Tensor product"

/-- `kron_add : A ⊗ (B + B') = A ⊗ B + A ⊗ B'`. -/
TheoremDoc QI.kron_add as "kron_add" in "Tensor product"

/-- `add_zero : A + 0 = A`. -/
TheoremDoc QI.add_zero as "add_zero" in "Algebra"

/-- `zero_add : 0 + A = A`. -/
TheoremDoc QI.zero_add as "zero_add" in "Algebra"

/-! Stabilizer Code World. -/

/-- `ZZI_comm_IZZ : (Z ⊗ Z ⊗ 1) * (1 ⊗ Z ⊗ Z) = (1 ⊗ Z ⊗ Z) * (Z ⊗ Z ⊗ 1)`. The two checks commute. -/
TheoremDoc QI.ZZI_comm_IZZ as "ZZI_comm_IZZ" in "Stabilizer codes"

/-- `code_states`: the check `Z ⊗ Z ⊗ 1` fixes `ket0 ⊗ᵥ ket0 ⊗ᵥ ket0` and `ket1 ⊗ᵥ ket1 ⊗ᵥ ket1`. -/
TheoremDoc QI.code_states as "code_states" in "Stabilizer codes"

/-- `fixed_add`: if `S *ᵥ ψ = ψ` and `S *ᵥ φ = φ` then `S *ᵥ (a • ψ + b • φ) = a • ψ + b • φ`. -/
TheoremDoc QI.fixed_add as "fixed_add" in "Stabilizer codes"

/-- `ZZI_anti_X1 : (Z ⊗ Z ⊗ 1) * (X ⊗ 1 ⊗ 1) = -((X ⊗ 1 ⊗ 1) * (Z ⊗ Z ⊗ 1))`. -/
TheoremDoc QI.ZZI_anti_X1 as "ZZI_anti_X1" in "Stabilizer codes"

/-- `IZZ_comm_X1 : (1 ⊗ Z ⊗ Z) * (X ⊗ 1 ⊗ 1) = (X ⊗ 1 ⊗ 1) * (1 ⊗ Z ⊗ Z)`. -/
TheoremDoc QI.IZZ_comm_X1 as "IZZ_comm_X1" in "Stabilizer codes"

/-- `comm_fixed : S * F = F * S → ∀ ψ, S *ᵥ ψ = ψ → S *ᵥ (F *ᵥ ψ) = F *ᵥ ψ`. A commuting operator keeps a fixed state fixed. -/
TheoremDoc QI.comm_fixed as "comm_fixed" in "Stabilizer codes"

/-- `syndrome_X1`: on a state fixed by both checks, after `X ⊗ 1 ⊗ 1` the check `Z ⊗ Z ⊗ 1` gives `-1` and `1 ⊗ Z ⊗ Z` gives `+1`. -/
TheoremDoc QI.syndrome_X1 as "syndrome_X1" in "Stabilizer codes"

/-- `XXX_comm`: `X ⊗ X ⊗ X` commutes with `Z ⊗ Z ⊗ 1` and with `1 ⊗ Z ⊗ Z`. -/
TheoremDoc QI.XXX_comm as "XXX_comm" in "Stabilizer codes"

/-- `recover : (X ⊗ 1 ⊗ 1) *ᵥ ((X ⊗ 1 ⊗ 1) *ᵥ ψ) = ψ`. -/
TheoremDoc QI.recover as "recover" in "Stabilizer codes"

/-- `logicalX`: there is an operator that commutes with both checks and exchanges `|000⟩` and `|111⟩`. -/
TheoremDoc QI.logicalX as "logicalX" in "Stabilizer codes"

/-! Quantum Channel World. -/

/-- `trace_add : trace (A + B) = trace A + trace B`. -/
TheoremDoc QI.trace_add as "trace_add" in "Tensor product"

/-- `adjoint_one : 1ᴴ = 1`. -/
TheoremDoc QI.adjoint_one as "adjoint_one" in "Tensor product"

/-- `adjoint_add : (A + B)ᴴ = Aᴴ + Bᴴ`. -/
TheoremDoc QI.adjoint_add as "adjoint_add" in "Tensor product"

/-- `X_adjoint : Xᴴ = X`. -/
TheoremDoc QI.X_adjoint as "X_adjoint" in "Pauli"

/-- `P0_adjoint : P0ᴴ = P0`. -/
TheoremDoc QI.P0_adjoint as "P0_adjoint" in "Pauli"

/-- `P1_adjoint : P1ᴴ = P1`. -/
TheoremDoc QI.P1_adjoint as "P1_adjoint" in "Pauli"

/-- `trace_P0_X : trace (P0 * X) = 0`. -/
TheoremDoc QI.trace_P0_X as "trace_P0_X" in "Pauli"

/-- `trace_P1_X : trace (P1 * X) = 0`. -/
TheoremDoc QI.trace_P1_X as "trace_P1_X" in "Pauli"

/-- `zero_smul : (0 : ℂ) • A = 0`, for a matrix or a vector `A`. -/
TheoremDoc QI.zero_smul as "zero_smul" in "Algebra"

/-- `ptrace_kron : tr₂ (A ⊗ B) = trace B • A`. -/
TheoremDoc QI.ptrace_kron as "ptrace_kron" in "Channels"

/-- `ptrace_add : tr₂ (A + B) = tr₂ A + tr₂ B`. -/
TheoremDoc QI.ptrace_add as "ptrace_add" in "Channels"

/-- `ptrace_smul : tr₂ (z • A) = z • tr₂ A`. -/
TheoremDoc QI.ptrace_smul as "ptrace_smul" in "Channels"

/-- `dephase_def : dephase ρ = P0 * ρ * P0 + P1 * ρ * P1`. -/
TheoremDoc QI.dephase_def as "dephase_def" in "Channels"

/-- `unitary_trace`: if `Uᴴ * U = 1` then `trace (U * ρ * Uᴴ) = trace ρ`. -/
TheoremDoc QI.unitary_trace as "unitary_trace" in "Channels"

/-- `kraus_trace K L ρ h`: if `h : Kᴴ * K + Lᴴ * L = 1` then `trace (K * ρ * Kᴴ + L * ρ * Lᴴ) = trace ρ`. -/
TheoremDoc QI.kraus_trace as "kraus_trace" in "Channels"

/-- `dephase_kraus`: there exist `K`, `L` with `Kᴴ * K + Lᴴ * L = 1` and `K * ρ * Kᴴ + L * ρ * Lᴴ = dephase ρ` for all `ρ`. -/
TheoremDoc QI.dephase_kraus as "dephase_kraus" in "Channels"

/-- `dephase_trace : trace (dephase ρ) = trace ρ`. -/
TheoremDoc QI.dephase_trace as "dephase_trace" in "Channels"

/-- `dephase_acts : dephase X = 0 ∧ dephase P0 = P0`. -/
TheoremDoc QI.dephase_acts as "dephase_acts" in "Channels"

/-- `ptrace_prod`: if `trace σ = 1` then `tr₂ (ρ ⊗ σ) = ρ`. -/
TheoremDoc QI.ptrace_prod as "ptrace_prod" in "Channels"

/-- `CNOT_adjoint : CNOTᴴ = CNOT`. -/
TheoremDoc QI.CNOT_adjoint as "CNOT_adjoint" in "Channels"

/-- `CNOT_env : CNOT * (ρ ⊗ P0) = (P0 * ρ) ⊗ P0 + (P1 * ρ) ⊗ (P1 * X)`. -/
TheoremDoc QI.CNOT_env as "CNOT_env" in "Channels"

/-- `joint`: `CNOT * (ρ ⊗ P0) * CNOT` written as four tensor products, in the order 00, 01, 10, 11. -/
TheoremDoc QI.joint as "joint" in "Channels"

/-- `dilation`: there is a pure state `σ` of the environment with `tr₂ (CNOT * (ρ ⊗ σ) * CNOTᴴ) = dephase ρ` for all `ρ`. -/
TheoremDoc QI.dilation as "dilation" in "Channels"

/-! Registers of many qubits, and further facts about the Bell state. -/

/-- `slide_X : (X ⊗ 1) *ᵥ Phi = (1 ⊗ X) *ᵥ Phi`. -/
TheoremDoc QI.slide_X as "slide_X" in "States"

/-- `smul_kron : (z • A) ⊗ B = z • (A ⊗ B)`. -/
TheoremDoc QI.smul_kron as "smul_kron" in "Tensor product"

/-- `kron_smul : A ⊗ (z • B) = z • (A ⊗ B)`. -/
TheoremDoc QI.kron_smul as "kron_smul" in "Tensor product"

/-- `tpow_zero : tpow A 0 = A`. -/
TheoremDoc QI.tpow_zero as "tpow_zero" in "Registers"

/-- `tpow_succ : tpow A (n + 1) = tpow A n ⊗ A`. -/
TheoremDoc QI.tpow_succ as "tpow_succ" in "Registers"

/-- `kpow_zero : kpow v 0 = v`. -/
TheoremDoc QI.kpow_zero as "kpow_zero" in "Registers"

/-- `kpow_succ : kpow v (n + 1) = kpow v n ⊗ᵥ v`. -/
TheoremDoc QI.kpow_succ as "kpow_succ" in "Registers"

/-- `ghzState_def : ghzState n = c • (kpow ket0 n + kpow ket1 n)`. -/
TheoremDoc QI.ghzState_def as "ghzState_def" in "Registers"

/-- `tpow_mul : tpow A n * tpow B n = tpow (A * B) n`. -/
TheoremDoc QI.tpow_mul as "tpow_mul" in "Registers"

/-- `tpow_sq`: if `A * A = 1` then `tpow A n * tpow A n = 1`. -/
TheoremDoc QI.tpow_sq as "tpow_sq" in "Registers"

/-- `tpow_mulVec : tpow A n *ᵥ kpow v n = kpow (A *ᵥ v) n`. -/
TheoremDoc QI.tpow_mulVec as "tpow_mulVec" in "Registers"

/-- `X_all_GHZ : tpow X n *ᵥ ghzState n = ghzState n`. -/
TheoremDoc QI.X_all_GHZ as "X_all_GHZ" in "Registers"

/-! Repetition Code World. -/

/-- `mulVec_neg : A *ᵥ (-v) = -(A *ᵥ v)`. -/
TheoremDoc QI.mulVec_neg as "mulVec_neg" in "States"

/-- `site_mul : site n i A * site n i B = site n i (A * B)`. -/
TheoremDoc QI.site_mul as "site_mul" in "Registers"

/-- `site_one : site n i 1 = 1`. -/
TheoremDoc QI.site_one as "site_one" in "Registers"

/-- `site_comm h : site n i A * site n j B = site n j B * site n i A`, where `h : i ≠ j`. -/
TheoremDoc QI.site_comm as "site_comm" in "Registers"

/-- `site_neg h : site n i (-A) = -site n i A`, where `h : i ≤ n`. -/
TheoremDoc QI.site_neg as "site_neg" in "Registers"

/-- `site_fix : A *ᵥ v = v → site n i A *ᵥ kpow v n = kpow v n`. -/
TheoremDoc QI.site_fix as "site_fix" in "Registers"

/-- `site_flip : i ≤ n → A *ᵥ v = -v → site n i A *ᵥ kpow v n = -kpow v n`. -/
TheoremDoc QI.site_flip as "site_flip" in "Registers"

/-- `tpow_anti_site hi h : tpow A n * site n i B = -(site n i B * tpow A n)`, where `hi : i ≤ n` and `h : A * B = -(B * A)`. -/
TheoremDoc QI.tpow_anti_site as "tpow_anti_site" in "Registers"

/-- `tpow_one : tpow 1 n = 1`. -/
TheoremDoc QI.tpow_one as "tpow_one" in "Registers"

/-- `site_sq : site n i X * site n i X = 1`. -/
TheoremDoc QI.site_sq as "site_sq" in "Registers"

/-- `far_comm h : site n i X * site n j Z = site n j Z * site n i X`, where `h : i ≠ j`. -/
TheoremDoc QI.far_comm as "far_comm" in "Registers"

/-- `same_anti h : site n i X * site n i Z = -(site n i Z * site n i X)`, where `h : i ≤ n`. -/
TheoremDoc QI.same_anti as "same_anti" in "Registers"

/-- `check_anti h`: a bit flip on qubit `i` anticommutes with the check on qubits `i` and `i + 1`, where `h : i + 1 ≤ n`. -/
TheoremDoc QI.check_anti as "check_anti" in "Registers"

/-- `Z_site_zeros : site n i Z *ᵥ kpow ket0 n = kpow ket0 n`. -/
TheoremDoc QI.Z_site_zeros as "Z_site_zeros" in "Registers"

/-- `Z_site_ones h : site n i Z *ᵥ kpow ket1 n = -kpow ket1 n`, where `h : i ≤ n`. -/
TheoremDoc QI.Z_site_ones as "Z_site_ones" in "Registers"

/-- `syndrome_n`: on a state fixed by the check on qubits `i` and `i + 1`, a bit flip on qubit `i` changes the outcome of that check to `-1`. -/
TheoremDoc QI.syndrome_n as "syndrome_n" in "Registers"

/-- `check_GHZ h`: the check on qubits `i` and `i + 1` leaves `ghzState n` unchanged, where `h : i + 1 ≤ n`. -/
TheoremDoc QI.check_GHZ as "check_GHZ" in "Registers"

/-- `X_all_comm_check h`: `tpow X n` commutes with the check on qubits `i` and `i + 1`, where `h : i + 1 ≤ n`. -/
TheoremDoc QI.X_all_comm_check as "X_all_comm_check" in "Registers"

/-- `logical_X_n`: the repetition code on `n + 1` qubits has a logical `X`. -/
TheoremDoc QI.logical_X_n as "logical_X_n" in "Registers"

/-! Measurement World. -/

/-- `two_mul : 2 * a = a + a`, for numbers. -/
TheoremDoc QI.two_mul as "two_mul" in "Algebra"

/-- `eq_zero_of_neg_eq : -x = x → x = 0`, for a number `x`. -/
TheoremDoc QI.eq_zero_of_neg_eq as "eq_zero_of_neg_eq" in "Algebra"

/-- `conj_c : conj c = c`. The number `c = 1/√2` is real. -/
TheoremDoc QI.conj_c as "conj_c" in "Algebra"

/-- `Z_adjoint : Zᴴ = Z`. -/
TheoremDoc QI.Z_adjoint as "Z_adjoint" in "Pauli"

/-- `inner_ket0_ket0 : ⟪ket0, ket0⟫ = 1`. -/
TheoremDoc QI.inner_ket0_ket0 as "inner_ket0_ket0" in "Inner product"

/-- `inner_ket1_ket1 : ⟪ket1, ket1⟫ = 1`. -/
TheoremDoc QI.inner_ket1_ket1 as "inner_ket1_ket1" in "Inner product"

/-- `inner_ket0_ket1 : ⟪ket0, ket1⟫ = 0`. -/
TheoremDoc QI.inner_ket0_ket1 as "inner_ket0_ket1" in "Inner product"

/-- `inner_ket1_ket0 : ⟪ket1, ket0⟫ = 0`. -/
TheoremDoc QI.inner_ket1_ket0 as "inner_ket1_ket0" in "Inner product"

/-- `inner_add_right : ⟪u, v + w⟫ = ⟪u, v⟫ + ⟪u, w⟫`. -/
TheoremDoc QI.inner_add_right as "inner_add_right" in "Inner product"

/-- `inner_add_left : ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫`. -/
TheoremDoc QI.inner_add_left as "inner_add_left" in "Inner product"

/-- `inner_smul_right : ⟪u, a • v⟫ = a * ⟪u, v⟫`. -/
TheoremDoc QI.inner_smul_right as "inner_smul_right" in "Inner product"

/-- `inner_smul_left : ⟪a • u, v⟫ = conj a * ⟪u, v⟫`. -/
TheoremDoc QI.inner_smul_left as "inner_smul_left" in "Inner product"

/-- `inner_neg_right : ⟪u, -v⟫ = -⟪u, v⟫`. -/
TheoremDoc QI.inner_neg_right as "inner_neg_right" in "Inner product"

/-- `inner_mulVec : ⟪u, A *ᵥ v⟫ = ⟪Aᴴ *ᵥ u, v⟫`. -/
TheoremDoc QI.inner_mulVec as "inner_mulVec" in "Inner product"

/-- `inner_mulVec_left : ⟪A *ᵥ u, v⟫ = ⟪u, Aᴴ *ᵥ v⟫`. -/
TheoremDoc QI.inner_mulVec_left as "inner_mulVec_left" in "Inner product"

/-- `inner_kprod : ⟪u ⊗ᵥ v, u' ⊗ᵥ v'⟫ = ⟪u, u'⟫ * ⟪v, v'⟫`. -/
TheoremDoc QI.inner_kprod as "inner_kprod" in "Inner product"

/-- `ketp_def : ketp = c • (ket0 + ket1)`. -/
TheoremDoc QI.ketp_def as "ketp_def" in "Inner product"

/-- `basis_orth : ⟪ket0, X *ᵥ ket0⟫ = 0`. -/
TheoremDoc QI.basis_orth as "basis_orth" in "Inner product"

/-- `unitary_inner`: if `Uᴴ * U = 1` then `⟪U *ᵥ u, U *ᵥ v⟫ = ⟪u, v⟫`. -/
TheoremDoc QI.unitary_inner as "unitary_inner" in "Inner product"

/-- `ketp_norm : ⟪ketp, ketp⟫ = 1`. -/
TheoremDoc QI.ketp_norm as "ketp_norm" in "Inner product"

/-- `super_norm`: if `⟪u, u⟫ = 1`, `⟪v, v⟫ = 1`, `⟪u, v⟫ = 0` and `⟪v, u⟫ = 0` then `⟪c • (u + v), c • (u + v)⟫ = 1`. -/
TheoremDoc QI.super_norm as "super_norm" in "Inner product"

/-- `born_half : ⟪ketp, P0 *ᵥ ketp⟫ = c * c`. -/
TheoremDoc QI.born_half as "born_half" in "Inner product"

/-- `two_outcomes`: if `P + Q = 1` then `(Pᴴ = P → P * P = P → ⟪P *ᵥ ψ, P *ᵥ ψ⟫ = ⟪ψ, P *ᵥ ψ⟫) ∧ ⟪ψ, P *ᵥ ψ⟫ + ⟪ψ, Q *ᵥ ψ⟫ = ⟪ψ, ψ⟫`. -/
TheoremDoc QI.two_outcomes as "two_outcomes" in "Inner product"

/-- `eigen_orth hS hψ hφ : ⟪ψ, φ⟫ = 0`, where `hS : Sᴴ = S`, `hψ : S *ᵥ ψ = ψ`, `hφ : S *ᵥ φ = -φ`. -/
TheoremDoc QI.eigen_orth as "eigen_orth" in "Inner product"

/-- `error_orth hS hSF hψ : ⟪ψ, F *ᵥ ψ⟫ = 0`, where `hS : Sᴴ = S`, `hSF : S * F = -(F * S)`, `hψ : S *ᵥ ψ = ψ`. -/
TheoremDoc QI.error_orth as "error_orth" in "Inner product"

/-- `Phi_norm : ⟪Phi, Phi⟫ = 1`. -/
TheoremDoc QI.Phi_norm as "Phi_norm" in "Inner product"

/-- `bell_correlation : ⟪Phi, (X ⊗ 1) *ᵥ Phi⟫ = 0 ∧ ⟪Phi, (X ⊗ X) *ᵥ Phi⟫ = 1`. -/
TheoremDoc QI.bell_correlation as "bell_correlation" in "Inner product"

/-- `one_ne_zero : 1 ≠ 0`. The numbers of the game are not all equal. -/
TheoremDoc QI.one_ne_zero as "one_ne_zero" in "Inequalities"

/-- `zero_ne_one : 0 ≠ 1`. -/
TheoremDoc QI.zero_ne_one as "zero_ne_one" in "Inequalities"

/-- `inner_zero_right : ⟪u, 0⟫ = 0`. -/
TheoremDoc QI.inner_zero_right as "inner_zero_right" in "Inequalities"

/-- `add_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a + b`. -/
TheoremDoc QI.add_nonneg as "add_nonneg" in "Inequalities"

/-- `mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b`. -/
TheoremDoc QI.mul_nonneg as "mul_nonneg" in "Inequalities"

/-- `le_add_of_nonneg_right : 0 ≤ b → a ≤ a + b`. -/
TheoremDoc QI.le_add_of_nonneg_right as "le_add_of_nonneg_right" in "Inequalities"

/-- `inner_conj_symm : conj ⟪u, v⟫ = ⟪v, u⟫`. -/
TheoremDoc QI.inner_conj_symm as "inner_conj_symm" in "Inequalities"

/-- `inner_self_nonneg : 0 ≤ ⟪u, u⟫`. -/
TheoremDoc QI.inner_self_nonneg as "inner_self_nonneg" in "Inequalities"

/-- `inner_self_eq_zero : ⟪u, u⟫ = 0 → u = 0`. -/
TheoremDoc QI.inner_self_eq_zero as "inner_self_eq_zero" in "Inequalities"

/-- `c_ne_zero : c ≠ 0`. -/
TheoremDoc QI.c_ne_zero as "c_ne_zero" in "Inequalities"

/-- `ne_zero_of_norm ψ h : ψ ≠ 0`, where `h : ⟪ψ, ψ⟫ = 1`. -/
TheoremDoc QI.ne_zero_of_norm as "ne_zero_of_norm" in "Inequalities"

/-- `ket0_ne_ket1 : ket0 ≠ ket1`. -/
TheoremDoc QI.ket0_ne_ket1 as "ket0_ne_ket1" in "Inequalities"

/-- `error_changes hS hSF hψ hn : F *ᵥ ψ ≠ ψ`, where `hS : Sᴴ = S`, `hSF : S * F = -(F * S)`, `hψ : S *ᵥ ψ = ψ`, `hn : ⟪ψ, ψ⟫ = 1`. -/
TheoremDoc QI.error_changes as "error_changes" in "Inequalities"

/-- `expect_real A ψ hA : conj ⟪ψ, A *ᵥ ψ⟫ = ⟪ψ, A *ᵥ ψ⟫`, where `hA : Aᴴ = A`. -/
TheoremDoc QI.expect_real as "expect_real" in "Inequalities"

/-- `mixture_nonneg a b p q ha hb hp hq : 0 ≤ a * p + b * q`, where the four numbers are not negative. -/
TheoremDoc QI.mixture_nonneg as "mixture_nonneg" in "Inequalities"

/-- `prob_nonneg ψ hP hPP : 0 ≤ ⟪ψ, P *ᵥ ψ⟫`, where `hP : Pᴴ = P`, `hPP : P * P = P`. -/
TheoremDoc QI.prob_nonneg as "prob_nonneg" in "Inequalities"

/-- `prob_le_one ψ h hQ hQQ hn : ⟪ψ, P *ᵥ ψ⟫ ≤ 1`, where `h : P + Q = 1`, `hQ : Qᴴ = Q`, `hQQ : Q * Q = Q`, `hn : ⟪ψ, ψ⟫ = 1`. -/
TheoremDoc QI.prob_le_one as "prob_le_one" in "Inequalities"

/-- `certain_outcome ψ h hQ hQQ hq : P *ᵥ ψ = ψ`, where `h : P + Q = 1`, `hQ : Qᴴ = Q`, `hQQ : Q * Q = Q`, `hq : ⟪ψ, Q *ᵥ ψ⟫ = 0`. -/
TheoremDoc QI.certain_outcome as "certain_outcome" in "Inequalities"

/-- `X_Z_not_comm : X * Z ≠ Z * X`. -/
TheoremDoc QI.X_Z_not_comm as "X_Z_not_comm" in "Inequalities"

/-- `sum_two : ∑ s, f s = f 0 + f 1`, for an index `s` with the two values `0` and `1`. -/
TheoremDoc QI.sum_two as "sum_two" in "MPS"

/-- `bket_zero : bket 0 = ket0`. -/
TheoremDoc QI.bket_zero as "bket_zero" in "MPS"

/-- `bket_one : bket 1 = ket1`. -/
TheoremDoc QI.bket_one as "bket_one" in "MPS"

/-- `mpsVec_zero : mpsVec A 0 B = ∑ s, trace (B * A s) • bket s`. -/
TheoremDoc QI.mpsVec_zero as "mpsVec_zero" in "MPS"

/-- `mpsVec_succ : mpsVec A (n + 1) B = ∑ s, mpsVec A n (A s * B) ⊗ᵥ bket s`. -/
TheoremDoc QI.mpsVec_succ as "mpsVec_succ" in "MPS"

/-- `ghz_one_site : mpsVec ghz 0 B = trace (B * P0) • ket0 + trace (B * P1) • ket1`. -/
TheoremDoc QI.ghz_one_site as "ghz_one_site" in "MPS"

/-- `trace_same (h : P * P = P) : trace (P * B * P) = trace (B * P)`. Used as `trace_same P0_sq`. -/
TheoremDoc QI.trace_same as "trace_same" in "MPS"

/-- `trace_diff (h : Q * P = 0) : trace (P * B * Q) = 0`. Used as `trace_diff P1_mul_P0`. -/
TheoremDoc QI.trace_diff as "trace_diff" in "MPS"

/-- `ghz_step : mpsVec ghz (n + 1) B = mpsVec ghz n (P0 * B) ⊗ᵥ ket0 + mpsVec ghz n (P1 * B) ⊗ᵥ ket1`. -/
TheoremDoc QI.ghz_step as "ghz_step" in "MPS"

/-- `ghz_vec_boundary : ∀ B, mpsVec ghz n B = trace (B * P0) • kpow ket0 n + trace (B * P1) • kpow ket1 n`. -/
TheoremDoc QI.ghz_vec_boundary as "ghz_vec_boundary" in "MPS"

/-- `ghz_vec : mpsVec ghz n 1 = kpow ket0 n + kpow ket1 n`. -/
TheoremDoc QI.ghz_vec as "ghz_vec" in "MPS"

/-- `ghz_mps : ghzState n = c • mpsVec ghz n 1 ∧ tpow X n *ᵥ mpsVec ghz n 1 = mpsVec ghz n 1`. -/
TheoremDoc QI.ghz_mps as "ghz_mps" in "MPS"

/-- `CNOT_table : CNOT *ᵥ (ket0 ⊗ᵥ v) = ket0 ⊗ᵥ v ∧ CNOT *ᵥ (ket1 ⊗ᵥ v) = ket1 ⊗ᵥ (X *ᵥ v)`. Its two halves are `CNOT_ket0` and `CNOT_ket1`. -/
TheoremDoc QI.CNOT_table as "CNOT_table" in "Circuits"

/-- `X1_checks`: a bit flip on the first qubit anticommutes with the check `Z ⊗ Z ⊗ 1` and commutes with the check `1 ⊗ Z ⊗ Z`. Its two halves are `ZZI_anti_X1` and `IZZ_comm_X1`. -/
TheoremDoc QI.X1_checks as "X1_checks" in "Stabilizer codes"

/-- `Z_site_both (h : i ≤ n) : site n i Z *ᵥ kpow ket0 n = kpow ket0 n ∧ site n i Z *ᵥ kpow ket1 n = -kpow ket1 n`. Its two halves are `Z_site_zeros` and `Z_site_ones`. -/
TheoremDoc QI.Z_site_both as "Z_site_both" in "Registers"
