import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement

open Matrix

namespace GeneralLinearForms.Proofs₂.SphericalCartanDecomposition

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

def I {m n : Type} (M : Matrix m n K) : Prop := ∀ i j, v (M i j) ≤ 1
def U {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m K) : Prop := I v M ∧ ∃ N, I v N ∧ M * N = 1
def R {m : Type} [Fintype m] [DecidableEq m] (M N : Matrix m m K) : Prop := ∃ X X', U v X ∧ U v X' ∧ M = X * N * X'

section
variable {m n p : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem I_mul {A : Matrix p n K} {B : Matrix n m K} (hA : I v A) (hB : I v B) : I v (A * B) := by
  intro i j
  rw [mul_apply]
  refine Valuation.map_sum_le v fun k _ => ?_
  rw [map_mul]
  exact mul_le_one' (hA i k) (hB k j)

theorem I_one : I v (1 : Matrix m m K) := by
  intro i j
  rw [one_apply]
  split_ifs <;> simp

theorem I_zero : I v (0 : Matrix m n K) := by
  intro i j
  simp

theorem I_neg {A : Matrix m n K} (hA : I v A) : I v (-A) := by
  intro i j
  simpa using hA i j

theorem I_blocks {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    (hA : I v A) (hB : I v B) (hC : I v C) (hD : I v D) : I v (fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  · simpa using hA i j
  · simpa using hB i j
  · simpa using hC i j
  · simpa using hD i j

theorem U_one : U v (1 : Matrix m m K) := ⟨I_one v, 1, I_one v, by simp⟩

theorem U_mul {A B : Matrix m m K} (hA : U v A) (hB : U v B) : U v (A * B) := by
  obtain ⟨a, A', a', ha⟩ := hA
  obtain ⟨b, B', b', hb⟩ := hB
  refine ⟨I_mul v a b, B' * A', I_mul v b' a', ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hb, Matrix.one_mul, ha]

theorem R_trans {M N P : Matrix m m K} (h : R v M N) (h' : R v N P) : R v M P := by
  obtain ⟨X, X', hX, hX', rfl⟩ := h
  obtain ⟨Y, Y', hY, hY', rfl⟩ := h'
  exact ⟨X * Y, Y' * X', U_mul v hX hY, U_mul v hY' hX', by simp only [Matrix.mul_assoc]⟩

theorem U_sub (e : n ≃ m) {M : Matrix m m K} (h : U v M) : U v (M.submatrix e e) := by
  obtain ⟨a, N, b, hN⟩ := h
  exact ⟨fun i j => a _ _, N.submatrix e e, fun i j => b _ _, by rw [submatrix_mul_equiv, hN, submatrix_one_equiv]⟩

theorem unimodular_one_submatrix_id_perm (σ : m ≃ m) : U v ((1 : Matrix m m K).submatrix id σ) :=
  ⟨fun i j => I_one v _ _, (1 : Matrix m m K).submatrix σ id, fun i j => I_one v _ _, by
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]⟩

theorem unimodular_one_submatrix_perm_id (σ : m ≃ m) : U v ((1 : Matrix m m K).submatrix σ id) :=
  ⟨fun i j => I_one v _ _, (1 : Matrix m m K).submatrix id σ, fun i j => I_one v _ _, by
    rw [mul_eq_one_comm, submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]⟩

theorem R_sub (σ τ : m ≃ m) (M : Matrix m m K) : R v M (M.submatrix σ τ) :=
  ⟨_, _, unimodular_one_submatrix_id_perm v σ, unimodular_one_submatrix_perm_id v τ, by
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_mul_equiv, Matrix.mul_one, submatrix_id_id]⟩

theorem U_up {u : Matrix m n K} (hu : I v u) : U v (fromBlocks 1 u 0 1) :=
  ⟨I_blocks v (I_one v) hu (I_zero v) (I_one v), fromBlocks 1 (-u) 0 1,
    I_blocks v (I_one v) (I_neg v hu) (I_zero v) (I_one v), by simp [fromBlocks_multiply]⟩

theorem U_lo {u : Matrix n m K} (hu : I v u) : U v (fromBlocks 1 0 u 1) :=
  ⟨I_blocks v (I_one v) (I_zero v) hu (I_one v), fromBlocks 1 0 (-u) 1,
    I_blocks v (I_one v) (I_zero v) (I_neg v hu) (I_one v), by simp [fromBlocks_multiply]⟩

theorem U_blk {X : Matrix m m K} (h : U v X) : U v (fromBlocks X 0 0 (1 : Matrix n n K)) := by
  obtain ⟨a, N, b, hN⟩ := h
  exact ⟨I_blocks v a (I_zero v) (I_zero v) (I_one v), fromBlocks N 0 0 1,
    I_blocks v b (I_zero v) (I_zero v) (I_one v), by simp [fromBlocks_multiply, hN]⟩

theorem ldu_decomposition (A : Matrix m m K) (u : Matrix m n K) (w : Matrix n m K) {c : K} (hc : c ≠ 0)
    (hu : ∀ i j, v (u i j) ≤ v c) (hw : ∀ i j, v (w i j) ≤ v c) :
    R v (fromBlocks A u w (c • (1 : Matrix n n K))) (fromBlocks (A - (c⁻¹ • u) * w) 0 0 (c • (1 : Matrix n n K))) := by
  have hv : v c ≠ 0 := (Valuation.ne_zero_iff v).2 hc
  have key : ∀ x : K, v x ≤ v c → v (c⁻¹ * x) ≤ 1 := fun x hx => by
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hv), mul_one]
    exact hx
  refine ⟨_, _, U_up v (u := c⁻¹ • u) fun i j => key _ (hu i j), U_lo v (u := c⁻¹ • w) fun i j => key _ (hw i j), ?_⟩
  simp [fromBlocks_multiply, smul_smul, hc]

theorem blk {A : Matrix m m K} {D : m → K} (c : K) (h : R v A (diagonal D)) :
    R v (fromBlocks A 0 0 (c • (1 : Matrix n n K))) (diagonal (Sum.elim D fun _ => c)) := by
  obtain ⟨X, X', hX, hX', rfl⟩ := h
  refine ⟨_, _, U_blk v hX, U_blk v hX', ?_⟩
  rw [← fromBlocks_diagonal, smul_one_eq_diagonal]
  simp [fromBlocks_multiply, -fromBlocks_diagonal]
end

theorem step {m : Type} [Fintype m] [DecidableEq m] (IH : ∀ M : Matrix m m K, ∃ D, R v M (diagonal D))
    (M : Matrix (m ⊕ Unit) (m ⊕ Unit) K) : ∃ D, R v M (diagonal D) := by
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_max (fun p : (m ⊕ Unit) × (m ⊕ Unit) => v (M p.1 p.2))
  by_cases h0 : M a b = 0
  · have hM : M = 0 := by
      ext i j
      have := hab (i, j)
      simp only [h0, map_zero] at this
      simpa using this
    subst hM
    exact ⟨0, 1, 1, U_one v, U_one v, by simp⟩
  · have h1 : R v M (M.submatrix (Equiv.swap a (Sum.inr ())) (Equiv.swap b (Sum.inr ()))) := R_sub v _ _ _
    generalize hM1 : M.submatrix (Equiv.swap a (Sum.inr ())) (Equiv.swap b (Sum.inr ())) = M1 at h1
    have hc : M1 (Sum.inr ()) (Sum.inr ()) = M a b := by simp [← hM1]
    have hle : ∀ i j, v (M1 i j) ≤ v (M a b) := fun i j => by
      rw [← hM1]
      exact hab (_, _)
    have h22 : M1.toBlocks₂₂ = M a b • (1 : Matrix Unit Unit K) := by
      ext ⟨⟩ ⟨⟩
      simp [toBlocks₂₂, hc]
    obtain ⟨D, hD⟩ := IH (M1.toBlocks₁₁ - ((M a b)⁻¹ • M1.toBlocks₁₂) * M1.toBlocks₂₁)
    have h2 := ldu_decomposition v M1.toBlocks₁₁ M1.toBlocks₁₂ M1.toBlocks₂₁ h0 (fun i j => hle _ _) (fun i j => hle _ _)
    rw [← h22, fromBlocks_toBlocks, h22] at h2
    exact ⟨_, R_trans v h1 (R_trans v h2 (blk v _ hD))⟩

theorem all (n : ℕ) : ∀ M : Matrix (Fin n) (Fin n) K, ∃ D, R v M (diagonal D) := by
  induction n with
  | zero => exact fun M => ⟨0, 1, 1, U_one v, U_one v, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro M
    have e : Fin n ⊕ Unit ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simp)
    obtain ⟨D, X, X', hX, hX', h⟩ := step v ih (M.submatrix e e)
    refine ⟨D ∘ e.symm, X.submatrix e.symm e.symm, X'.submatrix e.symm e.symm, U_sub v _ hX, U_sub v _ hX', ?_⟩
    rw [← submatrix_diagonal_equiv, submatrix_mul_equiv, submatrix_mul_equiv, ← h]
    simp

theorem sorted (n : ℕ) {ϖ : K} (hϖ : ϖ ≠ 0) (hval : ∀ x : K, x ≠ 0 → ∃ l : ℤ, v x = v ϖ ^ l)
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    ∃ l : Fin n → ℤ, Antitone l ∧ R v M (diagonal fun i => ϖ ^ l i) := by
  obtain ⟨D, hD⟩ := all v n M
  have hD0 : ∀ i, D i ≠ 0 := by
    obtain ⟨X, X', -, -, rfl⟩ := hD
    rw [det_mul, det_mul, det_diagonal] at hM
    exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hM)) i (Finset.mem_univ _)
  choose l0 hl0 using fun i => hval (D i) (hD0 i)
  have hs := Tuple.monotone_sort fun i => - l0 i
  generalize Tuple.sort (fun i => - l0 i) = σ at hs
  refine ⟨l0 ∘ σ, fun i j hij => by simpa using hs hij, R_trans v hD (R_trans v (R_sub v σ σ _) ?_)⟩
  rw [submatrix_diagonal_equiv]
  have hv : v ϖ ≠ 0 := (Valuation.ne_zero_iff v).2 hϖ
  have hz : ∀ i, ϖ ^ l0 (σ i) ≠ 0 := fun i => zpow_ne_zero _ hϖ
  have h1 : ∀ i, v (D (σ i) / ϖ ^ l0 (σ i)) = 1 := fun i => by
    rw [map_div₀, map_zpow₀, hl0, div_self (zpow_ne_zero _ hv)]
  refine ⟨1, diagonal fun i => D (σ i) / ϖ ^ l0 (σ i), U_one v, ⟨?_, diagonal fun i => ϖ ^ l0 (σ i) / D (σ i), ?_, ?_⟩, ?_⟩
  · intro i j
    rw [diagonal_apply]
    split_ifs
    · exact (h1 i).le
    · simp
  · intro i j
    rw [diagonal_apply]
    split_ifs
    · rw [← inv_div, map_inv₀, h1, inv_one]
    · simp
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    field_simp [hz i, hD0 (σ i)]
  · rw [Matrix.one_mul, diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Function.comp]
    field_simp [hz i]

end GeneralLinearForms.Proofs₂.SphericalCartanDecomposition
