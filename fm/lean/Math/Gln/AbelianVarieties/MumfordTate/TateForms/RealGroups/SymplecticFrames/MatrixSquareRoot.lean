import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Basic

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section
variable {a b : Type} [Fintype a] [Fintype b]

noncomputable def entrySquareSum (M : Matrix a b ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

theorem entrySquareSum_nonneg (M : Matrix a b ℝ) : 0 ≤ entrySquareSum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem entryNorm_nonneg {S : Type} [SeminormedAddCommGroup S] (M : Matrix a b S) : 0 ≤ nm M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_entry_le_entryNorm {S : Type} [SeminormedAddCommGroup S] (M : Matrix a b S) (i : a) (j : b) :
    ‖M i j‖ ≤ nm M := by
  unfold nm
  calc ‖M i j‖ ≤ ∑ j', ‖M i j'‖ :=
        Finset.single_le_sum (f := fun j' => ‖M i j'‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖M i' j'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖M i' j'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem entrySquareSum_le_entryNorm_sq (M : Matrix a b ℝ) : entrySquareSum M ≤ nm M ^ 2 := by
  have h : ∀ i j, M i j ^ 2 ≤ ‖M i j‖ * nm M := fun i j => by
    rw [← sq_abs, sq, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_entry_le_entryNorm M i j) (norm_nonneg _)
  calc entrySquareSum M ≤ ∑ i, ∑ j, ‖M i j‖ * nm M :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = nm M ^ 2 := by
        simp only [← Finset.sum_mul]; rw [sq]; rfl

theorem entryNorm_sq_le_card_mul_entrySquareSum (M : Matrix a b ℝ) :
    nm M ^ 2 ≤ (Fintype.card a * Fintype.card b : ℝ) * entrySquareSum M := by
  have h2 : ∀ i, (∑ j, ‖M i j‖) ^ 2 ≤ (Fintype.card b : ℝ) * ∑ j, M i j ^ 2 := fun i => by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset b)) (f := fun j => ‖M i j‖)
    simpa [Real.norm_eq_abs, sq_abs] using this
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset a))
    (f := fun i => ∑ j, ‖M i j‖)
  unfold nm entrySquareSum
  calc (∑ i, ∑ j, ‖M i j‖) ^ 2 ≤ (Fintype.card a : ℝ) * ∑ i, (∑ j, ‖M i j‖) ^ 2 := by
        simpa using h1
    _ ≤ (Fintype.card a : ℝ) * ∑ i, ((Fintype.card b : ℝ) * ∑ j, M i j ^ 2) := by
        gcongr with i; exact h2 i
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

theorem entrySquareSum_eq_sum_diag (M : Matrix a b ℝ) : entrySquareSum M = ∑ j, (Mᵀ * M) j j := by
  unfold entrySquareSum
  simp only [mul_apply, transpose_apply, ← sq]
  exact Finset.sum_comm

theorem entryNorm_reindex {S : Type} [Norm S] {a' b' : Type} [Fintype a'] [Fintype b']
    (e₁ : a ≃ a') (e₂ : b ≃ b') (M : Matrix a b S) : nm (reindex e₁ e₂ M) = nm M := by
  unfold nm
  simp only [reindex_apply, submatrix_apply]
  rw [Equiv.sum_comp e₁.symm (fun i => ∑ j', ‖M i (e₂.symm j')‖)]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp e₂.symm (fun j => ‖M i j‖)

theorem entrySquareSum_reindex {a' b' : Type} [Fintype a'] [Fintype b']
    (e₁ : a ≃ a') (e₂ : b ≃ b') (M : Matrix a b ℝ) : entrySquareSum (reindex e₁ e₂ M) = entrySquareSum M := by
  unfold entrySquareSum
  simp only [reindex_apply, submatrix_apply]
  rw [Equiv.sum_comp e₁.symm (fun i => ∑ j', M i (e₂.symm j') ^ 2)]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp e₂.symm (fun j => M i j ^ 2)

theorem entryNorm_fromBlocks {S : Type} [Norm S] {c d : Type} [Fintype c] [Fintype d]
    (A : Matrix a b S) (B : Matrix a d S) (C : Matrix c b S) (D : Matrix c d S) :
    nm (fromBlocks A B C D) = nm A + nm B + nm C + nm D := by
  unfold nm
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Finset.sum_add_distrib]
  ring

theorem entrySquareSum_fromBlocks {c d : Type} [Fintype c] [Fintype d]
    (A : Matrix a b ℝ) (B : Matrix a d ℝ) (C : Matrix c b ℝ) (D : Matrix c d ℝ) :
    entrySquareSum (fromBlocks A B C D) = entrySquareSum A + entrySquareSum B + entrySquareSum C + entrySquareSum D := by
  unfold entrySquareSum
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Finset.sum_add_distrib]
  ring
end

theorem entryNorm_one {S : Type} [NormedRing S] [NormOneClass S] : nm (1 : Mat S n) = n := by
  unfold nm
  simp [one_apply, apply_ite]

theorem entrySquareSum_eq_trace (M : Mat ℝ n) : entrySquareSum M = trace (Mᵀ * M) := by
  rw [entrySquareSum_eq_sum_diag]; rfl

theorem trace_le_entryNorm (M : Mat ℝ n) : M.trace ≤ nm M := by
  calc M.trace = ∑ i, M i i := rfl
    _ ≤ ∑ i, ‖M i i‖ := Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ nm M := Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem abs_dotProduct_mulVec_le_entryNorm_mul (M : Mat ℝ n) (v : Fin n → ℝ) : |v ⬝ᵥ (M *ᵥ v)| ≤ nm M * (v ⬝ᵥ v) := by
  have hv : ∀ i, v i ^ 2 ≤ v ⬝ᵥ v := fun i => by
    simp only [dotProduct]; rw [sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hij : ∀ i j, |v i * (M i j * v j)| ≤ ‖M i j‖ * (v ⬝ᵥ v) := fun i j => by
    rw [abs_mul, abs_mul, Real.norm_eq_abs]
    have h1 := hv i
    have h2 := hv j
    have : |v i| * |v j| ≤ v ⬝ᵥ v := by
      nlinarith [abs_nonneg (v i), abs_nonneg (v j), sq_abs (v i), sq_abs (v j),
        sq_nonneg (|v i| - |v j|)]
    calc |v i| * (|M i j| * |v j|) = |M i j| * (|v i| * |v j|) := by ring
      _ ≤ |M i j| * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  calc |v ⬝ᵥ (M *ᵥ v)| = |∑ i, ∑ j, v i * (M i j * v j)| := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |v i * (M i j * v j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, ‖M i j‖ * (v ⬝ᵥ v) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij i j
    _ = nm M * (v ⬝ᵥ v) := by simp only [← Finset.sum_mul]; rfl

theorem cauchySchwarz_transpose_mulVec_le_entrySquareSum (D : Mat ℝ n) (u : Fin n → ℝ) :
    (Dᵀ *ᵥ u) ⬝ᵥ (Dᵀ *ᵥ u) ≤ entrySquareSum D * (u ⬝ᵥ u) := by
  have e2 : u ⬝ᵥ u = ∑ i, u i ^ 2 := by simp [dotProduct, sq]
  have h : ∀ j, (Dᵀ *ᵥ u) j * (Dᵀ *ᵥ u) j ≤ (∑ i, D i j ^ 2) * (u ⬝ᵥ u) := fun j => by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => D i j) u
    have e1 : (Dᵀ *ᵥ u) j = ∑ i, D i j * u i := by simp [mulVec, dotProduct]
    rw [e1, e2, ← sq]; exact this
  calc (Dᵀ *ᵥ u) ⬝ᵥ (Dᵀ *ᵥ u) = ∑ j, (Dᵀ *ᵥ u) j * (Dᵀ *ᵥ u) j := rfl
    _ ≤ ∑ j, (∑ i, D i j ^ 2) * (u ⬝ᵥ u) := Finset.sum_le_sum fun j _ => h j
    _ = entrySquareSum D * (u ⬝ᵥ u) := by rw [← Finset.sum_mul, entrySquareSum, Finset.sum_comm]

theorem entrySquareSum_orthogonal_conj {U : Mat ℝ n} (hU : Uᵀ * U = 1) (M : Mat ℝ n) :
    entrySquareSum (U * M * Uᵀ) = entrySquareSum M := by
  rw [entrySquareSum_eq_trace, entrySquareSum_eq_trace]
  have e : (U * M * Uᵀ)ᵀ * (U * M * Uᵀ) = U * (Mᵀ * M * Uᵀ) := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  rw [e, trace_mul_comm, Matrix.mul_assoc (Mᵀ * M), hU, Matrix.mul_one]

theorem entrySquareSum_diagonal (d : Fin n → ℝ) : entrySquareSum (diagonal d) = ∑ i, d i ^ 2 := by
  unfold entrySquareSum
  simp [diagonal_apply, ite_pow]

theorem sqrt_sub_one_sq_le {x : ℝ} (hx : 0 ≤ x) : (√x - 1) ^ 2 ≤ (x - 1) ^ 2 := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ x = r ^ 2 := ⟨√x, Real.sqrt_nonneg x, (Real.sq_sqrt hx).symm⟩
  rw [Real.sqrt_sq hr]
  nlinarith [mul_nonneg (sq_nonneg (r - 1)) (add_nonneg (sq_nonneg r) (mul_nonneg zero_le_two hr))]

theorem exists_transpose_mul_eq_entrySquareSum_sub_one_le (Y : Mat ℝ n) (hY : Y.PosSemidef) :
    ∃ A : Mat ℝ n, Aᵀ * A = Y ∧ entrySquareSum (A - 1) ≤ entrySquareSum (Y - 1) := by
  set U : Mat ℝ n := (hY.1.eigenvectorUnitary : Mat ℝ n) with hUdef
  set lam := hY.1.eigenvalues with hlam
  have hsp : Y = U * diagonal lam * Uᵀ := by
    have := hY.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [U, lam, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using this
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hY.1.eigenvectorUnitary.2
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hUU
  have hnn : ∀ i, 0 ≤ lam i := hY.eigenvalues_nonneg
  have hd : ∀ f : Fin n → ℝ, U * diagonal f * Uᵀ - 1 = U * diagonal (fun i => f i - 1) * Uᵀ := by
    intro f
    have : diagonal (fun i => f i - 1) = diagonal f - 1 := by
      rw [← diagonal_one, diagonal_sub]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU']
  refine ⟨U * diagonal (fun i => √(lam i)) * Uᵀ, ?_, ?_⟩
  · conv_rhs => rw [hsp]
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    congr 3
    funext i
    exact Real.mul_self_sqrt (hnn i)
  · conv_rhs => rw [hsp]
    rw [hd, hd, entrySquareSum_orthogonal_conj hUU, entrySquareSum_orthogonal_conj hUU, entrySquareSum_diagonal, entrySquareSum_diagonal]
    exact Finset.sum_le_sum fun i _ => sqrt_sub_one_sq_le (hnn i)

end MumfordTateTateForms
