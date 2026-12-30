import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.HeckeOperators.RowsUnderCompact

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCosetsAndRowNorms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ArchimedeanConverse

section pure
variable {R : Type} [CommRing R] {n : ℕ}

def OffDiagonalRowMatrix (i₀ : Fin n) (r : Fin n → R) : Matrix (Fin n) (Fin n) R := of fun a b => if a = i₀ ∧ b ≠ i₀ then r b else 0

theorem nilpotentMatrix_mul_eq_zero (i₀ : Fin n) (r r' : Fin n → R) : OffDiagonalRowMatrix i₀ r * OffDiagonalRowMatrix i₀ r' = 0 := by
  ext a c
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases e : b = i₀ <;> simp [OffDiagonalRowMatrix, e]

theorem am_mul (i₀ : Fin n) (r : Fin n → R) : (1 + OffDiagonalRowMatrix i₀ (-r)) * (1 + OffDiagonalRowMatrix i₀ r) = 1 := by
  have h : OffDiagonalRowMatrix i₀ (-r) + OffDiagonalRowMatrix i₀ r = 0 := by
    ext a b
    simp only [OffDiagonalRowMatrix, Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply, Pi.neg_apply]
    split_ifs <;> simp
  have : (1 + OffDiagonalRowMatrix i₀ (-r)) * (1 + OffDiagonalRowMatrix i₀ r) = 1 + (OffDiagonalRowMatrix i₀ (-r) + OffDiagonalRowMatrix i₀ r) + OffDiagonalRowMatrix i₀ (-r) * OffDiagonalRowMatrix i₀ r := by noncomm_ring
  rw [this, h, nilpotentMatrix_mul_eq_zero]; simp

def kap (σ : Equiv.Perm (Fin n)) (i₀ : Fin n) (r : Fin n → R) : GL (Fin n) R :=
  ⟨(1 + OffDiagonalRowMatrix i₀ (-r)).submatrix id σ, (1 + OffDiagonalRowMatrix i₀ r).submatrix σ id, by rw [Matrix.submatrix_mul_equiv, am_mul, Matrix.submatrix_id_id],
    mul_eq_one_comm.1 (by rw [Matrix.submatrix_mul_equiv, am_mul, Matrix.submatrix_id_id])⟩

theorem v_kap (σ : Equiv.Perm (Fin n)) (i₀ : Fin n) (r v : Fin n → R) (b : Fin n) :
    (v ᵥ* (kap σ i₀ r).val) b = v (σ b) + v i₀ * if σ b ≠ i₀ then -r (σ b) else 0 := by
  show ∑ a, v a * ((1 : Matrix (Fin n) (Fin n) R) a (σ b) + if a = i₀ ∧ σ b ≠ i₀ then -r (σ b) else 0) = _
  simp only [mul_add, Finset.sum_add_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_eq_single i₀ (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
  simp
end pure

variable {k : Type} [Field k] [NumberField k] {u : Pl k} {m n : ℕ}

theorem am_in (hb : AdeleComponentProperties k) (i₀ : Fin n) (r : Fin n → u.adicCompletion k) (hr : ∀ b, ‖r b‖ ≤ 1) (a b : Fin n) : ‖(1 + OffDiagonalRowMatrix i₀ r) a b‖ ≤ 1 := by
  rw [Matrix.add_apply]
  refine (norm_add_le_max_adicCompletion hb _ _).trans (max_le ?_ ?_)
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · simp only [OffDiagonalRowMatrix, Matrix.of_apply]; split_ifs
    · exact hr b
    · simp

theorem ex_k (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k (m + 1)) (v : Fin (m + 1) → u.adicCompletion k) (hv : v ≠ 0) : ∃ κ ∈ KO u (m + 1), IsFirstEntryStrictlyLargest (v ᵥ* κ.val) := by
  obtain ⟨i₀, hi⟩ : ∃ i₀, ‖v i₀‖ = ‖v‖ := by
    by_contra h
    push Not at h
    exact lt_irrefl _ ((pi_norm_lt_iff (norm_pos_iff.2 hv)).2 fun i => lt_of_le_of_ne (norm_le_pi_norm v i) (h i))
  have hp : 0 < ‖v i₀‖ := by rw [hi]; exact norm_pos_iff.2 hv
  have h0 : v i₀ ≠ 0 := norm_pos_iff.1 hp
  have hr : ∀ b, ‖v b / v i₀‖ ≤ 1 := fun b => by rw [norm_div, div_le_one hp, hi]; exact norm_le_pi_norm v b
  refine ⟨kap (Equiv.swap 0 i₀) i₀ fun b => v b / v i₀, (hc.ko u _).2 fun a b => ⟨am_in hb i₀ _ (fun b => by simpa using hr b) _ _, am_in hb i₀ _ hr _ _⟩, fun j hj => ?_⟩
  have ej : Equiv.swap 0 i₀ j ≠ i₀ := fun e => hj ((Equiv.swap 0 i₀).injective (e.trans (Equiv.swap_apply_left 0 i₀).symm))
  have A : (v ᵥ* (kap (Equiv.swap 0 i₀) i₀ fun b => v b / v i₀).val) j = 0 := by rw [v_kap, if_pos ej]; field_simp; ring
  have B : (v ᵥ* (kap (Equiv.swap 0 i₀) i₀ fun b => v b / v i₀).val) 0 = v i₀ := by
    rw [v_kap, Equiv.swap_apply_left, if_neg (by simp), mul_zero, add_zero]
  rw [A, B, norm_zero]
  exact hp

theorem no (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) {κ' : GL (Fin n) (u.adicCompletion k)} (hκ' : κ' ∈ KO u n) (κ d : GL (Fin n) (u.adicCompletion k))
    (v : Fin n → u.adicCompletion k) : ‖v ᵥ* (κ * d * κ').val‖ = ‖(v ᵥ* κ.val) ᵥ* d.val‖ := by
  rw [Units.val_mul, Units.val_mul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, norm_vecMul_of_mem_KO hb hc hκ']

theorem cjK (hb : St_bas) (hc : AdelicGLComponentProperties k (m + 1)) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {κ : GL (Fin (m + 1)) (u.adicCompletion k)} (hκ : κ ∈ KO u (m + 1))
    {w : Fin (m + 1) → u.adicCompletion k} (h1 : IsFirstEntryStrictlyLargest w) (h2 : IsFirstEntryStrictlyLargest (w ᵥ* κ.val)) : (blockScalarDiagonal 1 ϖ)⁻¹ * κ * blockScalarDiagonal 1 ϖ ∈ KO u (m + 1) := by
  have k1 := (hc.ko u κ).1 hκ
  have h3 : IsFirstEntryStrictlyLargest ((w ᵥ* κ.val) ᵥ* (κ⁻¹).val) := by rwa [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  refine (hc.ko u _).2 fun a b => ⟨norm_conj_uniformizer_entry_le_one hb hϖ κ.val (fun a b => (k1 a b).1) (u0 (hb k) hc hκ h1 h2) a b, ?_⟩
  have e : ((blockScalarDiagonal 1 ϖ)⁻¹ * κ * blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)).inv = ((blockScalarDiagonal 1 ϖ)⁻¹ * κ⁻¹ * blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)).val := by
    show (((blockScalarDiagonal 1 ϖ)⁻¹ * κ * blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k))⁻¹).val = _
    congr 1; group
  rw [e]
  exact norm_conj_uniformizer_entry_le_one hb hϖ (κ⁻¹).val (fun a b => (k1 a b).2) (u0 (hb k) hc (inv_mem hκ) h2 h3) a b

theorem e0_norm : ‖(Pi.single 0 1 : Fin (m + 1) → u.adicCompletion k)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_) ?_
  · rw [Pi.single_apply]; split_ifs <;> simp
  · have := norm_le_pi_norm (Pi.single 0 1 : Fin (m + 1) → u.adicCompletion k) 0
    simpa using this

end GeneralLinearForms.Proofs₂.HeckeCosetsAndRowNorms
