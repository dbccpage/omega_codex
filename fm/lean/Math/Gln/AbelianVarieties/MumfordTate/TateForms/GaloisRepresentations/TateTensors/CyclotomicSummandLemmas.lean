import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {J : Type} [Fintype J] [DecidableEq J]

lemma isPrimitiveRoot_exp_one_div_real (N : ℕ) (hN : N ≠ 0) : IsPrimitiveRoot (ee (1 / (N : ℝ))) N := by
  have h := Complex.isPrimitiveRoot_exp N hN
  convert h using 1
  unfold ee
  congr 1
  push_cast
  ring

lemma circleExp_one_div_pow₂ (N k : ℕ) : ee (1 / (N : ℝ)) ^ k = ee ((k : ℝ) / N) := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma galois_character_castHom_compatible (X : GalRep K n) {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) (γ : ℂ ≃ₐ[K] ℂ) :
    ZMod.castHom h (ZMod M) (X.χ N γ) = X.χ M γ := by
  have hM0 : M ≠ 0 := by rintro rfl; exact hN (zero_dvd_iff.mp h)
  haveI : NeZero M := ⟨hM0⟩
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨k, rfl⟩ := h
  have hk0 : k ≠ 0 := by rintro rfl; exact hN (mul_zero M)
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast hM0
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hζ : ee (1 / ((M * k : ℕ) : ℝ)) ^ k = ee (1 / (M : ℝ)) := by
    rw [circleExp_one_div_pow₂]
    congr 1
    push_cast
    rw [div_eq_div_iff (mul_ne_zero hM hk) hM]
    ring
  have h1 := X.χ_spec (M * k) hN γ
  have h2 := X.χ_spec M hM0 γ
  have hp := isPrimitiveRoot_exp_one_div_real M hM0
  have e1 : ee (1 / (M : ℝ)) ^ (X.χ (M * k) γ).val = ee (1 / (M : ℝ)) ^ (X.χ M γ).val := by
    rw [← h2, ← hζ, map_pow, h1, ← pow_mul, ← pow_mul, Nat.mul_comm k]
  rw [pow_eq_pow_mod _ hp.pow_eq_one] at e1
  have e2 := hp.pow_inj (Nat.mod_lt _ (Nat.pos_of_ne_zero hM0)) (ZMod.val_lt _) e1
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_mod, e2, ZMod.natCast_zmod_val]

noncomputable def cyclotomicSummandMatrix (X : GalRep K n) (N : ℕ) : (ℂ ≃ₐ[K] ℂ) →* Mat (ZMod N) (n + 1) where
  toFun γ := reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (X.r N γ) 0 0 (X.χ N γ • (1 : Mat (ZMod N) 1)))
  map_one' := by
    simp only [map_one, one_smul, fromBlocks_one, reindex_apply, submatrix_one_equiv]
  map_mul' γ δ := by
    simp only [map_mul, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, smul_zero]
    rw [mul_comm ((X.χ N) δ)]

noncomputable def addCyclotomicSummand (X : GalRep K n) : GalRep K (n + 1) where
  r := cyclotomicSummandMatrix X
  rep_castHom_compatible := by
    intro M N h hN γ
    simp only [cyclotomicSummandMatrix, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply, ← submatrix_map,
      fromBlocks_map, smul_one_eq_diagonal, X.rep_castHom_compatible h hN γ, Matrix.map_zero, map_zero,
      Matrix.diagonal_map, galois_character_castHom_compatible X h hN γ]
  χ := X.χ
  χ_spec := X.χ_spec
  ψ := reindex finSumFinEquiv finSumFinEquiv (fromBlocks X.ψ 0 0 0)
  ψ_ne := by
    intro h0
    apply X.ψ_ne
    ext i j
    have := congrFun (congrFun h0 (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
    simpa [reindex_apply] using this
  ψ_eq := by
    intro N hN γ
    simp only [cyclotomicSummandMatrix, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply, ← submatrix_map,
      fromBlocks_map, Matrix.map_zero, Int.cast_zero, transpose_submatrix, fromBlocks_transpose,
      transpose_zero, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, X.ψ_eq N hN γ]
    have hs : fromBlocks ((X.χ N) γ • X.ψ.map (Int.cast : ℤ → ZMod N)) 0 0
        (0 : Mat (ZMod N) 1) = (X.χ N) γ • fromBlocks (X.ψ.map (Int.cast : ℤ → ZMod N)) 0 0 0 := by
      rw [fromBlocks_smul, smul_zero, smul_zero, smul_zero]
    rw [hs]
    ext i j
    rfl

lemma addCyclotomicSummand_mulVec (X : GalRep K n) (N : ℕ) (γ : ℂ ≃ₐ[K] ℂ) (P : Fin (n + 1) → ZMod N) :
    (addCyclotomicSummand X).r N γ *ᵥ P =
      Fin.snoc (α := fun _ => ZMod N) (X.r N γ *ᵥ Fin.init P) (X.χ N γ * P (Fin.last n)) := by
  have hl : finSumFinEquiv (Sum.inr (0 : Fin 1)) = Fin.last n := Fin.ext (by simp)
  funext a
  induction a using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    simp only [addCyclotomicSummand, cyclotomicSummandMatrix, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply,
      submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply, finSumFinEquiv_symm_last,
      fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, zero_add, smul_mulVec, one_mulVec,
      Pi.smul_apply, smul_eq_mul, hl]
  | cast i =>
    rw [Fin.snoc_castSucc]
    simp only [addCyclotomicSummand, cyclotomicSummandMatrix, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply,
      submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply,
      finSumFinEquiv_symm_apply_castSucc, fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, add_zero]
    rfl

def zmodSnocEmbedding (N : ℕ) : (Fin n → ZMod N) × ZMod N ↪ (Fin (n + 1) → ZMod N) where
  toFun q := Fin.snoc (α := fun _ => ZMod N) q.1 q.2
  inj' q q' h := by
    have h1 := congrArg Fin.init h
    have h2 := congrFun h (Fin.last n)
    simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
    exact Prod.ext h1 h2

lemma zmodSnocEmbedding_apply (N : ℕ) (q : (Fin n → ZMod N) × ZMod N) :
    zmodSnocEmbedding N q = Fin.snoc (α := fun _ => ZMod N) q.1 q.2 := rfl

lemma fourier_bound_extend_variable {B B' c : ℝ} (hB : B ≤ B') (hB0 : 0 ≤ B') (f : (Fin n → ℝ) → ℂ)
    (hf : Four B c f) : Four B' c (fun x : Fin (n + 1) → ℝ => f (Fin.init x)) := by
  obtain ⟨a, ha, hs⟩ := hf
  refine ⟨fun m => if m (Fin.last n) = 0 then a (Fin.init m) else 0, ?_, ?_⟩
  · intro m
    dsimp only
    split_ifs with h
    · have hsum : ∑ i : Fin (n + 1), |(m i : ℝ)| = ∑ i : Fin n, |(Fin.init m i : ℝ)| := by
        rw [Fin.sum_univ_castSucc, h]
        simp [Fin.init]
      rw [hsum]
      exact le_trans (ha _) (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)
    · rw [norm_zero]
      exact mul_nonneg hB0 (Real.exp_pos _).le
  · intro x
    have hg : Function.Injective (fun m : Fin n → ℤ => Fin.snoc (α := fun _ => ℤ) m 0) := by
      intro m m' hmm
      have := congrArg Fin.init hmm
      simpa only [Fin.init_snoc] using this
    refine (hg.hasSum_iff ?_).mp ?_
    · intro m hm
      have hl : m (Fin.last n) ≠ 0 := by
        intro h0
        apply hm
        refine ⟨Fin.init m, ?_⟩
        show Fin.snoc (α := fun _ => ℤ) (Fin.init m) 0 = m
        rw [← h0]
        exact Fin.snoc_init_self m
      simp [hl]
    · convert hs (Fin.init x) using 1
      funext m
      simp [Fin.sum_univ_castSucc, Fin.init]

lemma fourier_bound_last_variable {B c : ℝ} (hB : Real.exp c ≤ B) :
    Four B c (fun x : Fin (n + 1) → ℝ => ee (x (Fin.last n))) := by
  have hsum : ∀ x : Fin (n + 1) → ℝ,
      ∑ i, (((Pi.single (Fin.last n) (1 : ℤ) : Fin (n + 1) → ℤ) i : ℤ) : ℝ) * x i
        = x (Fin.last n) := by
    intro x
    rw [Fin.sum_univ_castSucc]
    simp [Pi.single_apply, Fin.castSucc_ne_last]
  have habs : ∑ i, |(((Pi.single (Fin.last n) (1 : ℤ) : Fin (n + 1) → ℤ) i : ℤ) : ℝ)| = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp [Pi.single_apply, Fin.castSucc_ne_last]
  refine ⟨fun m => if m = Pi.single (Fin.last n) 1 then 1 else 0, ?_, ?_⟩
  · intro m
    dsimp only
    split_ifs with h
    · subst h
      rw [habs, norm_one, mul_one]
      calc (1 : ℝ) = Real.exp c * Real.exp (-c) := by rw [← Real.exp_add]; simp
        _ ≤ B * Real.exp (-c) := mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
    · rw [norm_zero]
      exact mul_nonneg (le_trans (Real.exp_pos c).le hB) (Real.exp_pos _).le
  · intro x
    have := hasSum_single (f := fun m : Fin (n + 1) → ℤ =>
      (if m = Pi.single (Fin.last n) 1 then (1 : ℂ) else 0) * ee (∑ i, (m i : ℝ) * x i))
      (Pi.single (Fin.last n) 1) (fun b hb => by simp [hb])
    convert this using 1
    simp only [↓reduceIte, one_mul]
    rw [hsum]

lemma four_const_one_of_one_le {B c : ℝ} (hB : 1 ≤ B) :
    Four B c (fun _ : Fin (n + 1) → ℝ => (1 : ℂ)) := by
  refine ⟨fun m => if m = 0 then 1 else 0, ?_, ?_⟩
  · intro m
    dsimp only
    split_ifs with h
    · subst h
      simpa using hB
    · rw [norm_zero]
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · intro x
    have := hasSum_single (f := fun m : Fin (n + 1) → ℤ =>
      (if m = 0 then (1 : ℂ) else 0) * ee (∑ i, (m i : ℝ) * x i)) 0 (fun b hb => by simp [hb])
    convert this using 1
    simp [ee]

end MumfordTateTateForms
