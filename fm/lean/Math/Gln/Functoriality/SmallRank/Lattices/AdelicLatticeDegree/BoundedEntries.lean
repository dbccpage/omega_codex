import Mathlib
import Gln.ForMathlib.Compatibility.Declarations
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Ch
theorem abs_le_of_almost_antitone_of_partial_sums_le {N : ℕ} (t : Fin N → ℝ) (c U L : ℝ) (hc : ∀ i j, i ≤ j → t j ≤ t i + c)
    (hU : ∀ k (hk : k ≤ N), 1 ≤ k → ∑ j : Fin k, t (Fin.castLE hk j) ≤ U) (hL : L ≤ ∑ j, t j) :
    ∀ i, |t i| ≤ |L| + (N + 1) * (|c| + |U|) := by
  have up : ∀ i, t i ≤ |c| + |U| := fun i => by
    have h := hU (i.val + 1) i.2 (by omega)
    have h2 : ∑ j : Fin (i.val + 1), (t i - c) ≤ ∑ j : Fin (i.val + 1), t (Fin.castLE i.2 j) :=
      Finset.sum_le_sum fun j _ => by
        have := hc (Fin.castLE i.2 j) i (Fin.le_def.2 (by simp; omega)); linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : ((i.val : ℝ) + 1) * (t i - c - |U|) ≤ 0 := by
      push_cast at h2; nlinarith [le_abs_self U, abs_nonneg U, (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]
    have h4 : t i - c - |U| ≤ 0 := by
      by_contra hh; rw [not_le] at hh
      nlinarith [(Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]
    linarith [le_abs_self c]
  intro i
  have e := (Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)).symm
  have h5 : ∑ j ∈ Finset.univ.erase i, t j ≤ (Finset.univ.erase i).card • (|c| + |U|) :=
    Finset.sum_le_card_nsmul _ _ _ fun j _ => up j
  have h6 : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    have := Finset.card_erase_le (s := Finset.univ) (a := i); simp only [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [nsmul_eq_mul] at h5
  have h7 : 0 ≤ |c| + |U| := by positivity
  rw [abs_le]; constructor
  · nlinarith [neg_abs_le L, mul_le_mul_of_nonneg_right h6 h7]
  · nlinarith [up i, abs_nonneg L, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
end TwistedTraceFormula.C.Ch
end
end
section
open Matrix Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.MinorNorms
section ring
variable {R : Type} [CommRing R]
theorem cb {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ f : ι → κ, (∏ j, B (f j) j) * (A.submatrix id f).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [Finset.prod_mul_distrib, Matrix.submatrix_apply, id]
  ring
variable {N k : ℕ}
theorem minor_mul (C : Matrix (Fin N) (Fin N) R) (A : Matrix (Fin N) (Fin k) R) (s : Fin k → Fin N) :
    ((C * A).submatrix s id).det = ∑ t : Fin k → Fin N, (∏ j, C (s j) (t j)) * (A.submatrix t id).det := by
  have e : (C * A).submatrix s id = C.submatrix s id * A := by ext i j; simp [mul_apply]
  rw [e, ← det_transpose, transpose_mul, cb]
  refine sum_congr rfl fun t _ => ?_
  rw [show Aᵀ.submatrix id t = (A.submatrix t id)ᵀ from rfl, det_transpose]
  rfl
theorem minor_mul_right (A : Matrix (Fin N) (Fin k) R) (P : Matrix (Fin k) (Fin k) R) (s : Fin k → Fin N) :
    ((A * P).submatrix s id).det = (A.submatrix s id).det * P.det := by
  have e : (A * P).submatrix s id = A.submatrix s id * P := by ext i j; simp [mul_apply]
  rw [e, det_mul]
end ring
section gram
variable {𝕜 : Type} [RCLike 𝕜] {N k : ℕ}
def auxiliaryConstruction₅ (A : Matrix (Fin N) (Fin k) 𝕜) : ℝ :=
  (∑ s : Fin k → Fin N, ‖(A.submatrix s id).det‖ ^ 2) / k.factorial
theorem gram_eq (A : Matrix (Fin N) (Fin k) 𝕜) : (Aᴴ * A).det = ((auxiliaryConstruction₅ A : ℝ) : 𝕜) := by
  have h1 : (Aᴴ * A).det = ∑ t : Fin k → Fin N, (∏ j, A (t j) j) * star (A.submatrix t id).det := by
    rw [cb]; refine sum_congr rfl fun t _ => ?_
    rw [← det_conjTranspose, conjTranspose_submatrix]
  have h2 : ∀ σ : Equiv.Perm (Fin k), (Aᴴ * A).det = ∑ t : Fin k → Fin N,
      star (A.submatrix t id).det * (((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ j, A (t (σ j)) j) := by
    intro σ
    let e : (Fin k → Fin N) ≃ (Fin k → Fin N) := ⟨fun t => t ∘ σ, fun t => t ∘ σ.symm,
      fun t => by simp [Function.comp_assoc], fun t => by simp [Function.comp_assoc]⟩
    rw [h1, ← Equiv.sum_comp e]
    refine sum_congr rfl fun t _ => ?_
    show (∏ j, A (t (σ j)) j) * star (A.submatrix (t ∘ σ) id).det = _
    rw [show A.submatrix (t ∘ σ) id = (A.submatrix t id).submatrix σ id from rfl, det_permute]
    simp only [star_mul', star_intCast]
    ring
  have h3 : (k.factorial : 𝕜) * (Aᴴ * A).det = ∑ t : Fin k → Fin N, star (A.submatrix t id).det * (A.submatrix t id).det := by
    calc (k.factorial : 𝕜) * (Aᴴ * A).det = ∑ σ : Equiv.Perm (Fin k), (Aᴴ * A).det := by
          simp [Finset.sum_const, Fintype.card_perm]
      _ = ∑ σ : Equiv.Perm (Fin k), ∑ t : Fin k → Fin N,
          star (A.submatrix t id).det * (((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ j, A (t (σ j)) j) :=
          sum_congr rfl fun σ _ => h2 σ
      _ = _ := by
          rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
          rw [← mul_sum, det_apply' (A.submatrix t id)]; rfl
  have hk : (k.factorial : 𝕜) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [auxiliaryConstruction₅]; push_cast
  rw [eq_div_iff hk, mul_comm, h3]
  refine sum_congr rfl fun t _ => ?_
  rw [RCLike.star_def, RCLike.conj_mul]
theorem gramDet_nonneg (A : Matrix (Fin N) (Fin k) 𝕜) : 0 ≤ auxiliaryConstruction₅ A := by
  unfold auxiliaryConstruction₅; positivity
theorem gramDet_pos_of_minor_ne_zero (A : Matrix (Fin N) (Fin k) 𝕜) (s : Fin k → Fin N) (h : (A.submatrix s id).det ≠ 0) : 0 < auxiliaryConstruction₅ A := by
  unfold auxiliaryConstruction₅
  refine div_pos ?_ (by exact_mod_cast k.factorial_pos)
  exact lt_of_lt_of_le (by positivity) (single_le_sum (f := fun s : Fin k → Fin N => ‖(A.submatrix s id).det‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ s))
theorem gramDet_mul_right (A : Matrix (Fin N) (Fin k) 𝕜) (P : Matrix (Fin k) (Fin k) 𝕜) :
    auxiliaryConstruction₅ (A * P) = ‖P.det‖ ^ 2 * auxiliaryConstruction₅ A := by
  unfold auxiliaryConstruction₅; simp only [minor_mul_right, norm_mul, mul_pow, ← sum_mul]; ring
theorem gramDet_unitary_mul (A : Matrix (Fin N) (Fin k) 𝕜) (U : Matrix (Fin N) (Fin N) 𝕜) (hU : Uᴴ * U = 1) :
    auxiliaryConstruction₅ (U * A) = auxiliaryConstruction₅ A := by
  have := gram_eq (U * A)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, gram_eq] at this
  exact_mod_cast this.symm
theorem gramDet_mul_le₂ (A : Matrix (Fin N) (Fin k) 𝕜) (C : Matrix (Fin N) (Fin N) 𝕜) (e : ℝ)
    (he0 : 0 ≤ e) (he : ∀ a b, ‖C a b‖ ≤ e) : auxiliaryConstruction₅ (C * A) ≤ ((N : ℝ) * e) ^ (2 * k) * auxiliaryConstruction₅ A := by
  set S := ∑ t : Fin k → Fin N, ‖(A.submatrix t id).det‖ ^ 2
  have h1 : ∀ s : Fin k → Fin N, ‖((C * A).submatrix s id).det‖ ^ 2 ≤ e ^ (2 * k) * ((N : ℝ) ^ k * S) := by
    intro s
    have h : ‖((C * A).submatrix s id).det‖ ≤ e ^ k * ∑ t : Fin k → Fin N, ‖(A.submatrix t id).det‖ := by
      rw [minor_mul, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      rw [norm_mul, norm_prod]
      gcongr
      calc ∏ j, ‖C (s j) (t j)‖ ≤ ∏ _j : Fin k, e := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => he _ _)
        _ = e ^ k := by simp
    have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k → Fin N)))
      (f := fun t => ‖(A.submatrix t id).det‖)
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin] at h2
    calc ‖((C * A).submatrix s id).det‖ ^ 2 ≤ (e ^ k * ∑ t : Fin k → Fin N, ‖(A.submatrix t id).det‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = e ^ (2 * k) * (∑ t : Fin k → Fin N, ‖(A.submatrix t id).det‖) ^ 2 := by ring
      _ ≤ _ := by gcongr; exact_mod_cast h2
  unfold auxiliaryConstruction₅
  rw [← mul_div_assoc]
  gcongr
  calc ∑ s : Fin k → Fin N, ‖((C * A).submatrix s id).det‖ ^ 2 ≤ ∑ _s : Fin k → Fin N, e ^ (2 * k) * ((N : ℝ) ^ k * S) :=
        sum_le_sum fun s _ => h1 s
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
end gram
section ultra
variable {F : Type} [NormedField F] [IsUltrametricDist F] {N k : ℕ}
def muF (A : Matrix (Fin N) (Fin k) F) : ℝ := ⨆ s : Fin k → Fin N, ‖(A.submatrix s id).det‖
theorem norm_minor_le_maxMinorNorm (A : Matrix (Fin N) (Fin k) F) (s : Fin k → Fin N) : ‖(A.submatrix s id).det‖ ≤ muF A :=
  le_ciSup (f := fun s : Fin k → Fin N => ‖(A.submatrix s id).det‖) (Finite.bddAbove_range _) s
theorem maxMinorNorm_nonneg (A : Matrix (Fin N) (Fin k) F) : 0 ≤ muF A := Real.iSup_nonneg fun _ => norm_nonneg _
theorem maxMinorNorm_le (A : Matrix (Fin N) (Fin k) F) (c : ℝ) (hc : 0 ≤ c) (h : ∀ s, ‖(A.submatrix s id).det‖ ≤ c) :
    muF A ≤ c := Real.iSup_le h hc
theorem maxMinorNorm_pos (A : Matrix (Fin N) (Fin k) F) (s : Fin k → Fin N) (h : (A.submatrix s id).det ≠ 0) :
    0 < muF A := (norm_pos_iff.2 h).trans_le (norm_minor_le_maxMinorNorm A s)
theorem maxMinorNorm_mul_le (A : Matrix (Fin N) (Fin k) F) (C : Matrix (Fin N) (Fin N) F) (e : ℝ) (he0 : 0 ≤ e)
    (he : ∀ a b, ‖C a b‖ ≤ e) : muF (C * A) ≤ e ^ k * muF A := by
  have h0 := maxMinorNorm_nonneg A
  refine maxMinorNorm_le _ _ (by positivity) fun s => ?_
  rw [minor_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_mul ?_ (norm_minor_le_maxMinorNorm A t) (norm_nonneg _) (by positivity)
  calc ∏ j, ‖C (s j) (t j)‖ ≤ ∏ _j : Fin k, e := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => he _ _)
    _ = e ^ k := by simp
theorem maxMinorNorm_mul_right (A : Matrix (Fin N) (Fin k) F) (P : Matrix (Fin k) (Fin k) F) :
    muF (A * P) = ‖P.det‖ * muF A := by
  unfold muF; simp only [minor_mul_right, norm_mul]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]; simp only [mul_comm]
theorem maxMinorNorm_one : muF (1 : Matrix (Fin N) (Fin N) F) = 1 := by
  refine le_antisymm (maxMinorNorm_le _ _ zero_le_one fun s => ?_) ?_
  · by_cases hs : Function.Injective s
    · have hb : Function.Bijective s := Finite.injective_iff_bijective.1 hs
      rw [show (1 : Matrix (Fin N) (Fin N) F).submatrix s id =
        (1 : Matrix (Fin N) (Fin N) F).submatrix (Equiv.ofBijective s hb) id from rfl, det_permute, det_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective s hb)) with h | h <;> simp [h]
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, s i = s j ∧ i ≠ j := by
        simp only [Function.Injective, not_forall] at hs
        obtain ⟨i, j, h, h'⟩ := hs; exact ⟨i, j, h, h'⟩
      rw [det_zero_of_row_eq hne (funext fun l => by simp only [submatrix_apply]; rw [hij])]; simp
  · simpa using norm_minor_le_maxMinorNorm (1 : Matrix (Fin N) (Fin N) F) id
theorem maxMinorNorm_eq_norm_det (g : Matrix (Fin N) (Fin N) F) : muF g = ‖g.det‖ := by
  have := maxMinorNorm_mul_right (1 : Matrix (Fin N) (Fin N) F) g
  rw [Matrix.one_mul, maxMinorNorm_one, mul_one] at this; exact this
end ultra
end TwistedTraceFormula.C.MinorNorms
end
end
section
open Matrix Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.AdaptedBasis₂
open TwistedTraceFormula.C.MinorNorms
section blk
variable {F : Type} [Field F] {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
theorem blk (G H : Matrix (α ⊕ β) (α ⊕ β) F) (h : G * H = 1) :
    G.toBlocks₁₁.det = G.det * H.toBlocks₂₂.det := by
  have e : G * fromBlocks 1 H.toBlocks₁₂ 0 H.toBlocks₂₂ = fromBlocks G.toBlocks₁₁ 0 G.toBlocks₂₁ 1 := by
    have hG := fromBlocks_toBlocks G
    have hH := fromBlocks_toBlocks H
    rw [← hG, ← hH, fromBlocks_multiply] at h
    have h12 := congrArg toBlocks₁₂ h
    have h22 := congrArg toBlocks₂₂ h
    simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂] at h12 h22
    rw [← fromBlocks_one, ] at h12 h22
    simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂] at h12 h22
    conv_lhs => rw [← hG]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, h12, h22]
  have := congrArg Matrix.det e
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, one_mul, mul_one] at this
  exact this.symm
end blk
variable {N k l : ℕ}
abbrev cM {F : Type} (M : Matrix (Fin N) (Fin k ⊕ Fin l) F) : Matrix (Fin N) (Fin k) F := M.submatrix id Sum.inl
abbrev dL {F : Type} (L : Matrix (Fin k ⊕ Fin l) (Fin N) F) : Matrix (Fin N) (Fin l) F := (L.submatrix Sum.inr id)ᵀ
section field
variable {F : Type} [Field F]
theorem minor_rel (M : Matrix (Fin N) (Fin k ⊕ Fin l) F) (L : Matrix (Fin k ⊕ Fin l) (Fin N) F) (h : M * L = 1)
    (e : Fin k ⊕ Fin l ≃ Fin N) : ((cM M).submatrix (e ∘ Sum.inl) id).det =
      (M.submatrix e id).det * ((dL L).submatrix (e ∘ Sum.inr) id).det := by
  have hG : M.submatrix e id * L.submatrix id e = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, h, submatrix_one_equiv]
  have := blk _ _ hG
  have e2 : (L.submatrix id e).toBlocks₂₂ = ((dL L).submatrix (e ∘ Sum.inr) id)ᵀ := by
    ext i j; rfl
  rw [e2, det_transpose] at this
  exact this
theorem det_ne (M : Matrix (Fin N) (Fin k ⊕ Fin l) F) (L : Matrix (Fin k ⊕ Fin l) (Fin N) F) (h : M * L = 1)
    (e : Fin k ⊕ Fin l ≃ Fin N) : (M.submatrix e id).det ≠ 0 := by
  have hG : M.submatrix e id * L.submatrix id e = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, h, submatrix_one_equiv]
  intro h0
  have := congrArg Matrix.det hG
  rw [det_mul, h0, zero_mul, det_one] at this
  exact zero_ne_one this
end field
theorem ext_l (e0 : Fin k ⊕ Fin l ≃ Fin N) (s : Fin k → Fin N) (hs : Function.Injective s) :
    ∃ e : Fin k ⊕ Fin l ≃ Fin N, e ∘ Sum.inl = s := by
  classical
  have hc : Fintype.card (Fin l) = Fintype.card {x // x ∉ Set.range s} := by
    have h1 := Fintype.card_congr e0
    have h2 := Fintype.card_compl_set (Set.range s)
    have h3 : Fintype.card (Set.range s) = k := by
      rw [Set.card_range_of_injective hs, Fintype.card_fin]
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2 ⊢
    have h4 : Fintype.card {x // x ∉ Set.range s} = Fintype.card ((Set.range s)ᶜ : Set (Fin N)) := by
      exact Fintype.card_congr (Equiv.refl _)
    omega
  refine ⟨(Equiv.sumCongr (Equiv.ofInjective s hs) (Fintype.equivOfCardEq hc)).trans (Equiv.sumCompl _), ?_⟩
  funext i; simp
theorem ext_r (e0 : Fin k ⊕ Fin l ≃ Fin N) (s : Fin l → Fin N) (hs : Function.Injective s) :
    ∃ e : Fin k ⊕ Fin l ≃ Fin N, e ∘ Sum.inr = s := by
  obtain ⟨e, he⟩ := ext_l ((Equiv.sumComm _ _).trans e0) s hs
  exact ⟨(Equiv.sumComm _ _).trans e, he⟩
section nrm
variable {F : Type} [NormedField F]
theorem norm_sub_det (A : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) F) (σ : Equiv.Perm (Fin k ⊕ Fin l)) :
    ‖(A.submatrix σ id).det‖ = ‖A.det‖ := by
  rw [det_permute, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
theorem norm_e (M : Matrix (Fin N) (Fin k ⊕ Fin l) F) (e e0 : Fin k ⊕ Fin l ≃ Fin N) :
    ‖(M.submatrix e id).det‖ = ‖(M.submatrix e0 id).det‖ := by
  have : M.submatrix e id = (M.submatrix e0 id).submatrix (e.trans e0.symm) id := by
    ext i j; simp
  rw [this, norm_sub_det]
theorem minor_norm (M : Matrix (Fin N) (Fin k ⊕ Fin l) F) (L : Matrix (Fin k ⊕ Fin l) (Fin N) F) (h : M * L = 1)
    (e e0 : Fin k ⊕ Fin l ≃ Fin N) : ‖((cM M).submatrix (e ∘ Sum.inl) id).det‖ =
      ‖(M.submatrix e0 id).det‖ * ‖((dL L).submatrix (e ∘ Sum.inr) id).det‖ := by
  rw [minor_rel M L h e, norm_mul, norm_e M e e0]
end nrm
section ultra
variable {F : Type} [NormedField F] [IsUltrametricDist F]
theorem maxMinorNorm_jacobi_complementary_minor (M : Matrix (Fin N) (Fin k ⊕ Fin l) F) (L : Matrix (Fin k ⊕ Fin l) (Fin N) F) (h : M * L = 1)
    (e0 : Fin k ⊕ Fin l ≃ Fin N) : muF (cM M) = ‖(M.submatrix e0 id).det‖ * muF (dL L) := by
  have hd : 0 < ‖(M.submatrix e0 id).det‖ := norm_pos_iff.2 (det_ne M L h e0)
  refine le_antisymm ?_ ?_
  · refine maxMinorNorm_le _ _ (mul_nonneg hd.le (maxMinorNorm_nonneg _)) fun s => ?_
    by_cases hs : Function.Injective s
    · obtain ⟨e, rfl⟩ := ext_l e0 s hs
      rw [minor_norm M L h e e0]
      exact mul_le_mul_of_nonneg_left (norm_minor_le_maxMinorNorm _ _) hd.le
    · obtain ⟨a, b, hab, hne⟩ : ∃ a b, s a = s b ∧ a ≠ b := by
        simpa [Function.Injective] using hs
      rw [det_zero_of_row_eq hne (by ext j; simp [hab]), norm_zero]
      exact mul_nonneg hd.le (maxMinorNorm_nonneg _)
  · rw [← le_div_iff₀' hd]
    refine maxMinorNorm_le _ _ (div_nonneg (maxMinorNorm_nonneg _) hd.le) fun s => ?_
    rw [le_div_iff₀' hd]
    by_cases hs : Function.Injective s
    · obtain ⟨e, rfl⟩ := ext_r e0 s hs
      rw [← minor_norm M L h e e0]
      exact norm_minor_le_maxMinorNorm _ _
    · obtain ⟨a, b, hab, hne⟩ : ∃ a b, s a = s b ∧ a ≠ b := by
        simpa [Function.Injective] using hs
      rw [det_zero_of_row_eq hne (by ext j; simp [hab]), norm_zero, mul_zero]
      exact maxMinorNorm_nonneg _
end ultra
section gram
variable {𝕜 : Type} [RCLike 𝕜]
theorem gramDet_jacobi_complementary_minor (M : Matrix (Fin N) (Fin k ⊕ Fin l) 𝕜) (L : Matrix (Fin k ⊕ Fin l) (Fin N) 𝕜) (h : M * L = 1)
    (h' : L * M = 1) (e0 : Fin k ⊕ Fin l ≃ Fin N) :
    auxiliaryConstruction₅ (cM M) = ‖(M.submatrix e0 id).det‖ ^ 2 * auxiliaryConstruction₅ (dL L) := by
  have hGH : (Mᴴ * M) * (L * Lᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h, Matrix.one_mul, ← conjTranspose_mul, h', conjTranspose_one]
  have := blk _ _ hGH
  have e1 : (Mᴴ * M).toBlocks₁₁ = (cM M)ᴴ * cM M := by
    ext i j; simp [toBlocks₁₁, mul_apply]
  have e2 : (L * Lᴴ).toBlocks₂₂.det = ((dL L)ᴴ * dL L).det := by
    rw [← det_transpose]
    congr 1
    ext i j; simp [toBlocks₂₂, mul_apply, mul_comm]
  have e3 : (Mᴴ * M).det = ((‖(M.submatrix e0 id).det‖ ^ 2 : ℝ) : 𝕜) := by
    have : Mᴴ * M = (M.submatrix e0 id)ᴴ * M.submatrix e0 id := by
      rw [conjTranspose_submatrix, submatrix_mul_equiv]; simp
    rw [this, det_mul, det_conjTranspose]
    simp only [RCLike.star_def, RCLike.conj_mul]
    push_cast; rfl
  rw [e1, e2, e3, gram_eq, gram_eq] at this
  exact_mod_cast this
end gram
section act
variable {F : Type} [Field F]
theorem mL (g : GL (Fin N) F) {M : Matrix (Fin N) (Fin k ⊕ Fin l) F} {L : Matrix (Fin k ⊕ Fin l) (Fin N) F}
    (h : M * L = 1) : ((g⁻¹).val * M) * (L * g.val) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h, Matrix.one_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
theorem lM (g : GL (Fin N) F) {M : Matrix (Fin N) (Fin k ⊕ Fin l) F} {L : Matrix (Fin k ⊕ Fin l) (Fin N) F}
    (h : L * M = 1) : (L * g.val) * ((g⁻¹).val * M) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc g.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul, h]
theorem cM_act (g : GL (Fin N) F) (M : Matrix (Fin N) (Fin k ⊕ Fin l) F) : cM ((g⁻¹).val * M) = (g⁻¹).val * cM M := by
  ext i j; simp [mul_apply]
theorem dL_mul_eq_transpose_mul (g : GL (Fin N) F) (L : Matrix (Fin k ⊕ Fin l) (Fin N) F) : dL (L * g.val) = g.valᵀ * dL L := by
  ext i j; simp [mul_apply, mul_comm]
theorem det_act (g : GL (Fin N) F) (M : Matrix (Fin N) (Fin k ⊕ Fin l) F) (e : Fin k ⊕ Fin l ≃ Fin N) :
    (((g⁻¹).val * M).submatrix e id).det = ((g⁻¹).val).det * (M.submatrix e id).det := by
  have : ((g⁻¹).val * M).submatrix e id = (g⁻¹).val.submatrix e e * M.submatrix e id := by
    rw [submatrix_mul_equiv]
  rw [this, det_mul, det_submatrix_equiv_self]
end act
end TwistedTraceFormula.C.AdaptedBasis₂
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cv
variable {β : Type} [Fintype β] [DecidableEq β] {n : β → ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type} [CommRing A]

def bM (e : (Σ b, Fin (n b)) ≃ ι) (X : ∀ b, Matrix (Fin (n b)) (Fin (n b)) A) : Matrix ι ι A :=
  (blockDiagonal' X).submatrix e.symm e.symm

theorem blockDiagReindex_mul (e : (Σ b, Fin (n b)) ≃ ι) (X Y : ∀ b, Matrix (Fin (n b)) (Fin (n b)) A) :
    bM e (fun b => X b * Y b) = bM e X * bM e Y := by
  simp only [bM]
  rw [Matrix.submatrix_mul_equiv, blockDiagonal'_mul]

theorem blockDiagReindex_one (e : (Σ b, Fin (n b)) ≃ ι) : bM e (fun b => (1 : Matrix (Fin (n b)) (Fin (n b)) A)) = 1 := by
  simp only [bM]
  have : blockDiagonal' (fun b => (1 : Matrix (Fin (n b)) (Fin (n b)) A)) = 1 := blockDiagonal'_one
  rw [this, submatrix_one_equiv]

theorem bM_apply_same_block (e : (Σ b, Fin (n b)) ≃ ι) (X : ∀ b, Matrix (Fin (n b)) (Fin (n b)) A) (b i j) :
    bM e X (e ⟨b, i⟩) (e ⟨b, j⟩) = X b i j := by
  simp [bM, blockDiagonal'_apply]

theorem blockDiagReindex_apply_of_ne (e : (Σ b, Fin (n b)) ≃ ι) (X : ∀ b, Matrix (Fin (n b)) (Fin (n b)) A) {b c : β} (h : b ≠ c) (i j) :
    bM e X (e ⟨b, i⟩) (e ⟨c, j⟩) = 0 := by
  simp [bM, blockDiagonal'_apply, h]

def Psi (e : (Σ b, Fin (n b)) ≃ ι) (g : ∀ b, GL (Fin (n b)) A) : GL ι A :=
  ⟨bM e fun b => (g b).val, bM e fun b => ((g b)⁻¹).val,
    by rw [← blockDiagReindex_mul]; simp [blockDiagReindex_one], by rw [← blockDiagReindex_mul]; simp [blockDiagReindex_one]⟩

theorem Psi_val (e : (Σ b, Fin (n b)) ≃ ι) (g : ∀ b, GL (Fin (n b)) A) : (Psi e g).val = bM e fun b => (g b).val := rfl

theorem Psi_mul (e : (Σ b, Fin (n b)) ≃ ι) (g h : ∀ b, GL (Fin (n b)) A) :
    Psi e (fun b => g b * h b) = Psi e g * Psi e h :=
  Units.ext (by simp only [Psi_val, Units.val_mul, blockDiagReindex_mul])

theorem Psi_map {R : Type} [CommRing R] (f : R →+* A) (e : (Σ b, Fin (n b)) ≃ ι) (g : ∀ b, GL (Fin (n b)) R) :
    GeneralLinearGroup.map f (Psi e g) = Psi e fun b => GeneralLinearGroup.map f (g b) := by
  refine Units.ext (Matrix.ext fun a c => ?_)
  obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨d, j⟩, rfl⟩ := e.surjective c
  show f ((Psi e g).val _ _) = (Psi e _).val _ _
  by_cases h : b = d
  · subst h
    rw [Psi_val, Psi_val, bM_apply_same_block, bM_apply_same_block]; rfl
  · rw [Psi_val, Psi_val, blockDiagReindex_apply_of_ne _ _ h, blockDiagReindex_apply_of_ne _ _ h, map_zero]

theorem blockDiagReindex_injective (e : (Σ b, Fin (n b)) ≃ ι) : Function.Injective (bM (A := A) e) := fun X Y h => by
  funext b; ext i j
  have := congrFun (congrFun h (e ⟨b, i⟩)) (e ⟨b, j⟩)
  rwa [bM_apply_same_block, bM_apply_same_block] at this

theorem exists_bM_eq_of_offBlock_zero (e : (Σ b, Fin (n b)) ≃ ι) (M : Matrix ι ι A) (h : ∀ a c, (e.symm a).1 ≠ (e.symm c).1 → M a c = 0) :
    ∃ X, bM e X = M := by
  refine ⟨fun b => Matrix.of fun i j => M (e ⟨b, i⟩) (e ⟨b, j⟩), Matrix.ext fun a c => ?_⟩
  obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨d, j⟩, rfl⟩ := e.surjective c
  by_cases hb : b = d
  · subst hb
    exact bM_apply_same_block e _ b i j
  · exact (blockDiagReindex_apply_of_ne e _ hb i j).trans (h _ _ (by simpa using hb)).symm

theorem Psi_surj (e : (Σ b, Fin (n b)) ≃ ι) (g : GL ι A) (h1 : ∀ a c, (e.symm a).1 ≠ (e.symm c).1 → g.val a c = 0)
    (h2 : ∀ a c, (e.symm a).1 ≠ (e.symm c).1 → (g⁻¹).val a c = 0) : ∃ g', Psi e g' = g := by
  obtain ⟨X, hX⟩ := exists_bM_eq_of_offBlock_zero e _ h1
  obtain ⟨Y, hY⟩ := exists_bM_eq_of_offBlock_zero e _ h2
  have a1 : (fun b => X b * Y b) = fun b => 1 := blockDiagReindex_injective e (by rw [blockDiagReindex_mul, hX, hY, Units.mul_inv, blockDiagReindex_one])
  have a2 : (fun b => Y b * X b) = fun b => 1 := blockDiagReindex_injective e (by rw [blockDiagReindex_mul, hX, hY, Units.inv_mul, blockDiagReindex_one])
  refine ⟨fun b => ⟨X b, Y b, congrFun a1 b, congrFun a2 b⟩, Units.ext ?_⟩
  rw [Psi_val]
  exact hX

theorem Psi_cont [TopologicalSpace A] [IsTopologicalRing A] (e : (Σ b, Fin (n b)) ≃ ι) : Continuous (Psi (A := A) e) := by
  have key : ∀ (F : (∀ b, GL (Fin (n b)) A) → ∀ b, Matrix (Fin (n b)) (Fin (n b)) A), (∀ b, Continuous fun g => F g b) →
      Continuous fun g => bM e (F g) := fun F hF => by
    refine continuous_matrix fun a c => ?_
    obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨d, j⟩, rfl⟩ := e.surjective c
    by_cases hb : b = d
    · subst hb
      simp only [bM_apply_same_block]
      exact (hF b).matrix_elem i j
    · simp only [blockDiagReindex_apply_of_ne _ _ hb]
      exact continuous_const
  refine Units.continuous_iff.2 ⟨key _ fun b => Units.continuous_val.comp (continuous_apply b), ?_⟩
  exact key (fun g b => ((g b)⁻¹).val) fun b => Units.continuous_val.comp (continuous_inv.comp (continuous_apply b))
end TwistedTraceFormula.C.Cv
end
end
section
open Height
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.C.PluckerMaximum
variable {K : Type} [Field K] {ι : Type}

theorem finite_one_le [NumberField K] [Finite ι] (B : ℝ) :
    {y : ι → K | (∃ s, y s = 1) ∧ mulHeight y ≤ B}.Finite := by
  classical
  refine (Set.Finite.pi (t := fun _ : ι => {z : K | mulHeight₁ z ≤ B})
    fun _ => NumberField.finite_setOfPred_mulHeight₁_le (K := K) B).subset ?_
  rintro y ⟨⟨s, hs⟩, hB⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro t
  rw [mulHeight₁_eq_mulHeight]
  have : (![y t, 1] : Fin 2 → K) = y ∘ ![t, s] := by ext i; fin_cases i <;> simp [hs]
  rw [this]; exact (mulHeight_comp_le _ _).trans hB

open Classical in
def nrm (p : ι → K) : ι → K := if h : ∃ s, p s ≠ 0 then (p h.choose)⁻¹ • p else p

theorem nrm_of (p : ι → K) (h : ∃ s, p s ≠ 0) : nrm p = (p h.choose)⁻¹ • p := by
  classical
  rw [nrm, dif_pos h]

theorem nrm_one (p : ι → K) (h : ∃ s, p s ≠ 0) : ∃ s, nrm p s = 1 :=
  ⟨h.choose, by rw [nrm_of p h, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h.choose_spec]⟩

theorem nrm_height [AdmissibleAbsValues K] [Finite ι] (p : ι → K) (h : ∃ s, p s ≠ 0) :
    mulHeight (nrm p) = mulHeight p := by
  rw [nrm_of p h, mulHeight_smul_eq_mulHeight _ (inv_ne_zero h.choose_spec)]

theorem eq_smul_of_nrm (p p' : ι → K) (h : ∃ s, p s ≠ 0) (h' : ∃ s, p' s ≠ 0) (e : nrm p = nrm p') :
    ∃ c : K, c ≠ 0 ∧ p = c • p' := by
  rw [nrm_of p h, nrm_of p' h'] at e
  refine ⟨p h.choose * (p' h'.choose)⁻¹, mul_ne_zero h.choose_spec (inv_ne_zero h'.choose_spec), ?_⟩
  rw [mul_smul, ← e, smul_smul, mul_inv_cancel₀ h.choose_spec, one_smul]
end PluckerMaximum
end C
end TwistedTraceFormula
end
end
