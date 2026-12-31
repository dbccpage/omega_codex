import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

open Module Function

theorem LinearIndepOn.exists_extension_of_span_eq {K V ι α : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype α] {v : ι → V} {W : Submodule K V} [Module.Finite K W] {s : Set ι}
    (hs : LinearIndepOn K v s) (spans : Submodule.span K (Set.range v) = W)
    (card_eq : Fintype.card α = finrank K W) : ∃ p : α → ι, s ⊆ Set.range p ∧
      LinearIndependent K (v ∘ p) ∧ Submodule.span K (Set.range (v ∘ p)) = W := by
  obtain ⟨b, -, subset : s ⊆ b, le, independent : LinearIndepOn K v b⟩ :=
    exists_linearIndepOn_extension hs s.subset_univ
  have span_eq : Submodule.span K (Set.range fun x : b ↦ v x) = W := by
    rw [← spans, ← Set.image_eq_range, ← Set.image_univ]
    exact Submodule.span_eq_span ((Set.image_mono b.subset_univ).trans Submodule.subset_span) le
  let basis : Basis b K W := (Basis.span independent).map (.ofEq _ _ span_eq)
  let numbering : α ≃ b :=
    (Fintype.equivFinOfCardEq card_eq).trans ((finBasis K W).indexEquiv basis)
  let p : α → ι := Subtype.val ∘ numbering
  have range_eq : Set.range p = b := by simp [p]
  refine ⟨p, subset.trans range_eq.ge, independent.comp _ numbering.injective, ?_⟩
  rwa [Set.range_comp, range_eq, Set.image_eq_range]

theorem exists_linearIndependent_comp_of_span_eq {K V ι α : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype α] {v : ι → V} {W : Submodule K V} [Module.Finite K W]
    (spans : Submodule.span K (Set.range v) = W) (card_eq : Fintype.card α = finrank K W) :
    ∃ p : α → ι, LinearIndependent K (v ∘ p) ∧ Submodule.span K (Set.range (v ∘ p)) = W :=
  ((linearIndepOn_empty K v).exists_extension_of_span_eq spans card_eq).imp fun _ ↦ (·.2)

open Set in
theorem Submodule.exists_span_image_le {K V τ : Type*} [Field K] [Fintype τ] {A : Set V}
    {a : V} (ha : a ∈ A)
    (ψ : V → τ → K) : ∃ v : τ → V, (∀ b, v b ∈ A) ∧ span K (ψ '' A) ≤ span K (range (ψ ∘ v)) := by
  obtain ⟨b, mem, spans, -⟩ := exists_fun_fin_finrank_span_eq K (ψ '' A)
  choose v hv eq using mem
  obtain ⟨i⟩ : Nonempty (Fin (finrank K (span K (ψ '' A))) ↪ τ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (span K (ψ '' A)).finrank_le)
  let w : τ → A := Function.extend i (fun n ↦ ⟨v n, hv n⟩) fun _ ↦ ⟨a, ha⟩
  have among (n) : b n ∈ range (ψ ∘ (w ·)) := ⟨i n, by simp [w, i.injective.extend_apply, eq]⟩
  exact ⟨(w ·), fun b ↦ (w b).2, spans.ge.trans (span_mono (range_subset_iff.2 among))⟩

theorem MultilinearMap.map_mem_of_mem_span {R κ M N : Type*} [CommRing R] [Fintype κ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : MultilinearMap R (fun _ : κ ↦ M) N) {G : κ → Set M} {W : Submodule R N}
    (hG : ∀ x, (∀ k, x k ∈ G k) → f x ∈ W) {y : κ → M}
    (hy : ∀ k, y k ∈ Submodule.span R (G k)) : f y ∈ W := by
  classical
  choose n c g eq using fun k ↦ Submodule.mem_span_set'.1 (hy k)
  rw [← funext eq, f.map_sum]
  refine sum_mem fun r _ ↦ ?_
  rw [f.map_smul_univ]
  exact W.smul_mem _ (hG _ fun k ↦ (g k (r k)).2)

namespace Matrix

variable {α ι K R : Type*} [Fintype ι] [Field K] [CommRing R]

section Maximal

variable [DecidableEq ι]

theorem injective_of_det_submatrix_ne_zero {N : Matrix ι α R} {J : ι → α}
    (ne : (N.submatrix id J).det ≠ 0) : J.Injective := by
  intro a a' eq
  by_contra distinct
  exact ne (det_zero_of_column_eq distinct fun _ ↦ by simp [eq])

theorem exists_det_ne_zero_of_span_eq_top {g : α → ι → K}
    (span_eq : Submodule.span K (Set.range g) = ⊤) : ∃ p : ι → α, (of fun i ↦ g (p i)).det ≠ 0 := by
  obtain ⟨p, independent, -⟩ := exists_linearIndependent_comp_of_span_eq (α := ι) span_eq (by simp)
  exact ⟨p, ((isUnit_iff_isUnit_det _).1 (linearIndependent_row_iff_isUnit.1 independent)).ne_zero⟩

theorem exists_submatrix_id_det_ne_zero {A : Matrix α ι K} (hA : Injective A.mulVec) :
    ∃ τ : ι → α, (A.submatrix τ id).det ≠ 0 :=
  exists_det_ne_zero_of_span_eq_top
    (span_flip_eq_top_iff_linearIndependent.2 (mulVec_injective_iff.1 hA))

theorem _root_.linearIndependent_iff_exists_det_ne_zero {v : ι → α → K} :
    LinearIndependent K v ↔ ∃ r : ι → α, (of fun i j ↦ v i (r j)).det ≠ 0 := by
  refine ⟨fun independent ↦ ?_, fun ⟨r, det_ne⟩ ↦
    (linearIndependent_rows_of_det_ne_zero det_ne).of_comp (LinearMap.funLeft K K r)⟩
  obtain ⟨r, det_ne⟩ :=
    exists_det_ne_zero_of_span_eq_top (span_flip_eq_top_iff_linearIndependent.2 independent)
  exact ⟨r, by rwa [← det_transpose]⟩

theorem exists_forall_mem_det_ne_zero {A : Matrix α ι K} {B : Matrix ι ι K} {S : ι → Set α}
    (ne : B.det ≠ 0) (implied : ∀ i x, (∀ a ∈ S i, A a ⬝ᵥ x = 0) → B i ⬝ᵥ x = 0) :
    ∃ p : ι → α, (∀ i, p i ∈ S i) ∧ (A.submatrix p id).det ≠ 0 := by
  have mem (i) : B i ∈ Submodule.span K (A '' S i) := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun φ hφ ↦ ?_
    obtain ⟨x, rfl⟩ := (dotProductEquiv K ι).surjective φ
    have zero (a) (ha : a ∈ S i) : x ⬝ᵥ A a = 0 :=
      (Submodule.mem_dualAnnihilator _).1 hφ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    simp only [dotProductEquiv_apply_apply, dotProduct_comm x] at zero ⊢
    exact implied i x zero
  contrapose! ne
  refine detRowAlternating.toMultilinearMap.map_mem_of_mem_span (W := ⊥) (fun C hC ↦ ?_) mem
  choose p hp eq using hC
  exact funext eq ▸ ne p hp

end Maximal

theorem le_rank_iff_exists_submatrix_det_ne_zero {A : Matrix α ι K} {r : ℕ} :
    r ≤ A.rank ↔ ∃ (row : Fin r → α) (col : Fin r → ι), (A.submatrix row col).det ≠ 0 := by
  refine ⟨fun le ↦ ?_, fun ⟨row, col, h⟩ ↦ by
    simpa [rank_of_det_ne_zero h] using rank_submatrix_le A row col⟩
  have := FiniteDimensional.span_of_finite K (Set.finite_range A.col)
  obtain ⟨col, independent, -⟩ := exists_linearIndependent_comp_of_span_eq (K := K) (v := A.col)
    rfl ((Fintype.card_fin _).trans A.rank_eq_finrank_span_cols)
  obtain ⟨row, det_ne⟩ :=
    exists_submatrix_id_det_ne_zero (A := A.submatrix id (col ∘ Fin.castLE le))
    (mulVec_injective_iff.2 (independent.comp _ (Fin.castLE_injective le)))
  exact ⟨row, _, det_ne⟩

theorem rank_le_ncard_range_col (A : Matrix α ι K) : A.rank ≤ (Set.range A.col).ncard := by
  rw [rank_eq_finrank_span_cols]
  exact finrank_span_le_ncard _ (Set.finite_range _)

theorem exists_linearIndependent_submatrix (A : Matrix α ι K) :
    ∃ r ≤ Fintype.card ι, ∃ ρ : Fin r → α,
      LinearIndependent K (A.row ∘ ρ) ∧ ∀ x, A.submatrix ρ id *ᵥ x = 0 → A *ᵥ x = 0 := by
  let V := Submodule.span K (Set.range A.row)
  obtain ⟨ρ, independent, spans : Submodule.span K (Set.range (A.row ∘ ρ)) = V⟩ :=
    exists_linearIndependent_comp_of_span_eq rfl (Fintype.card_fin (finrank K V))
  refine ⟨_, by simpa using V.finrank_le, ρ, independent, fun x hx ↦ funext fun i ↦ ?_⟩
  have orthogonal : V ≤ ((dotProductBilin K K).flip x).ker :=
    spans.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 (congrFun hx)))
  exact orthogonal (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_leftInverse_of_injOn [Fintype α] {V : Submodule K (ι → K)} {A : Matrix α ι K}
    (injOn : Set.InjOn A.mulVec V) : ∃ C : Matrix ι α K, ∀ a ∈ V, C *ᵥ A *ᵥ a = a := by
  classical
  obtain ⟨l, left⟩ := (A.mulVecLin ∘ₗ V.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 injOn.injective)
  refine ⟨LinearMap.toMatrix' (V.subtype ∘ₗ l), fun a ha ↦ ?_⟩
  simpa [-mulVec_mulVec] using congr(($left ⟨a, ha⟩).1)

end Matrix
