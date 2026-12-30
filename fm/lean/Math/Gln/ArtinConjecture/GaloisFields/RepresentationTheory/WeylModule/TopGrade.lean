import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.LowestWeightVector
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeylModuleTensorBasis
open ArtinGalois.Fam Matrix

variable {L : Type} [Field L] {n : ℕ} {c : Fin n → ℕ} {B : ℕ}

theorem sum_upset {T U : Finset (Fin n)} (hc : T.card = U.card) (hU : ∀ x y, x ∈ U → x ≤ y → y ∈ U)
    (hn : ¬ T ⊆ U) : ∑ x ∈ T, (x : ℕ) < ∑ x ∈ U, (x : ℕ) := by
  have h1 := Finset.card_sdiff_add_card_inter T U
  have h2 := Finset.card_sdiff_add_card_inter U T
  rw [Finset.inter_comm] at h2
  have hd : (T \ U).card = (U \ T).card := by omega
  obtain ⟨x0, hx0T, hx0U⟩ := Finset.not_subset.1 hn
  have hne : (T \ U).Nonempty := ⟨x0, Finset.mem_sdiff.2 ⟨hx0T, hx0U⟩⟩
  have hne2 : (U \ T).Nonempty := by
    rw [← Finset.card_pos, ← hd]
    exact Finset.card_pos.2 hne
  set y0 := (U \ T).min' hne2
  have hy0 : y0 ∈ U \ T := Finset.min'_mem _ _
  have hlt : ∀ x ∈ T \ U, (x : ℕ) < (y0 : ℕ) := by
    intro x hx
    by_contra hle
    push Not at hle
    exact (Finset.mem_sdiff.1 hx).2 (hU y0 x (Finset.mem_sdiff.1 hy0).1 (Fin.le_iff_val_le_val.2 hle))
  have s1 : ∑ x ∈ T \ U, (x : ℕ) < ∑ x ∈ U \ T, (x : ℕ) := by
    calc ∑ x ∈ T \ U, (x : ℕ) < ∑ _x ∈ T \ U, (y0 : ℕ) := Finset.sum_lt_sum_of_nonempty hne hlt
      _ = ∑ _x ∈ U \ T, (y0 : ℕ) := by rw [Finset.sum_const, Finset.sum_const, hd]
      _ ≤ ∑ x ∈ U \ T, (x : ℕ) := Finset.sum_le_sum fun y hy => Finset.min'_le _ _ hy
  have eT : ∑ x ∈ T, (x : ℕ) = ∑ x ∈ T \ U, (x : ℕ) + ∑ x ∈ T ∩ U, (x : ℕ) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T U), Finset.sdiff_union_inter]
  have eU : ∑ x ∈ U, (x : ℕ) = ∑ x ∈ U \ T, (x : ℕ) + ∑ x ∈ T ∩ U, (x : ℕ) := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter U T), Finset.sdiff_union_inter]
  omega

theorem sum_upset_le {T U : Finset (Fin n)} (hc : T.card = U.card) (hU : ∀ x y, x ∈ U → x ≤ y → y ∈ U) :
    ∑ x ∈ T, (x : ℕ) ≤ ∑ x ∈ U, (x : ℕ) := by
  by_cases hs : T ⊆ U
  · rw [Finset.eq_of_subset_of_card_le hs hc.ge]
  · exact (sum_upset hc hU hs).le

theorem ht_split (J : Fin (mm c B) → Fin n) :
    ht J = ∑ β, ∑ p : BlockColumns c B β, ((J (ee c B ⟨β, p⟩) : ℕ)) := by
  unfold ht
  rw [← Equiv.sum_comp (ee c B) (fun q => ((J q : ℕ))), Fintype.sum_sigma]

variable (c B) in
def TopGrade : ℕ := ∑ β : Fin B, ∑ p : BlockColumns c B β, ((p.1 : ℕ))

theorem blk_le (hc : Monotone c) (β : Fin B) (f : BlockColumns c B β → Fin n) (hf : Function.Injective f) :
    ∑ p, ((f p : ℕ)) ≤ ∑ p : BlockColumns c B β, ((p.1 : ℕ)) ∧
    ((∃ p, ¬ ((β : ℕ) < c (f p))) → ∑ p, ((f p : ℕ)) < ∑ p : BlockColumns c B β, ((p.1 : ℕ))) := by
  set U : Finset (Fin n) := Finset.univ.filter (fun i => (β : ℕ) < c i)
  set T : Finset (Fin n) := Finset.univ.image f
  have eT : ∑ p, ((f p : ℕ)) = ∑ x ∈ T, ((x : ℕ)) := by
    rw [Finset.sum_image (fun a _ b _ e => hf e)]
  have eU : ∑ p : BlockColumns c B β, ((p.1 : ℕ)) = ∑ x ∈ U, ((x : ℕ)) :=
    (Finset.sum_subtype U (fun i => by simp [U]) (fun i => ((i : ℕ)))).symm
  have hcard : T.card = U.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_subtype]
  have hU : ∀ x y, x ∈ U → x ≤ y → y ∈ U := by
    intro x y hx hxy
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_of_lt_of_le hx (hc hxy)
  rw [eT, eU]
  refine ⟨sum_upset_le hcard hU, fun ⟨p, hp⟩ => sum_upset hcard hU fun hs => hp ?_⟩
  have := hs (Finset.mem_image_of_mem f (Finset.mem_univ p))
  simpa [U] using this

theorem det_Mb_eq_zero_of_not_injective (A : Matrix (Fin n) (Fin n) L) (J : Fin (mm c B) → Fin n) (β : Fin B)
    (h : ¬ Function.Injective (fun p : BlockColumns c B β => J (ee c B ⟨β, p⟩))) : (BlockMinorMatrix A J β).det = 0 := by
  obtain ⟨p1, p2, he, hne⟩ := Function.not_injective_iff.1 h
  refine Matrix.det_zero_of_row_eq hne ?_
  funext q
  simp only [BlockMinorMatrix]
  rw [show J (ee c B ⟨β, p1⟩) = J (ee c B ⟨β, p2⟩) from he]

theorem blockMinorProduct_eq_one_mul_prod_of_topGrade (hc : Monotone c) (J : Fin (mm c B) → Fin n) (hJ : ht J = TopGrade c B) (A : Matrix (Fin n) (Fin n) L) :
    BlockMinorProduct A J = BlockMinorProduct 1 J * ∏ β, (BlockSubmatrix (c := c) (B := B) A β).det := by
  by_cases hgood : ∀ β (p : BlockColumns c B β), (β : ℕ) < c (J (ee c B ⟨β, p⟩))
  · exact blockMinorProduct_eq_one_mul_prod A J fun β p q hn => absurd (hgood β p) hn
  · push Not at hgood
    obtain ⟨β0, p0, hp0⟩ := hgood
    by_cases hinj : ∀ β, Function.Injective (fun p : BlockColumns c B β => J (ee c B ⟨β, p⟩))
    · exfalso
      have hlt : ht J < TopGrade c B := by
        rw [ht_split, TopGrade]
        refine Finset.sum_lt_sum (fun β _ => (blk_le hc β _ (hinj β)).1) ⟨β0, Finset.mem_univ _, ?_⟩
        exact (blk_le hc β0 _ (hinj β0)).2 ⟨p0, by simpa using hp0⟩
      omega
    · push Not at hinj
      obtain ⟨β1, hβ1⟩ := hinj
      have h0 : ∀ A' : Matrix (Fin n) (Fin n) L, BlockMinorProduct A' J = 0 := fun A' =>
        Finset.prod_eq_zero (Finset.mem_univ β1) (det_Mb_eq_zero_of_not_injective A' J β1 hβ1)
      rw [h0, h0, zero_mul]

theorem eq_topGrade_of_blockMinorProduct_one_ne_zero (hc : Monotone c) (J : Fin (mm c B) → Fin n) (h : BlockMinorProduct (1 : Matrix (Fin n) (Fin n) L) J ≠ 0) :
    ht J = TopGrade c B := by
  have hb : ∀ β, (BlockMinorMatrix (1 : Matrix (Fin n) (Fin n) L) J β).det ≠ 0 := fun β =>
    (Finset.prod_ne_zero_iff.1 h) β (Finset.mem_univ _)
  have hinj : ∀ β, Function.Injective (fun p : BlockColumns c B β => J (ee c B ⟨β, p⟩)) := fun β => by
    by_contra hn
    exact hb β (det_Mb_eq_zero_of_not_injective 1 J β hn)
  have hin : ∀ β (p : BlockColumns c B β), (β : ℕ) < c (J (ee c B ⟨β, p⟩)) := by
    intro β p
    by_contra hn
    refine hb β (Matrix.det_eq_zero_of_row_eq_zero p fun q => ?_)
    simp only [BlockMinorMatrix]
    rw [Matrix.one_apply_ne]
    intro e
    exact hn (e ▸ q.2)
  rw [ht_split, TopGrade]
  refine Finset.sum_congr rfl fun β _ => ?_
  set U : Finset (Fin n) := Finset.univ.filter (fun i => (β : ℕ) < c i)
  set f := fun p : BlockColumns c B β => J (ee c B ⟨β, p⟩)
  have eT : ∑ p, ((f p : ℕ)) = ∑ x ∈ Finset.univ.image f, ((x : ℕ)) := by
    rw [Finset.sum_image (fun a _ b _ e => hinj β e)]
  have eU : ∑ p : BlockColumns c B β, ((p.1 : ℕ)) = ∑ x ∈ U, ((x : ℕ)) :=
    (Finset.sum_subtype U (fun i => by simp [U]) (fun i => ((i : ℕ)))).symm
  have hsub : Finset.univ.image f ⊆ U := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hx
    simpa [U] using hin β p
  have hcard : (Finset.univ.image f).card = U.card := by
    rw [Finset.card_image_of_injective _ (hinj β), Finset.card_univ, Fintype.card_subtype]
  show ∑ p, ((f p : ℕ)) = _
  rw [eT, eU, Finset.eq_of_subset_of_card_le hsub hcard.ge]

end ArtinGaloisProofs.WeylModuleTensorBasis
