import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.GaussianSum
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2
open ArtinGaloisProofs.EilenbergZilberSlant

def cnt (A : Finset ℕ) (k : ℕ) : ℕ := (A.filter (· < k)).card

theorem cnt_zero (A : Finset ℕ) : cnt A 0 = 0 := by simp [cnt]

theorem cnt_succ (A : Finset ℕ) (k : ℕ) : cnt A (k + 1) = cnt A k + if k ∈ A then 1 else 0 := by
  unfold cnt
  have : A.filter (· < k + 1) = A.filter (· < k) ∪ A.filter (· = k) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ha, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      exacts [Or.inl ⟨ha, h⟩, Or.inr ⟨ha, h⟩]
    · rintro (⟨ha, h⟩ | ⟨ha, h⟩) <;> exact ⟨ha, by omega⟩
  rw [this, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [Finset.card_eq_one]; exact ⟨k, by ext a; simp; intro rfl; exact h⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro a ha h'; exact h (h' ▸ ha)
  · rw [Finset.disjoint_filter]; intro a _ h1 h2; omega

theorem cnt_le_self (A : Finset ℕ) (k : ℕ) : cnt A k ≤ k := by
  induction k with
  | zero => simp [cnt_zero]
  | succ k ih => rw [cnt_succ]; split_ifs <;> omega

def latticePathOfFinset (q q' : ℕ) (A : Finset ℕ) : Fin (q + q' + 1) → Fin (q + 1) × Fin (q' + 1) := fun k =>
  (⟨min (cnt A k) q, by omega⟩, ⟨min (k.val - cnt A k) q', by omega⟩)

theorem isPath_latticePathOfFinset (q q' : ℕ) (A : Finset ℕ) (hA : A ∈ Finset.powersetCard q (Finset.range (q + q'))) :
    IsGridPath (latticePathOfFinset q q' A) := by
  have hb := fun k hk => path_bounds q q' A hA k hk
  refine ⟨by simp [latticePathOfFinset, cnt_zero], by simp [latticePathOfFinset, cnt_zero], fun k => ?_⟩
  have h1 := hb k.val (by omega)
  have h2 := hb (k.val + 1) (by omega)
  have hs := cnt_succ A k.val
  have hle := cnt_le_self A k.val
  unfold cnt at h1 h2 hs hle
  simp only [latticePathOfFinset, Fin.le_def, Fin.val_castSucc, Fin.val_succ, cnt]
  split_ifs at hs <;> omega

def firstStepSet {n i j : ℕ} (P : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) : Finset ℕ :=
  (Finset.univ.filter (fst' P)).map Fin.valEmbedding

theorem mem_firstStepSet {n i j : ℕ} (P : Fin (n + 1) → Fin (i + 1) × Fin (j + 1)) (a : ℕ) :
    a ∈ firstStepSet P ↔ ∃ h : a < n, fst' P ⟨a, h⟩ := by
  simp only [firstStepSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k.isLt, hk⟩
  · rintro ⟨h, hk⟩; exact ⟨⟨a, h⟩, hk, rfl⟩

theorem firstStep_latticePathOfFinset_iff (q q' : ℕ) (A : Finset ℕ) (hA : A ∈ Finset.powersetCard q (Finset.range (q + q')))
    (k : Fin (q + q')) : fst' (latticePathOfFinset q q' A) k ↔ k.val ∈ A := by
  have h1 := path_bounds q q' A hA k.val (by omega)
  have h2 := path_bounds q q' A hA (k.val + 1) (by omega)
  have hs := cnt_succ A k.val
  unfold cnt at h1 h2 hs
  simp only [fst', latticePathOfFinset, ne_eq, Fin.mk.injEq, Fin.val_castSucc, Fin.val_succ, cnt]
  split_ifs at hs with h <;> simp only [h, iff_true, iff_false] <;> omega

theorem firstStepSet_latticePathOfFinset (q q' : ℕ) (A : Finset ℕ) (hA : A ∈ Finset.powersetCard q (Finset.range (q + q'))) :
    firstStepSet (latticePathOfFinset q q' A) = A := by
  ext a
  rw [mem_firstStepSet]
  constructor
  · rintro ⟨h, hk⟩; exact (firstStep_latticePathOfFinset_iff q q' A hA ⟨a, h⟩).1 hk
  · intro ha
    have : a < q + q' := by
      have := (Finset.mem_powersetCard.1 hA).1 ha; simpa using this
    exact ⟨this, (firstStep_latticePathOfFinset_iff q q' A hA ⟨a, this⟩).2 ha⟩

theorem firstStepSet_mem_powersetCard (q q' : ℕ) (P : Fin (q + q' + 1) → Fin (q + 1) × Fin (q' + 1)) (hP : IsGridPath P) :
    firstStepSet P ∈ Finset.powersetCard q (Finset.range (q + q')) := by
  rw [Finset.mem_powersetCard]
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨h, -⟩ := (mem_firstStepSet P a).1 ha; simpa using h
  · have h := nf_eq (q + q') q q' P rfl hP
    rw [nf, ← Finset.card_filter] at h
    rw [firstStepSet, Finset.card_map]
    exact h

theorem count_firstStepSet (q q' : ℕ) (P : Fin (q + q' + 1) → Fin (q + 1) × Fin (q' + 1)) (hP : IsGridPath P) :
    ∀ k : Fin (q + q' + 1), cnt (firstStepSet P) k.val = (P k).1.val ∧ (P k).1.val + (P k).2.val = k.val := by
  intro k
  induction k using Fin.induction with
  | zero => simp [cnt_zero, hP.1, hP.2.1]
  | succ k ih =>
    have hs := hP.2.2 k
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, cnt_succ]
    obtain ⟨e1, e2⟩ := ih
    obtain ⟨s1, s2, s3⟩ := hs
    have hf : k.val ∈ firstStepSet P ↔ (P k.castSucc).1 ≠ (P k.succ).1 := by
      rw [mem_firstStepSet]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨k.isLt, h⟩⟩
    rw [Fin.le_def] at s1 s2
    by_cases h : k.val ∈ firstStepSet P
    · rw [if_pos h]
      have h' := hf.1 h
      rw [Ne, ← Fin.val_inj] at h'
      omega
    · rw [if_neg h]
      have h' : (P k.castSucc).1 = (P k.succ).1 := by
        by_contra hh; exact h (hf.2 hh)
      rw [← Fin.val_inj] at h'
      omega

theorem latticePathOfFinset_firstStepSet (q q' : ℕ) (P : Fin (q + q' + 1) → Fin (q + 1) × Fin (q' + 1)) (hP : IsGridPath P) :
    latticePathOfFinset q q' (firstStepSet P) = P := by
  funext k
  obtain ⟨h1, h2⟩ := count_firstStepSet q q' P hP k
  have := (P k).1.isLt
  have := (P k).2.isLt
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [latticePathOfFinset] <;> omega

theorem card_inversions_latticePathOfFinset (q q' : ℕ) (A : Finset ℕ) (hA : A ∈ Finset.powersetCard q (Finset.range (q + q'))) :
    ((Finset.range (q + q') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card = pathInversionNumber (latticePathOfFinset q q' A) := by
  have hsub := (Finset.mem_powersetCard.1 hA).1
  have hA' : A = (Finset.range (q + q')).filter (· ∈ A) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨by simpa using hsub h, h⟩, fun h => h.2⟩
  rw [Finset.card_filter, Finset.sum_product, Finset.sdiff_eq_filter, Finset.sum_filter]
  conv_lhs => enter [2, a]; rw [hA', Finset.sum_filter]
  rw [pathInversionNumber, Finset.sum_range]
  simp only [firstStep_latticePathOfFinset_iff q q' A hA]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_range]
  by_cases hk : (k : ℕ) ∈ A
  · simp only [hk, not_true_eq_false, if_false, false_and, and_false]
    simp [hk]
  · rw [if_pos (by simp [hk])]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : (l : ℕ) ∈ A <;> by_cases hkl : k < l <;> simp [hl, hkl, Fin.lt_def] <;> omega

theorem shuffleSumRecursive_holds : ShuffleSumRecursive := by
  intro V V' q q' F f' f
  rw [← gridSlant_eq (q + q') q q' F _ _ rfl, gridSlant]
  refine Finset.sum_nbij' (latticePathOfFinset q q') firstStepSet (fun A hA => ?_) (fun P hP => ?_) (fun A hA => ?_)
    (fun P hP => ?_) (fun A hA => ?_)
  · simp only [gridPaths, Finset.mem_filter, Finset.mem_univ, true_and]
    exact isPath_latticePathOfFinset q q' A hA
  · simp only [gridPaths, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    exact firstStepSet_mem_powersetCard q q' P hP
  · exact firstStepSet_latticePathOfFinset q q' A hA
  · simp only [gridPaths, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    exact latticePathOfFinset_firstStepSet q q' P hP
  · rw [card_inversions_latticePathOfFinset q q' A hA, zsmul_eq_mul]
    push_cast
    congr 2
    congr 1
    funext k
    have hb := path_bounds q q' A hA k.val (by omega)
    simp only [latticePathOfFinset, cnt]
    congr 2 <;> omega

end ArtinGaloisProofs.z6cyc2
