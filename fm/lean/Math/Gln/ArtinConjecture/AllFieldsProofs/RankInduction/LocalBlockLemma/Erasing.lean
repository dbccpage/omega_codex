import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalErasing.EraseEntries

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.BlockCountTangentBound
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix ArtinAllFieldsProofs.LocalErasingSmoothness
open scoped Classical

def bi (Z : Set ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, if j ∈ Z then 1 else 0

theorem bi_succ (Z : Set ℕ) (k : ℕ) : bi Z (k + 1) = bi Z k + if k ∈ Z then 1 else 0 := Finset.sum_range_succ _ _

theorem bi_mono (Z : Set ℕ) {i k : ℕ} (h : i ≤ k) : bi Z i ≤ bi Z k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [bi_succ]; split_ifs <;> omega

theorem bi_eq_iff (Z : Set ℕ) {i k : ℕ} (h : i ≤ k) : bi Z i = bi Z k ↔ ∀ j, i ≤ j → j < k → j ∉ Z := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨fun _ j h1 h2 => absurd h2 (by omega), fun _ => rfl⟩
  | succ k hik ih =>
    rw [bi_succ]
    constructor
    · intro e j h1 h2
      have := bi_mono Z hik
      by_cases hk : k ∈ Z
      · rw [if_pos hk] at e; omega
      · rw [if_neg hk, add_zero] at e
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
        · exact ih.1 e j h1 h2
        · exact hk
    · intro H
      have hk : k ∉ Z := H k hik (Nat.lt_succ_self k)
      rw [if_neg hk, add_zero]
      exact ih.2 fun j h1 h2 => H j h1 (by omega)

theorem across_iff_ne (Z : Set ℕ) (i k : ℕ) : Across Z i k ↔ bi Z i ≠ bi Z k := by
  rcases le_total i k with h | h
  · rw [Ne, bi_eq_iff Z h]
    constructor
    · rintro ⟨j, hj, e⟩ H
      exact H j (by by_contra c; have := e.2 (by omega); omega) (by by_contra c; have := e.1; omega) hj
    · intro H
      push Not at H
      obtain ⟨j, h1, h2, hj⟩ := H
      exact ⟨j, hj, by constructor <;> intro <;> omega⟩
  · rw [Ne, eq_comm, bi_eq_iff Z h]
    constructor
    · rintro ⟨j, hj, e⟩ H
      exact H j (by by_contra c; have := e.2 (by omega); omega) (by by_contra c; have := e.2; omega) hj
    · intro H
      push Not at H
      obtain ⟨j, h1, h2, hj⟩ := H
      exact ⟨j, hj, by constructor <;> intro <;> omega⟩

def Lo (b : Bool) (x z : ℕ) : Prop := if b then z < x else x < z

theorem lo_split {b : Bool} {x z : ℕ} (h : Lo b x z) (w : ℕ) : Lo b x w ∨ Lo b w z := by
  cases b <;> simp only [Lo, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

theorem lo_same {b : Bool} {x z w : ℕ} (h : x = z) (hw : w ≠ x) : Lo b x w ∨ Lo b w z := by
  cases b <;> simp only [Lo, Bool.false_eq_true, ↓reduceIte] <;> omega

variable {n : ℕ} {R : Type} [CommRing R]

theorem lo_out {Z : Set ℕ} {b : Bool} {i k : Fin (n + 1)} (h : Lo b (bi Z i) (bi Z k)) : Out b i k := by
  rw [out_iff]
  cases b <;> simp only [Lo, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · by_contra c; have := bi_mono Z (i := k.1) (k := i.1) (by omega); omega
  · by_contra c; have := bi_mono Z (i := i.1) (k := k.1) (by omega); omega

theorem lo_ne {b : Bool} {x z : ℕ} (h : Lo b x z) : x ≠ z := by
  cases b <;> simp only [Lo, Bool.false_eq_true, ↓reduceIte] at h <;> omega

def IsTriangularAcrossBlocks (b : Bool) (Z : Set ℕ) (y : Mat n R) : Prop := ∀ i k, Out b i k → Across Z i k → y i k = 0

theorem IsTriangularAcrossBlocks.zero {b : Bool} {Z : Set ℕ} {y : Mat n R} (h : IsTriangularAcrossBlocks b Z y) {i k : Fin (n + 1)}
    (l : Lo b (bi Z i) (bi Z k)) : y i k = 0 :=
  h i k (lo_out l) ((across_iff_ne Z i k).2 (lo_ne l))

theorem blockTri_of_tri {b : Bool} {y : Mat n R} (h : Tri b y) (Z : Set ℕ) : IsTriangularAcrossBlocks b Z y := fun i k o _ => h i k o

theorem eraseMat_apply_of_ne {Z : Set ℕ} {y : Mat n R} {i k : Fin (n + 1)} (h : bi Z i ≠ bi Z k) : eraseEntriesAcross Z y i k = 0 := by
  simp [eraseEntriesAcross, (across_iff_ne Z i k).2 h]

theorem eraseMat_apply_of_eq {Z : Set ℕ} {y : Mat n R} {i k : Fin (n + 1)} (h : bi Z i = bi Z k) : eraseEntriesAcross Z y i k = y i k := by
  have : ¬ Across Z i k := fun a => (across_iff_ne Z i k).1 a h
  simp [eraseEntriesAcross, this]

theorem blockTri_eraseMat {b : Bool} (Z : Set ℕ) (y : Mat n R) : IsTriangularAcrossBlocks b Z (eraseEntriesAcross Z y) := fun i k _ a => by
  simp [eraseEntriesAcross, a]

theorem zero_or {b : Bool} {Z : Set ℕ} {y y' : Mat n R} (hy : IsTriangularAcrossBlocks b Z y) (hy' : IsTriangularAcrossBlocks b Z y') {i k : Fin (n + 1)}
    (l : Lo b (bi Z i) (bi Z k)) (m : Fin (n + 1)) : y i m = 0 ∨ y' m k = 0 := by
  rcases lo_split l (bi Z m) with o | o
  exacts [.inl (hy.zero o), .inr (hy'.zero o)]

theorem same_or {b : Bool} {Z : Set ℕ} {y y' : Mat n R} (hy : IsTriangularAcrossBlocks b Z y) (hy' : IsTriangularAcrossBlocks b Z y') {i k : Fin (n + 1)}
    (e : bi Z i = bi Z k) (m : Fin (n + 1)) :
    (eraseEntriesAcross Z y i m = y i m ∧ eraseEntriesAcross Z y' m k = y' m k) ∨ (y i m = 0 ∧ eraseEntriesAcross Z y i m = 0) ∨ (y' m k = 0 ∧ eraseEntriesAcross Z y' m k = 0) := by
  by_cases hm : bi Z m = bi Z i
  · exact .inl ⟨eraseMat_apply_of_eq hm.symm, eraseMat_apply_of_eq (hm.trans e)⟩
  · rcases lo_same (b := b) e hm with o | o
    · exact .inr (.inl ⟨hy.zero o, eraseMat_apply_of_ne (lo_ne o)⟩)
    · exact .inr (.inr ⟨hy'.zero o, eraseMat_apply_of_ne (lo_ne o)⟩)

theorem omul_eraseMat_of_blockTri {b : Bool} {Z : Set ℕ} {y y' : Mat n R} (hy : IsTriangularAcrossBlocks b Z y) (hy' : IsTriangularAcrossBlocks b Z y') (t : Fin n → R) :
    triangularAlgebraMul t (eraseEntriesAcross Z y) (eraseEntriesAcross Z y') = eraseEntriesAcross Z (triangularAlgebraMul t y y') := by
  ext i k
  by_cases e : bi Z i = bi Z k
  · rw [eraseMat_apply_of_eq e]
    simp only [triangularAlgebraMul, of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases same_or hy hy' e m with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ <;> simp [a, c]
  · rw [eraseMat_apply_of_ne e]
    simp only [triangularAlgebraMul, of_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : bi Z i = bi Z m
    · rw [eraseMat_apply_of_ne (y := y') (fun h => e (hm.trans h)), mul_zero]
    · rw [eraseMat_apply_of_ne (y := y) hm, mul_zero, zero_mul]

theorem det_eq_of_blocks {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] (f : ι → ℕ) (b : Bool)
    {M M' : Matrix ι ι S} (hM : ∀ i k, Lo b (f i) (f k) → M i k = 0) (hM' : ∀ i k, Lo b (f i) (f k) → M' i k = 0)
    (d : ∀ i k, f i = f k → M i k = M' i k) : M.det = M'.det := by
  cases b
  · let g : ι → ℕᵒᵈ := fun i => OrderDual.toDual (f i)
    have bt : ∀ {N : Matrix ι ι S}, (∀ i k, Lo false (f i) (f k) → N i k = 0) → N.BlockTriangular g :=
      fun {N} h i k lt => h i k (by simpa [Lo, g] using lt)
    rw [(bt (N := M) hM).det, (bt (N := M') hM').det]
    refine Finset.prod_congr rfl fun a _ => congrArg det (Matrix.ext fun i k => ?_)
    exact d _ _ (OrderDual.toDual.injective (i.2.trans k.2.symm))
  · have bt : ∀ {N : Matrix ι ι S}, (∀ i k, Lo true (f i) (f k) → N i k = 0) → N.BlockTriangular f :=
      fun {N} h i k lt => h i k (by simpa [Lo] using lt)
    rw [(bt (N := M) hM).det, (bt (N := M') hM').det]
    refine Finset.prod_congr rfl fun a _ => congrArg det (Matrix.ext fun i k => ?_)
    exact d _ _ (i.2.trans k.2.symm)

theorem det_toMat_eraseMat_of_blockTri {b : Bool} {Z : Set ℕ} {y : Mat n R} (hy : IsTriangularAcrossBlocks b Z y) (t : Fin n → R) :
    (toMat t (eraseEntriesAcross Z y)).det = (toMat t y).det :=
  det_eq_of_blocks (fun i : Fin (n + 1) => bi Z i) b
    (fun i k l => by simp [toMat, eraseMat_apply_of_ne (y := y) (lo_ne l)])
    (fun i k l => by simp [toMat, hy.zero l])
    (fun i k e => by simp [toMat, eraseMat_apply_of_eq (y := y) e])

theorem minor_eraseMat_of_blockTri {b : Bool} {Z : Set ℕ} {y : Mat n R} (hy : IsTriangularAcrossBlocks b Z y) (t : Fin n → R) (j : Fin n) :
    minor t j (eraseEntriesAcross Z y) = minor t j y :=
  det_eq_of_blocks (fun i : {i : Fin (n + 1) // (j : ℕ) < i} => bi Z i.1) b
    (fun i k l => by simp [Gal.blk, toMat, eraseMat_apply_of_ne (y := y) (lo_ne l)])
    (fun i k l => by simp [Gal.blk, toMat, hy.zero l])
    (fun i k e => by simp [Gal.blk, toMat, eraseMat_apply_of_eq (y := y) e])

theorem defect_eraseMat_of_blockTri {b : Bool} {Z : Set ℕ} {y y' : Mat n R} (hy : IsTriangularAcrossBlocks b Z y) (hy' : IsTriangularAcrossBlocks b Z y') (t : Fin n → R)
    (j : Fin n) : defect t j (eraseEntriesAcross Z y) (eraseEntriesAcross Z y') = defect t j y y' := by
  have hE := blockTri_eraseMat (n := n) (b := b) Z y
  have hE' := blockTri_eraseMat (n := n) (b := b) Z y'
  have mz : ∀ {u u' : Mat n R}, IsTriangularAcrossBlocks b Z u → IsTriangularAcrossBlocks b Z u' → ∀ i k : {i : Fin (n + 1) // (j : ℕ) < i},
      Lo b (bi Z i.1) (bi Z k.1) → (Gal.blk t j u * Gal.blk t j u') i k = 0 ∧ cross t j u u' i k = 0 := by
    intro u u' hu hu' i k l
    constructor
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rcases zero_or hu hu' l m.1 with a | a <;> simp [Gal.blk, toMat, a]
    · simp only [cross, of_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rcases zero_or hu hu' l m with a | a <;> simp [a]
  have key : (Matrix.of fun i k => Polynomial.C ((Gal.blk t j (eraseEntriesAcross Z y) * Gal.blk t j (eraseEntriesAcross Z y')) i k) +
      Polynomial.X * Polynomial.C (cross t j (eraseEntriesAcross Z y) (eraseEntriesAcross Z y') i k)).det =
      (Matrix.of fun i k => Polynomial.C ((Gal.blk t j y * Gal.blk t j y') i k) +
      Polynomial.X * Polynomial.C (cross t j y y' i k)).det := by
    refine det_eq_of_blocks (S := Polynomial R) (fun i : {i : Fin (n + 1) // (j : ℕ) < i} => bi Z i.1) b
      (fun i k l => ?_) (fun i k l => ?_) fun i k e => ?_
    · obtain ⟨a, c⟩ := mz hE hE' i k l; simp [a, c]
    · obtain ⟨a, c⟩ := mz hy hy' i k l; simp [a, c]
    · simp only [of_apply]
      have h1 : (Gal.blk t j (eraseEntriesAcross Z y) * Gal.blk t j (eraseEntriesAcross Z y')) i k = (Gal.blk t j y * Gal.blk t j y') i k := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases same_or hy hy' e m.1 with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ <;> simp [Gal.blk, toMat, a, c]
      have h2 : cross t j (eraseEntriesAcross Z y) (eraseEntriesAcross Z y') i k = cross t j y y' i k := by
        simp only [cross, of_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases same_or hy hy' e m with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ <;> simp [a, c]
      rw [h1, h2]
  simp only [defect, detDifferenceQuotient]
  rw [key]

theorem isHom_erase_b {G : Type} [Group G] [TopologicalSpace G] {t : Fin n → R} {x : G → El n R} (h : IsHom t x)
    {b : Bool} {Z : Set ℕ} (tri : ∀ g, IsTriangularAcrossBlocks b Z (x g).y) : IsHom t fun g => (⟨eraseEntriesAcross Z (x g).y, (x g).e⟩ : El n R) where
  one := by
    rw [h.one]
    exact El.ext (eraseMat_one Z) rfl
  mul g g' := by
    rw [h.mul]
    refine El.ext ?_ (funext fun j => ?_)
    · exact (omul_eraseMat_of_blockTri (tri g) (tri g') t).symm
    · simp only [groupLaw₂]
      rw [defect_eraseMat_of_blockTri (tri g) (tri g'), minor_eraseMat_of_blockTri (tri g), minor_eraseMat_of_blockTri (tri g')]
  cont a := by
    rcases a with ⟨i, k⟩ | j
    · by_cases c : Across Z i k
      · have ne : i ≠ k := fun e => not_across_self' Z i (by rw [e] at c ⊢; exact c)
        have : (fun g => ElementCoordinate.val (⟨eraseEntriesAcross Z (x g).y, (x g).e⟩ : El n R) (.y i k)) = fun _ => 0 := by
          funext g; simp [ElementCoordinate.val, eraseEntriesAcross, c, ne]
        rw [this]; exact IsCont.const 0
      · have : (fun g => ElementCoordinate.val (⟨eraseEntriesAcross Z (x g).y, (x g).e⟩ : El n R) (.y i k)) = fun g => ElementCoordinate.val (x g) (.y i k) := by
          funext g; simp [ElementCoordinate.val, eraseEntriesAcross, c]
        rw [this]; exact h.cont _
    · exact h.cont (.e j)

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem isLoc_erase_b {P : Loc F n R} (h : IsLoc P) (Z : WildPrime F → Set ℕ) (tri : ∀ v g, IsTriangularAcrossBlocks (up v.1) (Z v) (P.c v g).y) :
    IsLoc (eraseP Z P) where
  chr := h.chr
  comp v := isHom_erase_b (h.comp v) (tri v)
  tors v g hg := by
    obtain ⟨d, a⟩ := h.tors v g hg
    refine ⟨?_, fun j => ?_⟩
    · show (toMat P.t (eraseEntriesAcross (Z v) (P.c v g).y)).det = 1
      rw [det_toMat_eraseMat_of_blockTri (tri v g)]; exact d
    · have := a j
      simp only [El.a] at this ⊢
      show minor P.t j (eraseEntriesAcross (Z v) (P.c v g).y) - P.t j * (P.c v g).e j = 1
      rw [minor_eraseMat_of_blockTri (tri v g)]; exact this

end ArtinAllFieldsProofs.BlockCountTangentBound
