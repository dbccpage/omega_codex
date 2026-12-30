import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.ErasingSubstitution
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.Points

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalErasingSmoothness
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R : Type} [CommRing R]

def eraseEntriesAcross (Z : Set ℕ) (y : Mat n R) : Mat n R := .of fun i k => if Across Z i k then 0 else y i k

def eraseP (Z : WildPrime F → Set ℕ) (P : Loc F n R) : Loc F n R :=
  { P with c := fun v g => ⟨eraseEntriesAcross (Z v) (P.c v g).y, (P.c v g).e⟩ }

variable (O : Type) [CommRing O] [IsScal p O]

theorem eraseLoc_eq (Z : WildPrime F → Set ℕ) : ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z = eraseP Z (uL O F n) := rfl

variable {O}

theorem eraseP_map {R' : Type} [CommRing R'] (Z : WildPrime F → Set ℕ) (P : Loc F n R) (f : R →+* R') :
    (eraseP Z P).map f = eraseP Z (P.map f) := by
  simp only [eraseP, Loc.map, El.map, eraseEntriesAcross]
  congr
  funext v g
  congr 1
  ext i k
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp


def Tri (b : Bool) (y : Mat n R) : Prop := ∀ i k, Out b i k → y i k = 0

theorem out_iff {b : Bool} {i k : Fin (n + 1)} : Out b i k ↔ if b then k.1 < i.1 else i.1 < k.1 := by
  show (if b = true then k < i else i < k) ↔ _
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact Iff.rfl

theorem across_split {Z : Set ℕ} {b : Bool} {i m k : Fin (n + 1)} (h1 : ¬ Out b i m) (h2 : ¬ Out b m k) :
    Across Z i k ↔ Across Z i m ∨ Across Z m k := by
  rw [out_iff] at h1 h2
  have h : (i.1 ≤ m.1 ∧ m.1 ≤ k.1) ∨ (k.1 ≤ m.1 ∧ m.1 ≤ i.1) := by cases b <;> simp at h1 h2 <;> omega
  constructor
  · rintro ⟨j, hj, e⟩
    by_cases c : (i.1 ≤ j ↔ j < m.1)
    · exact .inl ⟨j, hj, c⟩
    · exact .inr ⟨j, hj, by omega⟩
  · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩) <;> exact ⟨j, hj, by omega⟩

theorem out_or {b : Bool} {i k : Fin (n + 1)} (m : Fin (n + 1)) (h : Out b i k) : Out b i m ∨ Out b m k := by
  simp only [out_iff] at *; cases b <;> simp at * <;> omega

theorem out_or_self {b : Bool} {i m : Fin (n + 1)} (h : m ≠ i) : Out b i m ∨ Out b m i := by
  have : m.1 ≠ i.1 := fun e => h (Fin.ext e)
  simp only [out_iff]; cases b <;> simp <;> omega

theorem not_across_self' (Z : Set ℕ) (i : ℕ) : ¬ Across Z i i := fun ⟨_, _, e⟩ => by omega

theorem eraseMat_apply_self (Z : Set ℕ) (y : Mat n R) (i : Fin (n + 1)) : eraseEntriesAcross Z y i i = y i i := by
  simp [eraseEntriesAcross, not_across_self']

theorem tri_eraseMat {b : Bool} {y : Mat n R} (h : Tri b y) (Z : Set ℕ) : Tri b (eraseEntriesAcross Z y) := fun i k o => by
  simp [eraseEntriesAcross, h i k o]

theorem omul_eraseMat {b : Bool} {y y' : Mat n R} (hy : Tri b y) (hy' : Tri b y') (t : Fin n → R) (Z : Set ℕ) :
    triangularAlgebraMul t (eraseEntriesAcross Z y) (eraseEntriesAcross Z y') = eraseEntriesAcross Z (triangularAlgebraMul t y y') := by
  ext i k
  simp only [triangularAlgebraMul, eraseEntriesAcross, of_apply]
  split_ifs with h
  · refine Finset.sum_eq_zero fun m _ => ?_
    by_cases a : Out b i m
    · simp [hy i m a]
    by_cases c : Out b m k
    · simp [hy' m k c]
    rcases (across_split a c).1 h with d | d <;> simp [d]
  · refine Finset.sum_congr rfl fun m _ => ?_
    by_cases a : Out b i m
    · simp [hy i m a]
    by_cases c : Out b m k
    · simp [hy' m k c]
    have := (across_split (Z := Z) a c).not.1 h
    push Not at this
    simp [this.1, this.2]

theorem det_eq_of_tri {ι S : Type} [Fintype ι] [LinearOrder ι] [CommRing S] (b : Bool) {M M' : Matrix ι ι S}
    (hM : ∀ i k, (if b then k < i else i < k) → M i k = 0) (hM' : ∀ i k, (if b then k < i else i < k) → M' i k = 0)
    (d : ∀ i, M i i = M' i i) : M.det = M'.det := by
  cases b
  · rw [det_of_lowerTriangular M fun i k h => hM i k (by simpa using h),
      det_of_lowerTriangular M' fun i k h => hM' i k (by simpa using h)]
    exact Finset.prod_congr rfl fun i _ => d i
  · rw [det_of_upperTriangular fun i k h => hM i k (by simpa using h),
      det_of_upperTriangular fun i k h => hM' i k (by simpa using h)]
    exact Finset.prod_congr rfl fun i _ => d i


theorem out_sub {b : Bool} {j : Fin n} {i k : {i : Fin (n + 1) // (j : ℕ) < i}} (o : if b then k < i else i < k) :
    Out b i.1 k.1 := by cases b <;> exact o

theorem sub_out {b : Bool} {j : Fin n} {i k : {i : Fin (n + 1) // (j : ℕ) < i}} (o : Out b i.1 k.1) :
    if b then k < i else i < k := by cases b <;> exact o

theorem tri_blk {b : Bool} {y : Mat n R} (h : Tri b y) (t : Fin n → R) (j : Fin n) (i k : {i : Fin (n + 1) // (j : ℕ) < i})
    (o : if b then k < i else i < k) : blk t j y i k = 0 := by
  simp [Gal.blk, toMat, h _ _ (out_sub o)]

theorem minor_eraseMat {b : Bool} {y : Mat n R} (h : Tri b y) (t : Fin n → R) (j : Fin n) (Z : Set ℕ) :
    minor t j (eraseEntriesAcross Z y) = minor t j y :=
  det_eq_of_tri b (tri_blk (tri_eraseMat h Z) t j) (tri_blk h t j) fun i => by simp [Gal.blk, toMat, eraseMat_apply_self]

theorem diag_sum {b : Bool} {y y' : Mat n R} (hy : Tri b y) (hy' : Tri b y') (w : Fin (n + 1) → R) (i : Fin (n + 1)) :
    ∑ m, w m * y i m * y' m i = w i * y i i * y' i i :=
  Finset.sum_eq_single i (fun m _ ne => by rcases out_or_self (b := b) ne with o | o <;> simp [hy _ _ o, hy' _ _ o])
    (by simp)

theorem diag_sum_sub {b : Bool} {y y' : Mat n R} (hy : Tri b y) (hy' : Tri b y') {j : Fin n}
    (w : {i : Fin (n + 1) // (j : ℕ) < i} → R) (i : {i : Fin (n + 1) // (j : ℕ) < i}) :
    ∑ m, w m * y i m * y' m i = w i * y i i * y' i i :=
  Finset.sum_eq_single i (fun m _ ne => by
    rcases out_or_self (b := b) (i := i.1) (m := m.1) (fun e => ne (Subtype.ext e)) with o | o <;> simp [hy _ _ o, hy' _ _ o])
    (by simp)

theorem diag_sum_blk {b : Bool} {y y' : Mat n R} (hy : Tri b y) (hy' : Tri b y') (t : Fin n → R) (j : Fin n)
    (i : {i : Fin (n + 1) // (j : ℕ) < i}) : (blk t j y * blk t j y') i i = blk t j y i i * blk t j y' i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun m _ ne => ?_) (by simp)
  rcases out_or_self (b := b) (i := i.1) (m := m.1) (fun e => ne (Subtype.ext e)) with o | o
  · rw [tri_blk hy t j i m (sub_out o), zero_mul]
  · rw [tri_blk hy' t j m i (sub_out o), mul_zero]

theorem tri_blk_mul {b : Bool} {y y' : Mat n R} (hy : Tri b y) (hy' : Tri b y') (t : Fin n → R) (j : Fin n)
    (i k : {i : Fin (n + 1) // (j : ℕ) < i}) (o : if b then k < i else i < k) : (blk t j y * blk t j y') i k = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases out_or m.1 (out_sub o) with o' | o'
  · rw [tri_blk hy t j i m (sub_out o'), zero_mul]
  · rw [tri_blk hy' t j m k (sub_out o'), mul_zero]

theorem tri_cross {b : Bool} {y y' : Mat n R} (hy : Tri b y) (hy' : Tri b y') (t : Fin n → R) (j : Fin n)
    (i k : {i : Fin (n + 1) // (j : ℕ) < i}) (o : if b then k < i else i < k) : cross t j y y' i k = 0 := by
  simp only [cross, of_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases out_or m (out_sub o) with o' | o' <;> simp [hy _ _ o', hy' _ _ o']

theorem defect_eraseMat {b : Bool} {y y' : Mat n R} (hy : Tri b y) (hy' : Tri b y') (t : Fin n → R) (j : Fin n) (Z : Set ℕ) :
    defect t j (eraseEntriesAcross Z y) (eraseEntriesAcross Z y') = defect t j y y' := by
  have hE := tri_eraseMat hy Z
  have hE' := tri_eraseMat hy' Z
  have key : (Matrix.of fun i k => Polynomial.C ((Gal.blk t j (eraseEntriesAcross Z y) * Gal.blk t j (eraseEntriesAcross Z y')) i k) +
      Polynomial.X * Polynomial.C (cross t j (eraseEntriesAcross Z y) (eraseEntriesAcross Z y') i k)).det =
      (Matrix.of fun i k => Polynomial.C ((Gal.blk t j y * Gal.blk t j y') i k) +
      Polynomial.X * Polynomial.C (cross t j y y' i k)).det := by
    refine det_eq_of_tri (S := Polynomial R) b (fun i k o => ?_) (fun i k o => ?_) fun i => ?_
    · simp [tri_blk_mul hE hE' t j i k o, tri_cross hE hE' t j i k o]
    · simp [tri_blk_mul hy hy' t j i k o, tri_cross hy hy' t j i k o]
    · simp only [of_apply]
      rw [diag_sum_blk hE hE', diag_sum_blk hy hy']
      have hc : cross t j (eraseEntriesAcross Z y) (eraseEntriesAcross Z y') i i = cross t j y y' i i := by
        simp only [cross, of_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases e : (m : Fin (n + 1)) = i
        · rw [e, eraseMat_apply_self, eraseMat_apply_self]
        · rcases out_or_self (b := b) e with o | o <;> simp [hy _ _ o, hy' _ _ o, hE _ _ o, hE' _ _ o]
      rw [hc]
      simp [Gal.blk, toMat, eraseMat_apply_self]
  simp only [defect, detDifferenceQuotient]
  rw [key]

theorem eraseMat_one (Z : Set ℕ) : eraseEntriesAcross Z (1 : Mat n R) = 1 := by
  ext i k
  by_cases e : i = k
  · subst e; exact eraseMat_apply_self Z 1 i
  · simp [eraseEntriesAcross, Matrix.one_apply, e]

theorem isHom_erase {G : Type} [Group G] [TopologicalSpace G] {t : Fin n → R} {x : G → El n R} (h : IsHom t x)
    {b : Bool} (tri : ∀ g, Tri b (x g).y) (Z : Set ℕ) : IsHom t fun g => (⟨eraseEntriesAcross Z (x g).y, (x g).e⟩ : El n R) where
  one := by
    rw [h.one]
    exact El.ext (eraseMat_one Z) rfl
  mul g g' := by
    rw [h.mul]
    refine El.ext ?_ (funext fun j => ?_)
    · exact (omul_eraseMat (tri g) (tri g') t Z).symm
    · simp only [groupLaw₂]
      rw [defect_eraseMat (tri g) (tri g'), minor_eraseMat (tri g), minor_eraseMat (tri g')]
  cont a := by
    rcases a with ⟨i, k⟩ | j
    · by_cases c : Across Z i k
      · have ne : i ≠ k := fun e => not_across_self' Z i (by rw [e] at c ⊢; exact c)
        have : (fun g => ElementCoordinate.val (⟨eraseEntriesAcross Z (x g).y, (x g).e⟩ : El n R) (.y i k)) = fun _ => 0 := by
          funext g; simp [ElementCoordinate.val, eraseEntriesAcross, c, Matrix.one_apply, ne]
        rw [this]; exact IsCont.const 0
      · have : (fun g => ElementCoordinate.val (⟨eraseEntriesAcross Z (x g).y, (x g).e⟩ : El n R) (.y i k)) = fun g => ElementCoordinate.val (x g) (.y i k) := by
          funext g; simp [ElementCoordinate.val, eraseEntriesAcross, c]
        rw [this]; exact h.cont _
    · exact h.cont (.e j)

theorem det_toMat_eraseMat {b : Bool} {y : Mat n R} (hy : Tri b y) (t : Fin n → R) (Z : Set ℕ) :
    (toMat t (eraseEntriesAcross Z y)).det = (toMat t y).det :=
  det_eq_of_tri b (fun i k o => by simp [toMat, tri_eraseMat hy Z i k ((out_iff).2 (by cases b <;> simpa using o))])
    (fun i k o => by simp [toMat, hy i k ((out_iff).2 (by cases b <;> simpa using o))])
    fun i => by simp [toMat, eraseMat_apply_self]

theorem isLoc_erase {P : Loc F n R} (h : IsLoc P) (tri : ∀ v g, Tri (up v.1) (P.c v g).y) (Z : WildPrime F → Set ℕ) :
    IsLoc (eraseP Z P) where
  chr := h.chr
  comp v := isHom_erase (h.comp v) (tri v) (Z v)
  tors v g hg := by
    obtain ⟨d, a⟩ := h.tors v g hg
    refine ⟨?_, fun j => ?_⟩
    · show (toMat P.t (eraseEntriesAcross (Z v) (P.c v g).y)).det = 1
      rw [det_toMat_eraseMat (tri v g)]; exact d
    · have := a j
      simp only [El.a] at this ⊢
      show minor P.t j (eraseEntriesAcross (Z v) (P.c v g).y) - P.t j * (P.c v g).e j = 1
      rw [minor_eraseMat (tri v g)]; exact this

end ArtinAllFieldsProofs.LocalErasingSmoothness
