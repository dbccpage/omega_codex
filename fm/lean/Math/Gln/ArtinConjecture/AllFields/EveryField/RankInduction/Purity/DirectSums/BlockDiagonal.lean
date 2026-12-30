import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
open ArtinSoluble Gal IsLocalRing Summands₂
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n c k : ℕ} {R : Type} [CommRing R] {t : Fin n → R} (C : Cut n)

theorem spec : C.k + C.k' + 1 = n ∧ (C.c = 0 ∧ C.c' = C.k + 1 ∧ C.edge = C.k ∨ C.c' = 0 ∧ C.c = C.k' + 1 ∧ C.edge = C.k') := by
  obtain ⟨_, _, _ | _, e⟩ := C; exacts [⟨e, .inr ⟨rfl, rfl, rfl⟩⟩, ⟨e, .inl ⟨rfl, rfl, rfl⟩⟩]
theorem across {j i l : ℕ} : Across {j} i l ↔ (i ≤ j ↔ j < l) := by simp [Across]

def Half (c k : ℕ) : Prop := c = C.c ∧ k = C.k ∨ c = C.c' ∧ k = C.k'
theorem half₁ : Half C C.c C.k := .inl ⟨rfl, rfl⟩
theorem half₂ : Half C C.c' C.k' := .inr ⟨rfl, rfl⟩
theorem half_iff : Half C c k ↔ C.edge < n ∧ (c = 0 ∧ k = C.edge ∨ c = C.edge + 1 ∧ c + k = n) := by have := spec C; unfold Half; omega
section
variable {C}
theorem halves {Φ : ℕ → ℕ → Prop} (a : Φ C.c C.k) (b : Φ C.c' C.k') : ∀ c k, Half C c k → Φ c k := by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
theorem Half.le (h : Half C c k) : c + k ≤ n := by rw [half_iff] at h; omega
theorem Half.edge (h : Half C c k) (j) (l : j < n) (e : j ∈ ends c k) : j = C.edge := by rw [half_iff] at h; rcases e with e | e <;> omega
end

theorem cov (i l : Fin (n + 1)) : Across {C.edge} i l ∨ ∃ c k, Half C c k ∧ (∃ a : Fin (k + 1), sh c a = i) ∧ ∃ a : Fin (k + 1), sh c a = l := by
  have := spec C
  rw [across, or_iff_not_imp_left]; intro a
  by_cases b : C.c ≤ i.1 ∧ i.1 ≤ C.c + C.k
  · exact ⟨_, _, half₁ C, sh_surj (cut_le C) _ b.1 b.2, sh_surj (cut_le C) _ (by omega) (by omega)⟩
  · exact ⟨_, _, half₂ C, sh_surj (cut_le' C) _ (by omega) (by omega), sh_surj (cut_le' C) _ (by omega) (by omega)⟩
theorem cov₁ (i : Fin (n + 1)) : ∃ c k, Half C c k ∧ ∃ a : Fin (k + 1), sh c a = i :=
  let ⟨c, k, h, e, _⟩ := (cov C i i).resolve_left (by rw [across]; omega); ⟨c, k, h, e⟩
theorem eq_edge_or_exists_half (j : Fin n) : j.1 = C.edge ∨ ∃ (c k : ℕ) (h : Half C c k) (a : _), ed h.le a = j := by
  have := spec C
  refine or_iff_not_imp_left.2 fun a => ?_
  by_cases b : C.c ≤ j.1 ∧ j.1 < C.c + C.k
  · exact ⟨_, _, half₁ C, ⟨j - C.c, by omega⟩, Fin.ext (by simp only [ed_val_eq_add]; omega)⟩
  · exact ⟨_, _, half₂ C, ⟨j - C.c', by omega⟩, Fin.ext (by simp only [ed_val_eq_add]; omega)⟩

def BlockDiagonalParameter (t : Fin n → R) : Prop := ∀ j : Fin n, j.1 = C.edge → t j = 0
def BlockDiagonalMatrix₂ (y : Mat n R) : Prop := ∀ i l : Fin (n + 1), Across {C.edge} i l → y i l = 0
structure Dg (g : El n R) : Prop where
  y : BlockDiagonalMatrix₂ C g.y
  e : BlockDiagonalParameter C g.e
structure IsSum (P : Sol F n R) : Prop where
  t : BlockDiagonalParameter C P.t
  c : ∀ v g, Dg C (P.c v g)
  x : ∀ g, Dg C (P.x g)
  j : ∀ v, Dg C (P.j v)

theorem exists_vec {X : Type} (a : Fin (C.k + 1) → X) (b : Fin (C.k' + 1) → X) : ∃ x : Fin (n + 1) → X, (∀ i, x (sh C.c i) = a i) ∧ ∀ i, x (sh C.c' i) = b i := by
  refine ⟨Function.extend (sh C.c) a (Function.extend (sh C.c') b fun _ => a 0), (sh_inj (cut_le C)).extend_apply _ _, fun i => ?_⟩
  rw [Function.extend_apply', (sh_inj (cut_le' C)).extend_apply]
  rintro ⟨l, e⟩; rw [Fin.ext_iff, sh_val (cut_le C), sh_val (cut_le' C)] at e; have := spec C; omega
theorem exists_t (a : Fin C.k → R) (b : Fin C.k' → R) : ∃ t, BlockDiagonalParameter C t ∧ blockParameter₂ C.c C.k t = a ∧ blockParameter₂ C.c' C.k' t = b := by
  have := spec C
  refine ⟨fun j => if h : C.c ≤ j.1 ∧ j.1 - C.c < C.k then a ⟨_, h.2⟩ else if h : C.c' ≤ j.1 ∧ j.1 - C.c' < C.k' then b ⟨_, h.2⟩ else 0,
    fun j e => (dif_neg (by omega)).trans (dif_neg (by omega)), funext fun j => ?_, funext fun j => ?_⟩
  · simp [blockParameter_eq (cut_le C)]
  · rw [blockParameter_eq (cut_le' C), dif_neg (by rw [ed_val_eq_add]; omega)]; simp

variable {C} {x y : Mat n R} {g g' : El n R} {P P' : Sol F n R}

theorem Half.within (h : Half C c k) (i l : Fin (k + 1)) : ¬ Across {C.edge} (sh c i : Fin (n + 1)) (sh c l : Fin (n + 1)) := by
  rw [across, sh_val h.le, sh_val h.le]; rw [half_iff] at h; omega
theorem BlockDiagonalParameter.ends (z : BlockDiagonalParameter C t) (h : Half C c k) : Ends c k t := fun j e => z j (h.edge j j.2 e)
theorem BlockDiagonalParameter.ext {t'} (a : BlockDiagonalParameter C t) (b : BlockDiagonalParameter C t') (e : ∀ c k, Half C c k → blockParameter₂ c k t = blockParameter₂ c k t') : t = t' := funext fun j => by
  obtain z | ⟨c, k, h, j, rfl⟩ := eq_edge_or_exists_half C j
  · rw [a j z, b j z]
  · rw [← blockParameter_eq h.le t, ← blockParameter_eq h.le t', e c k h]
theorem BlockDiagonalMatrix₂.ext (a : BlockDiagonalMatrix₂ C x) (b : BlockDiagonalMatrix₂ C y) (e : ∀ c k, Half C c k → sm c k x = sm c k y) : x = y := Matrix.ext fun i l => by
  obtain z | ⟨c, k, h, ⟨i, rfl⟩, l, rfl⟩ := cov C i l
  · rw [a i l z, b i l z]
  · exact congrFun₂ (e c k h) i l
theorem BlockDiagonalMatrix₂.one : BlockDiagonalMatrix₂ C (1 : Mat n R) := fun i l a => Matrix.one_apply_ne (by rw [across] at a; omega)
theorem BlockDiagonalMatrix₂.add (a : BlockDiagonalMatrix₂ C x) (b : BlockDiagonalMatrix₂ C y) : BlockDiagonalMatrix₂ C (x + y) := fun i l z => by simp [a i l z, b i l z]
theorem BlockDiagonalMatrix₂.smul (a : BlockDiagonalMatrix₂ C x) (r : R) : BlockDiagonalMatrix₂ C (r • x) := fun i l z => by simp [a i l z]
theorem BlockDiagonalMatrix₂.mul (a : BlockDiagonalMatrix₂ C x) (b : BlockDiagonalMatrix₂ C y) : BlockDiagonalMatrix₂ C (triangularAlgebraMul t x y) := fun i l z => by
  rw [orderMul_apply]; refine Finset.sum_eq_zero fun m _ => ?_
  by_cases h : Across {C.edge} i m
  · simp [a i m h]
  · simp [b m l (by rw [across] at z h ⊢; omega)]
theorem BlockDiagonalMatrix₂.chart (a : BlockDiagonalMatrix₂ C y) (η) : BlockDiagonalMatrix₂ C (1 + orderPolyShift t η y) := by
  rw [orderPolyShift_eq]; refine BlockDiagonalMatrix₂.one.add ?_
  induction poly η using Summands₂.ind with
  | c r => rw [orderEval_C]; exact BlockDiagonalMatrix₂.one.smul r
  | add _ _ a b => rw [orderPolyEval_add]; exact a.add b
  | x _ b => rw [orderPolyEval_mul, orderEval_X]; exact b.mul (by simpa [sub_eq_add_neg] using a.add (BlockDiagonalMatrix₂.one.smul (-1)))
theorem Dg.mul (a : Dg C g) (b : Dg C g') : Dg C (groupLaw₂ t g g') := ⟨a.y.mul b.y, fun j z => by
  have : cross t j g.y g'.y = 0 := Matrix.ext fun i l => by
    rw [cross, Matrix.of_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun m _ => ?_
    simp [a.y i m (by rw [across]; have := i.2; have := m.2; omega)]
  have d {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (s) : detDifferenceQuotient A 0 s = 0 := by
    simp only [detDifferenceQuotient, Matrix.zero_apply, map_zero, mul_zero, add_zero]
    rw [show (Matrix.of fun i k => Polynomial.C (A i k)).det = _ from (Polynomial.C.map_det A).symm]; simp
  simp [groupLaw₂, a.e j z, b.e j z, defect, this, d]⟩

theorem e_eq (h : c + k ≤ n) (u : IsUnit (mn t (c + k) g.y)) (j) : g.e (ed h j) = (submatrixElement c k t g).e j * mn t (c + k) g.y := by
  rw [submatrixElement_e, Ring.inverse_mul_cancel_right _ _ u, blockParameter_eq h]
theorem val_y (h : c + k ≤ n) (i l : Fin (k + 1)) : (ElementCoordinate.y (sh c i) (sh c l)).val g = (ElementCoordinate.y i l).val (submatrixElement c k t g) :=
  congrArg (g.y _ _ - · i l) (submatrix_block_one h)
theorem Dg.ext (a : Dg C g) (b : Dg C g') (u : ∀ c k, Half C c k → IsUnit (mn t (c + k) g.y)) (e : ∀ c k, Half C c k → submatrixElement c k t g = submatrixElement c k t g') : g = g' :=
  have y := a.y.ext b.y fun c k h => congrArg El.y (e c k h)
  El.ext y (a.e.ext b.e fun c k h => funext fun j => by
    rw [blockParameter_eq h.le, blockParameter_eq h.le, e_eq h.le (u c k h), e_eq (g := g') h.le (y ▸ u c k h), e c k h, y])

theorem BlockDiagonalParameter.tors (z : BlockDiagonalParameter C t) (H : ∀ c k, Half C c k → (toMat (blockParameter₂ c k t) (submatrixElement c k t g).y).det = 1 ∧ ∀ j, (submatrixElement c k t g).a (blockParameter₂ c k t) j = 1) :
    (toMat t g.y).det = 1 ∧ ∀ j, g.a t j = 1 := by
  have := spec C
  have d (c k) (h : Half C c k) : tl c (toMat t g.y) = mn t (c + k) g.y := by
    rw [((z.ends h).tri (.inr rfl) _).det h.le, ← toMat_sub h.le, ← submatrixElement_y (t := t), (H c k h).1, one_mul, mn]
  have o : mn t C.edge g.y = 1 := (d _ (n - (C.edge + 1)) (by rw [half_iff]; omega)).trans (orderMinor_eq_one_of_not_lt (by omega) _)
  have m (c k) (h : Half C c k) : mn t (c + k) g.y = 1 := by
    by_cases l : c + k < n
    · rw [h.edge _ l (.inr rfl), o]
    · exact orderMinor_eq_one_of_not_lt l _
  refine ⟨by rw [← trailingMinor_zero, d 0 C.edge (by rw [half_iff]; omega), zero_add, o], fun j => ?_⟩
  obtain e | ⟨c, k, h, j, rfl⟩ := eq_edge_or_exists_half C j
  · rw [El.a, z j e, zero_mul, sub_zero, minor_eq, e]; exact o
  · simpa [El.a, (z.ends h).minor_sub h.le, m c k h, submatrixElement_e, submatrixElement_y, blockParameter_eq h.le] using (H c k h).2 j

variable [IsLocalRing R]

variable (C t) in
theorem exists_blockDiagonal_element (a : El C.k R) (b : El C.k' R) (ma : ∀ x : ElementCoordinate _, x.val a ∈ maximalIdeal R) (mb : ∀ x : ElementCoordinate _, x.val b ∈ maximalIdeal R) :
    ∃ g, Dg C g ∧ (∀ x : ElementCoordinate n, x.val g ∈ maximalIdeal R) ∧ submatrixElement C.c C.k t g = a ∧ submatrixElement C.c' C.k' t g = b := by
  choose r r1 r2 using fun i => exists_vec C (a.y i) 0
  choose s s1 s2 using fun i => exists_vec C 0 (b.y i)
  obtain ⟨y, y1, y2⟩ := exists_vec C r s
  obtain ⟨e, z, e1, e2⟩ := exists_t C (a.e · * mn t (C.c + C.k) (.of y)) (b.e · * mn t (C.c' + C.k') (.of y))
  have Y1 : sm C.c C.k (.of y) = a.y := by ext; simp [y1, r1]
  have Y2 : sm C.c' C.k' (.of y) = b.y := by ext; simp [y2, s2]
  have d : BlockDiagonalMatrix₂ C (.of y) := fun i l x => by
    obtain ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, i, rfl⟩ := cov₁ C i <;> obtain ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, l, rfl⟩ := cov₁ C l
    exacts [((half₁ C).within _ _ x).elim, by simp [y1, r2], by simp [y2, s1], ((half₂ C).within _ _ x).elim]
  have H : ∀ c k, Half C c k → ∃ a : El k R, (∀ x : ElementCoordinate _, x.val a ∈ maximalIdeal R) ∧ sm c k (.of y) = a.y ∧ blockParameter₂ c k e = (a.e · * mn t (c + k) (.of y)) :=
    halves ⟨a, ma, Y1, e1⟩ ⟨b, mb, Y2, e2⟩
  have m : ∀ x : ElementCoordinate n, x.val ⟨.of y, e⟩ ∈ maximalIdeal R := by
    rintro (⟨i, l⟩ | j)
    · obtain x | ⟨c, k, h, ⟨i, rfl⟩, l, rfl⟩ := cov C i l
      · simp only [ElementCoordinate.val, Matrix.sub_apply, d i l x, BlockDiagonalMatrix₂.one i l x, sub_self, zero_mem]
      obtain ⟨a, m, Y, -⟩ := H c k h
      rw [val_y (t := t) h.le, ElementCoordinate.val, submatrixElement_y, Y]; exact m (.y i l)
    obtain x | ⟨c, k, h, j, rfl⟩ := eq_edge_or_exists_half C j
    · simp only [ElementCoordinate.val, z j x, zero_mem]
    obtain ⟨a, m, -, Y⟩ := H c k h
    simp only [ElementCoordinate.val, ← blockParameter_eq h.le e, Y]; exact Ideal.mul_mem_right _ _ (m (.e j))
  refine ⟨⟨.of y, e⟩, ⟨d, z⟩, m, El.ext Y1 (funext fun j => ?_), El.ext Y2 (funext fun j => ?_)⟩ <;>
    simp only [submatrixElement_e, e1, e2] <;> exact Ring.mul_inverse_cancel_right _ _ (isUnit_mn m)

theorem BlockDiagonalParameter.isHom (z : BlockDiagonalParameter C t) {G : Type} [Group G] [TopologicalSpace G] {x : G → El n R} (d : ∀ g, Dg C (x g)) (m : ∀ g (a : ElementCoordinate n), a.val (x g) ∈ maximalIdeal R)
    (H : ∀ c k, Half C c k → IsHom (blockParameter₂ c k t) fun g => submatrixElement c k t (x g)) : IsHom t x := by
  have y (i l) : IsCont R fun g => (x g).y i l := by
    obtain a | ⟨c, k, h, ⟨i, rfl⟩, l, rfl⟩ := cov C i l
    · exact (IsCont.const 0).congr fun g => ((d g).y i l a).symm
    · exact (((H c k h).cont (.y i l)).add (.const ((1 : Mat k R) i l))).congr fun _ => sub_add_cancel ..
  refine ⟨(d 1).ext (t := t) ⟨.one, fun _ _ => rfl⟩ (fun _ _ _ => isUnit_mn (m _)) fun c k h => (H c k h).one.trans (submatrixElement_one h.le).symm,
    fun a b => (d _).ext (t := t) ((d a).mul (d b)) (fun _ _ _ => isUnit_mn (m _)) fun c k h =>
      ((H c k h).mul a b).trans ((z.ends h).submatrixElement_mul h.le (isUnit_mn (m a)) (isUnit_mn (m b))).symm, ?_⟩
  rintro (⟨i, l⟩ | j)
  · exact (y _ _).sub (.const _)
  obtain a | ⟨c, k, h, j, rfl⟩ := eq_edge_or_exists_half C j
  · exact (IsCont.const 0).congr fun g => ((d g).e j a).symm
  have : IsCont R fun g => mn t (c + k) (x g).y := IsCont.det fun i l => (IsCont.const (wt t i l)).mul (y i l)
  exact (((H c k h).cont (.e j)).mul this).congr fun g => (e_eq h.le (isUnit_mn (m g)) j).symm

theorem IsSum.isSol (d : IsSum C P) (m : ∀ a, P.co a ∈ maximalIdeal R) (H : ∀ c k, Half C c k → IsSol S (P.sub c k))
    (η : ∀ v : TamePrime F, v.1 ∉ S.primes → P.η v = 0) : IsSol S P where
  chr v i := by obtain ⟨c, k, h, i, rfl⟩ := cov₁ C i; exact (H c k h).chr v i
  comp v := d.t.isHom (d.c v) (fun g a => m (.loc (.c v g a))) fun c k h => (H c k h).comp v
  tors v g a := d.t.tors fun c k h => (H c k h).tors v g a
  rep := d.t.isHom d.x (fun g a => m (.x g a)) fun c k h => (H c k h).rep
  unr g a := (d.x g).ext (t := P.t) ⟨.one, fun _ _ => rfl⟩ (fun _ _ _ => isUnit_mn fun a => m (.x g a)) fun c k h => ((H c k h).unr g a).trans (submatrixElement_one h.le).symm
  chart v := (d.x _).y.ext ((d.x _).y.chart _) fun c k h => ((H c k h).chart v).trans ((d.t.ends h).chart h.le _ _).symm
  η_zero := η
  frame v g := by
    have x {i} : IsUnit (mn P.t i (P.x g).y) := isUnit_mn fun a => m (.x g a)
    have j {i} : IsUnit (mn P.t i (P.j v).y) := isUnit_mn fun a => m (.j v a)
    refine ((d.x g).mul (d.j v)).ext (t := P.t) ((d.j v).mul (d.c v g)) (fun c k h => ?_) fun c k h => ?_
    · rw [groupMul_y_eq_algebraMul, (d.t.ends h).orderMinor_mul]; exact x.mul j
    rw [(d.t.ends h).submatrixElement_mul h.le x j, (d.t.ends h).submatrixElement_mul h.le j (isUnit_mn fun a => m (.loc (.c v g a)))]
    exact (H c k h).frame v g

theorem IsSum.ext (d : IsSum C P) (d' : IsSum C P') (m : ∀ a, P.co a ∈ maximalIdeal R) (H : ∀ c k, Half C c k → P.sub c k = P'.sub c k) (η : P.η = P'.η) : P = P' := by
  have t := d.t.ext d'.t fun c k h => congrArg (·.t) (H c k h)
  have e {g g'} (a : Dg C g) (b : Dg C g') (m : ∀ a : ElementCoordinate n, a.val g ∈ maximalIdeal R) (e : ∀ c k, Half C c k → submatrixElement c k P.t g = submatrixElement c k P'.t g') : g = g' :=
    a.ext (t := P.t) b (fun _ _ _ => isUnit_mn m) (by rwa [← t] at e)
  refine Sol.ext (congrArg (·.w) (H _ _ (half₁ C)) :) (funext₃ fun v g i => ?_) t
    (funext₂ fun v g => e (d.c v g) (d'.c v g) (fun a => m (.loc (.c v g a))) fun c k h => congrArg (·.c v g) (H c k h))
    (funext fun g => e (d.x g) (d'.x g) (fun a => m (.x g a)) fun c k h => congrArg (·.x g) (H c k h)) η
    (funext fun v => e (d.j v) (d'.j v) (fun a => m (.j v a)) fun c k h => congrArg (·.j v) (H c k h))
  obtain ⟨c, k, h, i, rfl⟩ := cov₁ C i
  exact congrArg (·.δ v g i) (H c k h)

def err (A : Dat F k R) (v : TamePrime F) (η : Fin (n + 1) → R) (i : Fin (k + 1)) : R := (poly η %ₘ A.Q v).coeff i - A.η v i

variable (C) in
theorem exists_sum (A : Sol F C.k R) (B : Sol F C.k' R) (ma : ∀ a, A.co a ∈ maximalIdeal R) (mb : ∀ a, B.co a ∈ maximalIdeal R) (w : A.w = B.w)
    (η : TamePrime F → Fin (n + 1) → R) (mη : ∀ v i, η v i ∈ maximalIdeal R) (ea : ∀ v i, err A.dat v (η v) i = 0) (eb : ∀ v i, err B.dat v (η v) i = 0) :
    ∃ P : Sol F n R, IsSum C P ∧ (∀ a, P.co a ∈ maximalIdeal R) ∧ P.η = η ∧ P.sub C.c C.k = A ∧ P.sub C.c' C.k' = B := by
  obtain ⟨t, t0, t1, t2⟩ := exists_t C A.t B.t
  choose δ δ1 δ2 using fun v g => exists_vec C (A.δ v g) (B.δ v g)
  choose c c0 cm c1 c2 using fun v g => exists_blockDiagonal_element t C (A.c v g) (B.c v g) (fun a => ma (.loc (.c v g a))) fun a => mb (.loc (.c v g a))
  choose x x0 xm x1 x2 using fun g => exists_blockDiagonal_element t C (A.x g) (B.x g) (fun a => ma (.x g a)) fun a => mb (.x g a)
  choose j j0 jm j1 j2 using fun v => exists_blockDiagonal_element t C (A.j v) (B.j v) (fun a => ma (.j v a)) fun a => mb (.j v a)
  simp only [err, Q_dat, sub_eq_zero] at ea eb
  refine ⟨⟨⟨⟨A.w, δ⟩, t, c⟩, x, η, j⟩, ⟨t0, c0, x0, j0⟩, ?_, rfl, Sol.ext rfl (funext₃ δ1) t1 (funext₂ c1) (funext x1) (funext₂ fun v i => ?_) (funext j1),
    Sol.ext w (funext₃ δ2) t2 (funext₂ c2) (funext x2) (funext₂ fun v i => ?_) (funext j2)⟩
  · rintro (((_ | ⟨v, g, i⟩) | i | _) | _ | _ | _)
    · exact ma (.loc (.par .w))
    · show δ v g i - 1 ∈ _
      obtain ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, i, rfl⟩ := cov₁ C i
      · rw [δ1]; exact ma (.loc (.par (.δ v g i)))
      · rw [δ2]; exact mb (.loc (.par (.δ v g i)))
    · show t i ∈ _
      obtain z | ⟨_, _, h, i, rfl⟩ := eq_edge_or_exists_half C i
      · rw [t0 i z]; exact zero_mem _
      rw [← blockParameter_eq h.le t]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
      · rw [t1]; exact ma (.loc (.t i))
      · rw [t2]; exact mb (.loc (.t i))
    exacts [cm _ _ _, xm _ _, mη _ _, jm _ _]
  · simp only [Sol.sub, t1, x1]; exact ea v i
  · simp only [Sol.sub, t2, x2]; exact eb v i

end ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
