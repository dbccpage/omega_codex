import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension.BorelFiltration
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LociLemmas
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
set_option linter.unusedSectionVars false
open ArtinAllFields.Gal.Count (pos out_iff pos_inj pos_le)
variable {n : ℕ} {A A' B G : Type} [Ring A] [Ring A'] [CommRing B] {u : Bool} {x y : Mat n B} {i k : Fin (n + 1)}

def ShiftedProduct (y : A) (δ : Fin (n + 1) → A) (s : Finset (Fin (n + 1))) : A := (s.toList.map fun i => y - δ i).prod
variable (n u) in
def seg (a b : ℕ) : Finset (Fin (n + 1)) := {i | a ≤ pos u i ∧ pos u i < b}
@[simp] theorem mem_seg {a b} : i ∈ seg n u a b ↔ a ≤ pos u i ∧ pos u i < b := by simp [seg]

variable (u) in
structure Ident (y : G → A) (δ : G → Fin (n + 1) → A) : Prop where
  one : ∀ a g m, ShiftedProduct (y a) (δ a) (seg n u 0 m) * y g * ShiftedProduct (y a) (δ a) (seg n u m (n + 1)) = 0
  two : ∀ a g h i k, pos u k = pos u i + 1 → ShiftedProduct (y a) (δ a) (seg n u 0 (pos u i)) * (y g - δ g i) * (y h - δ h k) * ShiftedProduct (y a) (δ a) (seg n u (pos u k + 1) (n + 1)) = 0

theorem Ident.transfer {y : G → A} {δ : G → Fin (n + 1) → A} (I : Ident u y δ) {y' : G → A'} {δ' : G → Fin (n + 1) → A'} (T : Subring (A × A'))
    (hy : ∀ g, (y g, y' g) ∈ T) (hδ : ∀ g i, (δ g i, δ' g i) ∈ T) (z : ∀ x ∈ T, x.1 = 0 → x.2 = 0) : Ident u y' δ' := by
  have S (g i) := sub_mem (hy g) (hδ g i)
  have P (a s) : (ShiftedProduct (y a) (δ a) s, ShiftedProduct (y' a) (δ' a) s) ∈ T := by
    unfold ShiftedProduct; induction s.toList with
    | nil => exact T.one_mem
    | cons i l ih => exact T.mul_mem (S a i) ih
  exact ⟨fun a g m => z _ (mul_mem (mul_mem (P a _) (hy g)) (P a _)) (I.one a g m),
    fun a g h i k e => z _ (mul_mem (mul_mem (mul_mem (P a _) (S g i)) (S h k)) (P a _)) (I.two a g h i k e)⟩

theorem low (t : y ∈ tri n B u) (i k) (h : pos u k < pos u i := by omega) : y i k = 0 := t i k (out_iff.2 h)
theorem one_tri : (1 : Mat n B) ∈ tri n B u := fun i k o => Matrix.one_apply_ne (by rintro rfl; simp [Out] at o)
theorem sub_tri (t : y ∈ tri n B u) (c : B) : y - c • 1 ∈ tri n B u := sub_mem t (Submodule.smul_mem _ _ one_tri)
theorem mul_tri (s : x ∈ tri n B u) (t : y ∈ tri n B u) : x * y ∈ tri n B u ∧ ∀ i, (x * y) i i = x i i * y i i := triangularAlgebraMul_eq_mul_of_triangular 0 s t ▸ triangularAlgebraMul_mem_triangular 0 s t
theorem mul_right (t : y ∈ tri n B u) (h : ∀ l, pos u l < pos u k → x i l * y l k = 0) : (x * y) i k = x i k * y k k := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single k fun l ne => (Ne.lt_or_gt (mt (pos_inj u).1 ne)).elim (h l) fun h => by rw [low t l k, mul_zero]]
theorem mul_left (t : y ∈ tri n B u) (h : ∀ l, pos u i < pos u l → y i l * x l k = 0) : (y * x) i k = y i i * x i k := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single i fun l ne => (Ne.lt_or_gt (mt (pos_inj u).1 ne)).elim (fun h => by rw [low t i l, zero_mul]) (h l)]
theorem mul_next (s : x ∈ tri n B u) (t : y ∈ tri n B u) (e : pos u k = pos u i + 1) : (x * y) i k = x i i * y i k + x i k * y k k := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add i k (by rintro rfl; omega)]
  simp only [ne_eq, ← pos_inj u]
  exact fun l h => if c : pos u l < pos u i then by rw [low s i l, zero_mul] else by rw [low t l k, mul_zero]

theorem pr_insert_eq_mul_sub (y : Mat n B) (δ : Fin (n + 1) → B) {s} (h : i ∉ s) : ShiftedProduct y (δ · • 1) (insert i s) = ShiftedProduct y (δ · • 1) s * (y - δ i • 1) := by
  have (s : Finset (Fin (n + 1))) : ShiftedProduct y (δ · • 1) s = Polynomial.aeval y (∏ i ∈ s, (Polynomial.X - Polynomial.C (δ i))) := by
    rw [← Finset.prod_map_toList, map_list_prod, List.map_map]; simp [ShiftedProduct, Function.comp_def, Algebra.algebraMap_eq_smul_one]
  rw [this, this, Finset.prod_insert h, mul_comm, map_mul]; simp [Algebra.algebraMap_eq_smul_one]

theorem exists_triangular_diag_eq_prod (t : y ∈ tri n B u) (δ : Fin (n + 1) → B) (s) : ∃ P ∈ tri n B u, ShiftedProduct y (δ · • 1) s = P ∧ (∀ k, P k k = ∏ i ∈ s, (y k k - δ i)) ∧
    ∀ m, (∀ i k, pos u i < m → m ≤ pos u k → y i k = 0) → ∀ i k, pos u i < m → m ≤ pos u k → P i k = 0 := by
  induction s using Finset.induction with
  | empty => exact ⟨1, one_tri, by simp [ShiftedProduct], by simp, fun m _ i k _ _ => Matrix.one_apply_ne (by rintro rfl; omega)⟩
  | insert a s h ih =>
    obtain ⟨P, T, e, d, z⟩ := ih
    have M := mul_tri T (sub_tri t (δ a))
    refine ⟨_, M.1, by rw [pr_insert_eq_mul_sub _ _ h, e], fun k => by rw [M.2, d, Finset.prod_insert h, mul_comm]; simp, fun m H i k a b => ?_⟩
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => (lt_or_ge (pos u l) m).elim (fun c => by simp [H l k c b, show l ≠ k by rintro rfl; omega]) fun c => by simp [z m H i l a c]

variable (u) in
def Cols (m : ℕ) (x : Mat n B) : Prop := ∀ i k, pos u k < m → x i k = 0
theorem Cols.mul {m} (h : Cols u m x) (t : y ∈ tri n B u) : Cols u m (x * y) := fun i k c => by rw [mul_right t fun l d => by rw [h i l (d.trans c), zero_mul], h i k c, zero_mul]
theorem Cols.next (h : Cols u (pos u i) x) (t : y ∈ tri n B u) : Cols u (pos u i + 1) (x * (y - y i i • 1)) := fun a k c =>
  (Nat.lt_succ_iff_lt_or_eq.1 c).elim (h.mul (sub_tri t _) a k) fun e => by rw [(pos_inj u).1 e, mul_right (sub_tri t _) fun l d => by rw [h a l d, zero_mul]]; simp
theorem Cols.pr {a} (h : Cols u a x) (t : y ∈ tri n B u) (b) : Cols u b (x * ShiftedProduct y (fun i => y i i • 1) (seg n u a b)) := by
  induction b with
  | zero => exact nofun
  | succ b ih =>
    by_cases c : b < a
    · rw [show seg n u a (b + 1) = ∅ by ext; simp; omega]; exact fun i k l => by simpa [ShiftedProduct] using h i k (by omega)
    by_cases! e : ∃ i : Fin (n + 1), pos u i = b
    · obtain ⟨i, rfl⟩ := e
      rw [show seg n u a (pos u i + 1) = insert i (seg n u a (pos u i)) by ext; simp [← pos_inj u]; omega, pr_insert_eq_mul_sub _ _ (by simp), ← mul_assoc]
      exact ih.next t
    · rw [show seg n u a (b + 1) = seg n u a b by ext i; have := e i; simp; omega]; exact fun i k l => ih i k (by have := e k; omega)

theorem sylvester (t : y ∈ tri n B u) {c : B} (d : ∀ i k, i ≠ k → y i i - y k k ∣ c) (z : Mat n B) (m : ℕ) :
    ∃ N ∈ tri n B u, ∀ i k, pos u i < pos u k → pos u k ≤ pos u i + m → (c ^ m • z + (y * N - N * y) : Mat n B) i k = 0 := by
  induction m with
  | zero => exact ⟨0, zero_mem _, by omega⟩
  | succ m ih =>
    obtain ⟨N, T, H⟩ := ih
    choose! q d using d
    obtain ⟨M, hM⟩ : ∃ M : Mat n B, ∀ i k, M i k = if pos u i < pos u k then q i k * (c ^ m • z + (y * N - N * y) : Mat n B) i k else 0 := ⟨.of _, Matrix.of_apply _⟩
    have o (i k) (h : pos u k ≤ pos u i + m) : M i k = 0 := (hM i k).trans (ite_eq_right_iff.2 fun l => by rw [H i k l h, mul_zero])
    refine ⟨c • N - M, sub_mem (Submodule.smul_mem _ _ T) fun i k h => o i k (by have := out_iff.1 h; omega), fun i k a b => ?_⟩
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hM, if_pos a,
      mul_left (x := M) (i := i) (k := k) t fun l h => by rw [o l k (by omega), mul_zero], mul_right (x := M) (i := i) (k := k) t fun l h => by rw [o i l (by omega), zero_mul]]
    linear_combination (c ^ m * z i k + ((y * N) i k - (N * y) i k)) * d i k (by rintro rfl; omega)

variable {y : G → Mat n B} (t : ∀ g, y g ∈ tri n B u)
include t

theorem ident_tri : Ident u y fun g i => y g i i • 1 := by
  have P (a m) : Cols u m (ShiftedProduct (y a) (fun i => y a i i • 1) (seg n u 0 m)) := by simpa only [one_mul] using Cols.pr (u := u) (a := 0) (x := 1) nofun (t a) m
  have z {x : Mat n B} (h : Cols u (n + 1) x) : x = 0 := Matrix.ext fun i k => h i k (Nat.lt_succ_of_le (pos_le u k))
  exact ⟨fun a g m => z (((P a m).mul (t g)).pr (t a) _), fun a g h i k e => z ((Cols.next (by rw [e]; exact (P a _).next (t g)) (t h)).pr (t a) _)⟩

variable {δ : G → Fin (n + 1) → B} (I : Ident u y fun g i => δ g i • 1) (a : G)
include I

theorem Ident.split {m} (reg : ∀ i k, (pos u i < m ↔ pos u k < m) → IsRegular (y a k k - δ a i)) (z : ∀ i k, pos u i < m → m ≤ pos u k → y a i k = 0)
    (g i k) (hi : pos u i < m) (hk : m ≤ pos u k) : y g i k = 0 := by
  obtain ⟨P, P1, P2, P3, P4⟩ := exists_triangular_diag_eq_prod (t a) (δ a) (seg n u 0 m)
  obtain ⟨Q, Q1, Q2, Q3, Q4⟩ := exists_triangular_diag_eq_prod (t a) (δ a) (seg n u m (n + 1))
  have E := I.one a g m
  rw [P2, Q2] at E
  have H (i k) (hk : m ≤ pos u k) : (P * y g) i k = 0 := by
    induction k using (measure (pos (n := n) u)).wf.induction with | _ k ih
    have := congr($E i k)
    rw [mul_right Q1 fun l h => (lt_or_ge (pos u l) m).elim (fun c => by rw [Q4 m z l k c hk, mul_zero]) fun c => by rw [ih l h c, zero_mul], Q3] at this
    exact (IsRegular.prod fun l h => reg l k (by have := mem_seg.1 h; omega)).right.mul_right_eq_zero_iff.1 this
  induction i using (measure fun i => m - pos (n := n) u i).wf.induction with | _ i ih
  have := H i k hk
  rw [mul_left P1 fun l h => (lt_or_ge (pos u l) m).elim (fun c => by rw [ih l (Nat.sub_lt_sub_left hi h) c, mul_zero]) fun c => by rw [P4 m z i l hi c, zero_mul], P3] at this
  exact (IsRegular.prod fun l h => reg l i (by have := mem_seg.1 h; omega)).left.mul_left_eq_zero_iff.1 this

theorem Ident.coll (e : pos u k = pos u i + 1) (hi : ∀ g, δ g i = y g k k) (hk : ∀ g, δ g k = y g i i) (reg : ∀ l m, l ≠ i → l ≠ k → l ≠ m → IsRegular (y a m m - δ a l)) (g h) :
    (y g i i - y g k k) * y h i k = (y h i i - y h k k) * y g i k := by
  obtain ⟨P, P1, P2, P3, -⟩ := exists_triangular_diag_eq_prod (t a) (δ a) (seg n u 0 (pos u i))
  obtain ⟨Q, Q1, Q2, Q3, -⟩ := exists_triangular_diag_eq_prod (t a) (δ a) (seg n u (pos u k + 1) (n + 1))
  have E := congr($(I.two a g h i k e) i k)
  have M := mul_tri P1 (sub_tri (t g) (δ g i))
  have M' := mul_tri M.1 (sub_tri (t h) (δ h k))
  rw [P2, Q2, mul_next M'.1 Q1 e, M'.2, mul_next M.1 (sub_tri (t h) _) e, M.2, mul_next P1 (sub_tri (t g) _) e] at E
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (show i ≠ k by rintro rfl; omega), hi, hk, Matrix.zero_apply] at E
  have : IsRegular (P i i * Q k k) := by
    rw [P3, Q3]
    refine .mul ?_ ?_ <;> refine .prod fun l h => reg _ _ ?_ ?_ ?_ <;> rintro rfl <;> have := mem_seg.1 h <;> omega
  exact this.left (by dsimp only; linear_combination E)

end ArtinAllFields.EF.RankInduction₂.LociLemmas
