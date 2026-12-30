import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.Basic
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalCocycleObstruction
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFieldsProofs.ErasingSubstitution
open scoped Classical

variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']

def tw (i : Fin (n + 1)) : Fin (n + 1) := sh (n := n) (n / 2 + 1) i

theorem tw_tw (h : Odd n) (i : Fin (n + 1)) : tw (tw i) = i := sh_sh h i

theorem tw_lo (h : Odd n) {i : Fin (n + 1)} (l : i.1 ≤ n / 2) : (tw i).1 = n / 2 + 1 + i.1 := by
  obtain ⟨m, rfl⟩ := h
  simp only [tw, sh, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem tw_hi (h : Odd n) {i : Fin (n + 1)} (l : ¬ i.1 ≤ n / 2) : (tw i).1 + (n / 2 + 1) = i.1 := by
  have e := tw_tw h i
  have : (tw i).1 ≤ n / 2 := by
    obtain ⟨m, rfl⟩ := h
    simp only [tw, sh, Fin.val_ofNat]
    have := i.2
    rw [show (2 * m + 1) / 2 + 1 + i.1 = (i.1 - (m + 1)) + (2 * m + 1 + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have := tw_lo h this
  rw [e] at this; omega

variable (s : Bool) (C : Set ℕ) (T : Prop) (Z : Set ℕ)

structure IsAllowedMatrix (y : Mat n R) : Prop where
  tri : y ∈ tri n R s
  cut : ∀ i k : Fin (n + 1), Across C i k → y i k = 0
  half : T → ∀ i k : Fin (n + 1), Across {n / 2} i k → y i k = 0
  tie : T → ∀ i k : Fin (n + 1), y (tw i) (tw k) = y i k

def Free (i k : Fin (n + 1)) : Prop :=
  i ≠ k ∧ Across Z i k ∧ ¬ Across C i k ∧ ¬ Out s i k ∧ (T → i.1 ≤ n / 2 ∧ k.1 ≤ n / 2)

def er (y : Mat n R) : Mat n R := .of fun i k => if Across Z i k then 0 else y i k

def xt (a : Mat n R) : Mat n R :=
  .of fun i k => if Free s C T Z i k then a i k else if T ∧ Free s C T Z (tw i) (tw k) then a (tw i) (tw k) else 0

variable (n) in
structure Good : Prop where
  odd : T → Odd n
  sym : T → ∀ i k : ℕ, i ≤ n / 2 → k ≤ n / 2 → Across C (n / 2 + 1 + i) (n / 2 + 1 + k) → Across C i k
  erase : T → Z ⊆ {n / 2} ∨ Z = .univ

variable {s C T Z} {x y a : Mat n R}

theorem erase_apply₂ (i k) : er Z y i k = if Across Z i k then 0 else y i k := rfl
theorem freeEntryMatrix_apply (i k) : xt s C T Z a i k =
    if Free s C T Z i k then a i k else if T ∧ Free s C T Z (tw i) (tw k) then a (tw i) (tw k) else 0 := rfl

theorem erase_add₂ : er Z (x + y) = er Z x + er Z y := by ext i k; simp only [erase_apply₂, Matrix.add_apply]; split_ifs <;> simp
theorem erase_sub₂ : er Z (x - y) = er Z x - er Z y := by ext i k; simp only [erase_apply₂, Matrix.sub_apply]; split_ifs <;> simp
theorem erase_neg₂ : er Z (-y) = -er Z y := by ext i k; simp only [erase_apply₂, Matrix.neg_apply]; split_ifs <;> simp
theorem erase_zero₂ : er Z (0 : Mat n R) = 0 := by ext i k; simp [erase_apply₂]
theorem erase_apply_diag (i) : er Z y i i = y i i := if_neg (not_across_self _ _)
theorem erase_map₂ (f : R →+* R') : er Z (y.map f) = (er Z y).map f := by ext i k; simp only [erase_apply₂, Matrix.map_apply]; split_ifs <;> simp
theorem erase_mem_triangular (h : y ∈ tri n R s) : er Z y ∈ tri n R s := fun i k o => by rw [erase_apply₂, h i k o, ite_self]

theorem mul_across {Z : Set ℕ} (hx : ∀ i k : Fin (n + 1), Across Z i k → x i k = 0) (hy : ∀ i k : Fin (n + 1), Across Z i k → y i k = 0)
    (i k : Fin (n + 1)) (h : Across Z i k) : (x * y) i k = 0 := by
  obtain ⟨j, hj, e⟩ := h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases c : (m.1 ≤ j ↔ j < k.1)
  · rw [hy m k ⟨j, hj, c⟩, mul_zero]
  · rw [hx i m ⟨j, hj, by omega⟩, zero_mul]

theorem erase_mul_of_mem_triangular (hx : x ∈ tri n R s) (hy : y ∈ tri n R s) : er Z (x * y) = er Z x * er Z y := by
  ext i k
  by_cases h : Across Z i k
  · rw [erase_apply₂, if_pos h]
    exact (mul_across (Z := Z) (x := er Z x) (y := er Z y) (fun _ _ h => if_pos h) (fun _ _ h => if_pos h) i k h).symm
  rw [erase_apply₂, if_neg h, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases a : Out s i m; · simp [erase_apply₂, hx _ _ a]
  by_cases b : Out s m k; · simp [erase_apply₂, hy _ _ b]
  rw [erase_apply₂, erase_apply₂, if_neg, if_neg]
  · rintro ⟨j, hj, e⟩; refine h ⟨j, hj, ?_⟩; cases s <;> simp [Out] at a b <;> omega
  · rintro ⟨j, hj, e⟩; refine h ⟨j, hj, ?_⟩; cases s <;> simp [Out] at a b <;> omega

theorem IsAllowedMatrix.zero : IsAllowedMatrix s C T (0 : Mat n R) := ⟨zero_mem _, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem IsAllowedMatrix.add (hx : IsAllowedMatrix s C T x) (hy : IsAllowedMatrix s C T y) : IsAllowedMatrix s C T (x + y) :=
  ⟨add_mem hx.tri hy.tri, fun i k h => by simp [hx.cut i k h, hy.cut i k h], fun t i k h => by simp [hx.half t i k h, hy.half t i k h],
    fun t i k => by simp [hx.tie t, hy.tie t]⟩
theorem IsAllowedMatrix.neg (hy : IsAllowedMatrix s C T y) : IsAllowedMatrix s C T (-y) :=
  ⟨neg_mem hy.tri, fun i k h => by simp [hy.cut i k h], fun t i k h => by simp [hy.half t i k h], fun t i k => by simp [hy.tie t]⟩
theorem IsAllowedMatrix.sub (hx : IsAllowedMatrix s C T x) (hy : IsAllowedMatrix s C T y) : IsAllowedMatrix s C T (x - y) := sub_eq_add_neg x y ▸ hx.add hy.neg
theorem IsAllowedMatrix.map (hy : IsAllowedMatrix s C T y) (f : R →+* R') : IsAllowedMatrix s C T (y.map f) :=
  ⟨fun i k o => by simp [hy.tri i k o], fun i k h => by simp [hy.cut i k h], fun t i k h => by simp [hy.half t i k h],
    fun t i k => by simp [hy.tie t]⟩
theorem IsAllowedMatrix.allowed_mul_closed (G : T → Odd n) (t : Fin n → R) (hx : IsAllowedMatrix s C T x) (hy : IsAllowedMatrix s C T y) : IsAllowedMatrix s C T (triangularAlgebraMul t x y) := by
  refine ⟨(triangularAlgebraMul_mem_triangular t hx.tri hy.tri).1, ?_, fun h => ?_, fun h i k => ?_⟩ <;> rw [triangularAlgebraMul_eq_mul_of_triangular t hx.tri hy.tri]
  · exact mul_across hx.cut hy.cut
  · exact mul_across (hx.half h) (hy.half h)
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (Function.Involutive.toPerm tw (tw_tw (G h))) _ _ fun m => ?_).symm
    show _ = x (tw i) (tw m) * y (tw m) (tw k)
    rw [hx.tie h, hy.tie h]

theorem xt_apply_of_free {i k} (h : Free s C T Z i k) : xt s C T Z a i k = a i k := if_pos h
theorem xt_mem {I : Ideal R} (h : ∀ i k, Free s C T Z i k → a i k ∈ I) (i k) : xt s C T Z a i k ∈ I := by
  rw [freeEntryMatrix_apply]; split_ifs with u w
  exacts [h _ _ u, h _ _ w.2, zero_mem _]
theorem xt_map_ringHom (f : R →+* R') : (xt s C T Z a).map f = xt s C T Z (a.map f) := by
  ext i k; simp only [freeEntryMatrix_apply, Matrix.map_apply]; split_ifs <;> simp
theorem xt_congr_of_free {b : Mat n R} (h : ∀ i k, Free s C T Z i k → a i k = b i k) : xt s C T Z a = xt s C T Z b := by
  ext i k; simp only [freeEntryMatrix_apply]; split_ifs with u w
  exacts [h _ _ u, h _ _ w.2, rfl]

theorem twin (G : Good n C T Z) (t : T) {i k : Fin (n + 1)} (h : Free s C T Z (tw i) (tw k)) :
    i.1 = n / 2 + 1 + (tw i).1 ∧ k.1 = n / 2 + 1 + (tw k).1 ∧ Z = .univ := by
  have o := G.odd t
  have a := tw_lo o (h.2.2.2.2 t).1
  have b := tw_lo o (h.2.2.2.2 t).2
  rw [tw_tw o] at a b
  refine ⟨a, b, (G.erase t).resolve_left fun l => ?_⟩
  have := across_singleton.1 (across_mono l h.2.1)
  have := h.2.2.2.2 t
  omega

theorem pat_xt (G : Good n C T Z) : IsAllowedMatrix s C T (xt s C T Z a) := by
  refine ⟨fun i k o => ?_, fun i k o => ?_, fun t i k o => ?_, fun t i k => ?_⟩
  · rw [freeEntryMatrix_apply, if_neg fun h => h.2.2.2.1 o, if_neg]
    rintro ⟨t, h⟩
    obtain ⟨a, b, -⟩ := twin G t h
    have := h.2.2.2.1
    cases s <;> simp [Out] at this o <;> omega
  · rw [freeEntryMatrix_apply, if_neg fun h => h.2.2.1 o, if_neg]
    rintro ⟨t, h⟩
    obtain ⟨a, b, -⟩ := twin G t h
    rw [a, b] at o
    exact h.2.2.1 (G.sym t _ _ (h.2.2.2.2 t).1 (h.2.2.2.2 t).2 o)
  · have o := across_singleton.1 o
    rw [freeEntryMatrix_apply, if_neg fun h => by have := h.2.2.2.2 t; omega, if_neg]
    rintro ⟨t, h⟩
    obtain ⟨a, b, -⟩ := twin G t h
    omega
  · have o := G.odd t
    rw [freeEntryMatrix_apply, freeEntryMatrix_apply, tw_tw o, tw_tw o]
    by_cases u : Free s C T Z i k <;> by_cases w : Free s C T Z (tw i) (tw k)
    · have := (twin G t w).1
      have := (u.2.2.2.2 t).1
      omega
    · rw [if_neg w, if_pos ⟨t, u⟩, if_pos u]
    · rw [if_pos w, if_neg u, if_pos ⟨t, w⟩]
    · rw [if_neg w, if_neg u, if_neg fun h => u h.2, if_neg fun h => w h.2]

theorem erase_xt_eq_zero (G : Good n C T Z) : er Z (xt s C T Z a) = 0 := by
  ext i k
  rw [erase_apply₂]
  split_ifs with h; · rfl
  rw [freeEntryMatrix_apply, if_neg fun u => h u.2.1, if_neg]; · rfl
  rintro ⟨t, w⟩
  obtain ⟨a, b, e⟩ := twin G t w
  refine h (e ▸ (across_univ _ _).2 fun e' => w.1 ?_)
  rw [Fin.ext e']

theorem xt_eq_self_of_erase_eq_zero (G : Good n C T Z) (hy : IsAllowedMatrix s C T y) (e : er Z y = 0) : xt s C T Z y = y := by
  have z (i k : Fin (n + 1)) (h : ¬ Free s C T Z i k) (l : T → i.1 ≤ n / 2 ∧ k.1 ≤ n / 2) : y i k = 0 := by
    by_cases A : Across Z i k; swap
    · have := congrFun₂ e i k; rwa [erase_apply₂, if_neg A] at this
    by_contra ne
    exact h ⟨fun q => not_across_self Z i (by rw [← q] at A; exact A), A, fun c => ne (hy.cut i k c), fun c => ne (hy.tri i k c), l⟩
  ext i k
  rw [freeEntryMatrix_apply]
  split_ifs with u w
  · rfl
  · exact hy.tie w.1 i k
  by_cases t : T; swap
  · exact (z i k u fun h => absurd h t).symm
  have o := G.odd t
  by_cases a : i.1 ≤ n / 2 <;> by_cases b : k.1 ≤ n / 2
  · exact (z i k u fun _ => ⟨a, b⟩).symm
  · exact (hy.half t i k (across_singleton.2 (by omega))).symm
  · exact (hy.half t i k (across_singleton.2 (by omega))).symm
  · rw [← hy.tie t]
    have := tw_hi o a
    have := tw_hi o b
    have := i.2
    have := k.2
    obtain ⟨m, hm⟩ := o
    exact (z _ _ (fun h => w ⟨t, h⟩) fun _ => ⟨by omega, by omega⟩).symm

theorem swap_invariant_iff_halves_eq (o : Odd n) (half : ∀ i k : Fin (n + 1), Across {n / 2} i k → y i k = 0) :
    (∀ i k : Fin (n + 1), y (tw i) (tw k) = y i k) ↔
      ∀ i k : Fin (n / 2 + 1), y (sh 0 i) (sh 0 k) = y (sh (n / 2 + 1) i) (sh (n / 2 + 1) k) := by
  have s0 (j : Fin (n / 2 + 1)) : (sh 0 j : Fin (n + 1)).1 = j.1 := by
    simp only [sh, Fin.val_ofNat, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  have s1 (j : Fin (n / 2 + 1)) : (sh (n / 2 + 1) j : Fin (n + 1)) = tw (sh 0 j) := by
    ext; simp only [tw]; simp only [sh, Fin.val_ofNat, zero_add, Nat.add_mod_mod]
  simp only [s1]
  refine ⟨fun h i k => (h _ _).symm, fun h => ?_⟩
  have lo (i k : Fin (n + 1)) (a : i.1 ≤ n / 2) (b : k.1 ≤ n / 2) : y (tw i) (tw k) = y i k := by
    have := h ⟨i, by omega⟩ ⟨k, by omega⟩
    rw [show (sh 0 (⟨i, by omega⟩ : Fin (n / 2 + 1)) : Fin (n + 1)) = i from Fin.ext (s0 _),
      show (sh 0 (⟨k, by omega⟩ : Fin (n / 2 + 1)) : Fin (n + 1)) = k from Fin.ext (s0 _)] at this
    exact this.symm
  intro i k
  have := i.2
  have := k.2
  have ⟨m, hm⟩ := o
  by_cases a : i.1 ≤ n / 2 <;> by_cases b : k.1 ≤ n / 2
  · exact lo i k a b
  · have := tw_lo o a; have := tw_hi o b
    rw [half i k (across_singleton.2 (by omega)), half _ _ (across_singleton.2 (by omega))]
  · have := tw_hi o a; have := tw_lo o b
    rw [half i k (across_singleton.2 (by omega)), half _ _ (across_singleton.2 (by omega))]
  · have := tw_hi o a; have := tw_hi o b
    rw [← lo (tw i) (tw k) (by omega) (by omega), tw_tw o, tw_tw o]

end ArtinAllFieldsProofs.LocalCocycleObstruction
