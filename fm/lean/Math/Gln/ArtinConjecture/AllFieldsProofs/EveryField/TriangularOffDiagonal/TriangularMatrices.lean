import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.TriangularFamilyFilling
variable {n : ℕ} {R : Type} [CommRing R]

def OrientedLe (b : Bool) (i k : Fin (n + 1)) : Prop := if b then i ≤ k else k ≤ i

instance (b : Bool) (i k : Fin (n + 1)) : Decidable (OrientedLe b i k) := by unfold OrientedLe; infer_instance

abbrev dst (i k : Fin (n + 1)) : ℕ := Nat.dist i.val k.val

theorem le_refl' (b : Bool) (i : Fin (n + 1)) : OrientedLe b i i := by cases b <;> simp only [OrientedLe, Bool.false_eq_true, if_false, if_true, le_refl]

theorem le_trans' {b : Bool} {i j k : Fin (n + 1)} (h1 : OrientedLe b i j) (h2 : OrientedLe b j k) : OrientedLe b i k := by
  cases b <;> simp only [OrientedLe, Bool.false_eq_true, if_false, if_true, Fin.le_def] at h1 h2 ⊢ <;> omega

theorem le_antisymm' {b : Bool} {i k : Fin (n + 1)} (h1 : OrientedLe b i k) (h2 : OrientedLe b k i) : i = k := by
  apply Fin.ext; cases b <;> simp only [OrientedLe, Bool.false_eq_true, if_false, if_true, Fin.le_def] at h1 h2 <;> omega

theorem indexDist_add {b : Bool} {i j k : Fin (n + 1)} (h1 : OrientedLe b i j) (h2 : OrientedLe b j k) : dst i k = dst i j + dst j k := by
  cases b <;> simp only [OrientedLe, Bool.false_eq_true, if_false, if_true, Fin.le_def] at h1 h2 <;> simp only [dst, Nat.dist] <;> omega

@[simp] theorem indexDist_self (i : Fin (n + 1)) : dst i i = 0 := by simp [dst]

theorem indexDist_pos {i k : Fin (n + 1)} (h : i ≠ k) : 0 < dst i k := by
  have : i.val ≠ k.val := fun e => h (Fin.ext e)
  simp only [dst, Nat.dist]; omega

theorem ne_of_indexDist_pos {i k : Fin (n + 1)} (h : 0 < dst i k) : i ≠ k := by
  rintro rfl; simp at h

theorem indexDist_le (i k : Fin (n + 1)) : dst i k ≤ n := by
  have := i.isLt; have := k.isLt; simp only [dst, Nat.dist]; omega

def IsTriangularOriented (b : Bool) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop := ∀ i k, ¬ OrientedLe b i k → M i k = 0

theorem term_zero {b : Bool} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsTriangularOriented b M) (hN : IsTriangularOriented b N)
    {i j k : Fin (n + 1)} (h : ¬ (OrientedLe b i j ∧ OrientedLe b j k)) : M i j * N j k = 0 := by
  by_cases h1 : OrientedLe b i j
  · rw [hN j k (fun h2 => h ⟨h1, h2⟩), mul_zero]
  · rw [hM i j h1, zero_mul]

theorem IsTriangularOriented.mul {b : Bool} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsTriangularOriented b M) (hN : IsTriangularOriented b N) :
    IsTriangularOriented b (M * N) := by
  intro i k hik
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => term_zero hM hN fun h => hik (le_trans' h.1 h.2)

def mid (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i k : Fin (n + 1)) : R :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ≠ k), M i j * N j k

theorem mul_apply_split (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {i k : Fin (n + 1)} (hik : i ≠ k) :
    (M * N) i k = M i i * N i k + M i k * N k k + mid M N i k := by
  rw [Matrix.mul_apply, mid, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ≠ i ∧ j ≠ k)]
  have : Finset.univ.filter (fun j => ¬ (j ≠ i ∧ j ≠ k)) = {i, k} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [this, Finset.sum_pair hik]; ring

theorem mid_congr {b : Bool} {M N M' N' : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsTriangularOriented b M) (hN : IsTriangularOriented b N)
    (hM' : IsTriangularOriented b M') (hN' : IsTriangularOriented b N') {i k : Fin (n + 1)}
    (eM : ∀ j l, dst j l < dst i k → M j l = M' j l) (eN : ∀ j l, dst j l < dst i k → N j l = N' j l) :
    mid M N i k = mid M' N' i k := by
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  by_cases h : OrientedLe b i j ∧ OrientedLe b j k
  · have hd := indexDist_add h.1 h.2
    have p1 := indexDist_pos (Ne.symm hj.1)
    have p2 := indexDist_pos hj.2
    rw [eM i j (by omega), eN j k (by omega)]
  · rw [term_zero hM hN h, term_zero hM' hN' h]

theorem mul_congr_entry {b : Bool} {M N M' N' : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsTriangularOriented b M) (hN : IsTriangularOriented b N)
    (hM' : IsTriangularOriented b M') (hN' : IsTriangularOriented b N') {i k : Fin (n + 1)} {d : ℕ} (hd : dst i k ≤ d)
    (eM : ∀ j l, dst j l ≤ d → M j l = M' j l) (eN : ∀ j l, dst j l ≤ d → N j l = N' j l) :
    (M * N) i k = (M' * N') i k := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : OrientedLe b i j ∧ OrientedLe b j k
  · have := indexDist_add h.1 h.2
    rw [eM i j (by omega), eN j k (by omega)]
  · rw [term_zero hM hN h, term_zero hM' hN' h]

def scale (κ : R) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i k => κ ^ dst i k * M i k

@[simp] theorem scale_apply (κ : R) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i k : Fin (n + 1)) :
    scale κ M i k = κ ^ dst i k * M i k := rfl

theorem IsTriangularOriented.scale {b : Bool} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : IsTriangularOriented b M) (κ : R) : IsTriangularOriented b (scale κ M) :=
  fun i k hik => by simp [h i k hik]

theorem scale_term {b : Bool} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsTriangularOriented b M) (hN : IsTriangularOriented b N) (κ : R)
    (i j k : Fin (n + 1)) : scale κ M i j * scale κ N j k = κ ^ dst i k * (M i j * N j k) := by
  simp only [scale_apply]
  by_cases h : OrientedLe b i j ∧ OrientedLe b j k
  · rw [indexDist_add h.1 h.2, pow_add]; ring
  · rw [show κ ^ dst i j * M i j * (κ ^ dst j k * N j k) = (κ ^ dst i j * κ ^ dst j k) * (M i j * N j k) by ring,
      term_zero hM hN h]; simp

theorem scale_mul {b : Bool} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsTriangularOriented b M) (hN : IsTriangularOriented b N) (κ : R) :
    scale κ M * scale κ N = scale κ (M * N) := by
  ext i k
  rw [Matrix.mul_apply, scale_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => scale_term hM hN κ i j k

theorem mid_scale {b : Bool} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsTriangularOriented b M) (hN : IsTriangularOriented b N) (κ : R)
    (i k : Fin (n + 1)) : mid (scale κ M) (scale κ N) i k = κ ^ dst i k * mid M N i k := by
  rw [mid, mid, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => scale_term hM hN κ i j k

theorem scale_map {S : Type} [CommRing S] (φ : R →+* S) (κ : R) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (scale κ M).map φ = scale (φ κ) (M.map φ) := by
  ext i k; simp [map_mul, map_pow]

theorem mid_map {S : Type} [CommRing S] (φ : R →+* S) (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i k : Fin (n + 1)) : φ (mid M N i k) = mid (M.map φ) (N.map φ) i k := by
  simp [mid, map_sum, map_mul]

end ArtinAllFieldsProofs.TriangularFamilyFilling
