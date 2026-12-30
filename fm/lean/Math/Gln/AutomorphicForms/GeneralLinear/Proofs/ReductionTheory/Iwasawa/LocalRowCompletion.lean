import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaCompactSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {m : ℕ}

def swapWithLast (i : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)

theorem sw_eq_self_iff_eq_last (i l : Fin (m + 1)) : swapWithLast i l = i ↔ l = Fin.last m := by
  unfold swapWithLast; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

theorem swap_swap_index (i l : Fin (m + 1)) : swapWithLast i (swapWithLast i l) = l := Equiv.swap_apply_self _ _ _

def RowCompletionMatrix {R : Type} [CommRing R] (i : Fin (m + 1)) (u : Fin (m + 1) → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun j l => if j = Fin.last m then u l else if l = swapWithLast i j then 1 else 0

def RowCompletionInverse {R : Type} [CommRing R] (i : Fin (m + 1)) (u : Fin (m + 1) → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun j l => if j = i then (if l = Fin.last m then 1 else -u (swapWithLast i l)) else if l = swapWithLast i j then 1 else 0

theorem rowCompletionMatrix_mul_inverse {R : Type} [CommRing R] (i : Fin (m + 1)) (u : Fin (m + 1) → R) (hu : u i = 1) : RowCompletionMatrix i u * RowCompletionInverse i u = 1 := by
  ext j l
  rw [mul_apply, one_apply]
  by_cases hj : j = Fin.last m
  · subst hj
    simp only [RowCompletionMatrix, of_apply, if_true]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∀ k ∈ Finset.univ.erase i, u k * RowCompletionInverse i u k l = if k = swapWithLast i l then u k else 0 := by
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.1 hk).1
      simp only [RowCompletionInverse, of_apply, if_neg hki]
      by_cases e : k = swapWithLast i l
      · rw [if_pos e, if_pos (by rw [e, swap_swap_index]), mul_one]
      · rw [if_neg e, if_neg (by intro h; apply e; rw [h, swap_swap_index]), mul_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp only [RowCompletionInverse, of_apply, if_true, hu, one_mul, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, sw_eq_self_iff_eq_last]
    by_cases hl : l = Fin.last m
    · subst hl; simp
    · rw [if_neg hl, if_neg (Ne.symm hl), if_pos hl]; ring
  · simp only [RowCompletionMatrix, of_apply, if_neg hj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have : swapWithLast i j ≠ i := fun h => hj ((sw_eq_self_iff_eq_last i j).1 h)
    simp only [RowCompletionInverse, of_apply, if_neg this, swap_swap_index]
    by_cases h : j = l
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]

theorem norm_rowCompletionMatrix_le_one {K : Type} [NormedField K] (i : Fin (m + 1)) (u : Fin (m + 1) → K) (hu : ∀ l, ‖u l‖ ≤ 1) (j l : Fin (m + 1)) :
    ‖RowCompletionMatrix i u j l‖ ≤ 1 ∧ ‖RowCompletionInverse i u j l‖ ≤ 1 := by
  simp only [RowCompletionMatrix, RowCompletionInverse, of_apply]
  constructor <;> split_ifs <;> simp [norm_neg, hu]

def maxNormIndex {K : Type} [NormedField K] (r : Fin (m + 1) → K) : Fin (m + 1) :=
  (Finset.exists_max_image Finset.univ (fun j => ‖r j‖) Finset.univ_nonempty).choose

theorem norm_le_norm_maxNormIndex {K : Type} [NormedField K] (r : Fin (m + 1) → K) (j : Fin (m + 1)) : ‖r j‖ ≤ ‖r (maxNormIndex r)‖ :=
  (Finset.exists_max_image Finset.univ (fun j => ‖r j‖) Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ _)

theorem apply_maxNormIndex_ne_zero {K : Type} [NormedField K] (r : Fin (m + 1) → K) (h : r ≠ 0) : r (maxNormIndex r) ≠ 0 := by
  intro e; apply h; funext j
  have := norm_le_norm_maxNormIndex r j; rw [e, norm_zero] at this
  exact norm_le_zero_iff.1 this

def uu {K : Type} [NormedField K] (r : Fin (m + 1) → K) (j : Fin (m + 1)) : K := r j / r (maxNormIndex r)

theorem uu_norm_le_one_and_eq_mul_uu {K : Type} [NormedField K] (r : Fin (m + 1) → K) (h : r ≠ 0) :
    (∀ j, ‖uu r j‖ ≤ 1) ∧ uu r (maxNormIndex r) = 1 ∧ ∀ j, r j = r (maxNormIndex r) * uu r j := by
  have h0 := apply_maxNormIndex_ne_zero r h
  refine ⟨fun j => ?_, div_self h0, fun j => ?_⟩
  · rw [uu, norm_div, div_le_one (norm_pos_iff.2 h0)]; exact norm_le_norm_maxNormIndex r j
  · rw [uu, mul_div_cancel₀ _ h0]

theorem last_eq_apply_last {α : Type} [AddCommMonoid α] (x : Fin (m + 1) → α) : lastEntry x = x (Fin.last m) := by
  unfold lastEntry
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro b _ hb; rw [if_neg]; intro e; apply hb; ext; simp; omega
  · simp

theorem lastRow_eq_val_last₄ {R : Type} [CommRing R] (g : GL (Fin (m + 1)) R) : lastRow₄ g = g.val (Fin.last m) := last_eq_apply_last _

theorem row_ne {R K : Type} [CommRing R] [Field K] (φ : R →+* K) (g : GL (Fin (m + 1)) R) :
    (fun j => φ (g.val (Fin.last m) j)) ≠ 0 := by
  intro e
  have h1 := congrArg (fun M : Matrix _ _ R => φ (M (Fin.last m) (Fin.last m))) g.val_inv
  simp only [mul_apply, map_sum, map_mul, one_apply_eq, map_one] at h1
  have : ∀ j, φ (g.val (Fin.last m) j) = 0 := fun j => congrFun e j
  simp [this] at h1

theorem hom_mul {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K) (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (A' B' : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hA : ∀ j l, φ (A j l) = A' j l) (hB : ∀ j l, φ (B j l) = B' j l)
    (j l : Fin (m + 1)) : φ ((A * B) j l) = (A' * B') j l := by
  simp [mul_apply, map_sum, hA, hB]

theorem hom_one {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K) (j l : Fin (m + 1)) :
    φ ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) j l) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) j l := by
  rw [one_apply, one_apply]; split_ifs <;> simp

theorem map_mul_entry_eq_map_one_entry {R K : Type} [CommRing R] [NormedField K] (φ : R →+* K) (r : Fin (m + 1) → K) (hr : r ≠ 0)
    (M N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hM : ∀ j l, φ (M j l) = RowCompletionMatrix (maxNormIndex r) (uu r) j l)
    (hN : ∀ j l, φ (N j l) = RowCompletionInverse (maxNormIndex r) (uu r) j l) (j l : Fin (m + 1)) :
    φ ((M * N) j l) = φ ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) j l) := by
  rw [hom_mul φ M N _ _ hM hN, rowCompletionMatrix_mul_inverse _ _ (uu_norm_le_one_and_eq_mul_uu r hr).2.1, hom_one]

end GeneralLinearForms.Proofs₂.IwasawaCompactSets
