import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.CarreDuChamp
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset

section abstract
variable {R : Type} [CommRing R]

lemma sum_range_telescope_int (ψ : ℤ → R) (m : ℕ) : ∑ k ∈ range m, (ψ k - ψ (k - 1)) = ψ (m - 1) - ψ (-1) := by
  have := Finset.sum_range_sub (fun i : ℕ => ψ ((i : ℤ) - 1)) m
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_zero, zero_sub] at this
  exact this

lemma pair_id (u v : ℤ → R) (a b : R) (hu : ∀ k, a * u k = u (k + 1) + u (k - 1))
    (hv : ∀ k, b * v k = v (k + 1) + v (k - 1)) (hu0 : u 0 = 2) (hv0 : v 0 = 2) (hu1 : u (-1) = a)
    (hv1 : v (-1) = b) (hu1' : u 1 = a) (hv1' : v 1 = b) (m : ℕ) :
    (a - b) * ∑ k ∈ range m, (u k * v (m - k) + v k * u (m - k)) =
      2 * ((u (m + 1) - u (m - 1)) - (v (m + 1) - v (m - 1))) := by
  set ψ : ℤ → R := fun j => u (j + 1) * v (m - j) - u j * v (m - j - 1) with hψ
  set φ : ℤ → R := fun j => v (j + 1) * u (m - j) - v j * u (m - j - 1) with hφ
  have e : ∀ k : ℕ, (a - b) * (u k * v (m - k) + v k * u (m - k)) = (ψ k - ψ (k - 1)) - (φ k - φ (k - 1)) := by
    intro k
    have h1 := hu k; have h2 := hv ((m : ℤ) - k); have h3 := hv k; have h4 := hu ((m : ℤ) - k)
    simp only [hψ, hφ, show (k : ℤ) - 1 + 1 = k by ring,
      show (m : ℤ) - (k - 1) = m - k + 1 by ring, show (m : ℤ) - k + 1 - 1 = m - k by ring]
    linear_combination v (m - k) * h1 - u k * h2 - u (m - k) * h3 + v k * h4
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, sum_range_telescope_int, sum_range_telescope_int]
  simp only [hψ, hφ, show ((m : ℤ) - 1 + 1) = m by ring,
    show (m : ℤ) - (m - 1) = 1 by ring, show (1 : ℤ) - 1 = 0 by ring,
    show (-1 : ℤ) + 1 = 0 by ring, show (m : ℤ) - -1 = m + 1 by ring,
    show (m : ℤ) + 1 - 1 = m by ring, hu0, hv0, hu1, hv1, hu1', hv1']
  ring

lemma prod_eigen {ι : Type} (d : R → R) (hd : ∀ x y, d (x * y) = x * d y + y * d x) (hd1 : d 1 = 0)
    (s : Finset ι) (f c : ι → R) (h : ∀ i ∈ s, d (f i) = c i * f i) :
    d (∏ i ∈ s, f i) = (∑ i ∈ s, c i) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hd1]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, hd, ih fun i hi => h i (mem_insert_of_mem hi), h a (mem_insert_self a s)]
    ring

lemma sum_split {n : ℕ} (f : Fin n → Fin n → R) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ i, ∑ j ∈ Ioi i, (f i j + f j i) := by
  have h1 : ∀ i, ∑ j, f i j = f i i + ∑ j, (if i < j then f i j else 0) + ∑ j, (if j < i then f i j else 0) := by
    intro i
    have : f i i = ∑ j, (if j = i then f i j else 0) := by simp
    rw [this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.2 h.le]
  simp only [h1, Finset.sum_add_distrib]
  have h2 : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, (if i < j then f j i else 0) := by
    rw [Finset.sum_comm]
  have h3 : ∀ i : Fin n, ∑ j, (if i < j then f i j else 0) + ∑ j, (if i < j then f j i else 0) =
      ∑ j ∈ Ioi i, (f i j + f j i) := by
    intro i
    rw [← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not univ (fun j => i < j)]
    have hf : (univ.filter fun j => i < j) = Ioi i := by ext j; simp
    rw [hf, Finset.sum_eq_zero (s := univ.filter fun j => ¬ i < j) fun j hj => by
      simp only [mem_filter] at hj; simp [hj.2]]
    rw [add_zero]
    exact Finset.sum_congr rfl fun j hj => by simp [mem_Ioi.1 hj]
  rw [h2, add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h3 i]
  simp only [Finset.sum_add_distrib]

end abstract

end ArtinGaloisProofs.SymplecticWeylMoments
