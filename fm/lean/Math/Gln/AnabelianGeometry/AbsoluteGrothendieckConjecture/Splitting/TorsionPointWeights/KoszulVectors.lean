import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open Matrix

def koszulVector₃ {R : Type} [CommRing R] {m : ℕ} (c : Fin m → R) (l j : Fin m) : Fin m → R :=
  Pi.single j (c l) - Pi.single l (c j)

theorem kos_dot {R : Type} [CommRing R] {m : ℕ} (c : Fin m → R) (l j : Fin m) : koszulVector₃ c l j ⬝ᵥ c = 0 := by
  simp only [koszulVector₃, sub_dotProduct, single_dotProduct]; ring

theorem eq_sum_koszulVector_of_dotProduct_eq_zero {K : Type} [Field K] {m : ℕ} (c : Fin m → K) (l0 : Fin m) (hl0 : c l0 ≠ 0)
    (y : Fin m → K) (hy : y ⬝ᵥ c = 0) : y = ∑ j, (y j / c l0) • koszulVector₃ c l0 j := by
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, koszulVector₃, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
    Pi.single_apply]
  have h1 : ∑ j, y j / c l0 * (if r = j then c l0 else 0) = y r := by
    rw [Finset.sum_eq_single r (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [if_true]
    field_simp
  have h2 : ∑ j, y j / c l0 * (if r = l0 then c j else 0) = 0 := by
    by_cases hr : r = l0
    · simp only [hr, if_true]
      rw [show (∑ j, y j / c l0 * c j) = (y ⬝ᵥ c) / c l0 by
        rw [dotProduct, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring, hy, zero_div]
    · simp [hr]
  rw [h1, h2, sub_zero]

theorem mem_of_kos {K : Type} [Field K] {m : ℕ} (S : Submodule K (Fin m → K)) (c : Fin m → K) (l0 : Fin m)
    (hl0 : c l0 ≠ 0) (hS : ∀ j, koszulVector₃ c l0 j ∈ S) (y : Fin m → K) (hy : y ⬝ᵥ c = 0) : y ∈ S := by
  rw [eq_sum_koszulVector_of_dotProduct_eq_zero c l0 hl0 y hy]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hS j)

theorem top_of_kos2 {K : Type} [Field K] {m : ℕ} (S : Submodule K (Fin m → K)) (c d : Fin m → K) (a b : Fin m)
    (hab : c a * d b - c b * d a ≠ 0) (hc : ∀ l j, koszulVector₃ c l j ∈ S) (hd : ∀ l j, koszulVector₃ d l j ∈ S)
    (x : Fin m → K) : x ∈ S := by
  have hm : koszulVector₃ d b a ⬝ᵥ c = c a * d b - c b * d a := by
    simp only [koszulVector₃, sub_dotProduct, single_dotProduct]; ring
  set t := (x ⬝ᵥ c) / (koszulVector₃ d b a ⬝ᵥ c)
  have hy : (x - t • koszulVector₃ d b a) ⬝ᵥ c = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    simp only [t]
    rw [hm]; field_simp; ring
  have hpiv : c a ≠ 0 ∨ c b ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hab (by rw [hn.1, hn.2]; ring)
  have hyS : x - t • koszulVector₃ d b a ∈ S := by
    rcases hpiv with h | h
    · exact mem_of_kos S c a h (fun j => hc a j) _ hy
    · exact mem_of_kos S c b h (fun j => hc b j) _ hy
  have := S.add_mem hyS (S.smul_mem t (hd b a))
  simpa using this

end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
