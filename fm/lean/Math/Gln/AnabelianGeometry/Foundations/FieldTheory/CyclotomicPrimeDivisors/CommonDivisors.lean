import Mathlib

namespace PadicSections
namespace G

theorem sub_one_dvd_geom_sum_sub_natCast (x : ℤ) (n : ℕ) : (x - 1) ∣ (∑ i ∈ Finset.range n, x ^ i) - (n : ℤ) := by
  have h : (∑ i ∈ Finset.range n, x ^ i) - (n : ℤ) = ∑ i ∈ Finset.range n, (x ^ i - 1) := by
    simp [Finset.sum_sub_distrib]
  rw [h]
  refine Finset.dvd_sum fun i _ => ?_
  simpa using sub_dvd_pow_sub_pow x 1 i

theorem lt_geom_sum_of_two_le (x l : ℕ) (hx : 2 ≤ x) (hl : 2 ≤ l) : l < ∑ i ∈ Finset.range l, x ^ i := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h1 : ∀ i ∈ Finset.range m, 2 ≤ x ^ (i + 1) :=
    fun i _ => le_trans hx (Nat.le_self_pow (by omega) x)
  have h2 := Finset.card_nsmul_le_sum (Finset.range m) (fun i => x ^ (i + 1)) 2 h1
  simp only [Finset.card_range, smul_eq_mul] at h2
  simp only [pow_zero]
  omega

def towerPow (q l k : ℕ) : ℕ := q ^ (l ^ k)

def towerGeomSum (q l k : ℕ) : ℕ := ∑ i ∈ Finset.range l, towerPow q l k ^ i

theorem two_le_towerPow (q l k : ℕ) (hq : 2 ≤ q) (hl : 1 ≤ l) : 2 ≤ towerPow q l k :=
  le_trans hq (Nat.le_self_pow (pow_pos hl k).ne' q)

theorem towerPow_succ (q l k : ℕ) : towerPow q l (k + 1) = towerPow q l k ^ l := by
  simp [towerPow, pow_succ, pow_mul]

theorem towerGeomSum_dvd_towerPow_succ_sub_one (q l k : ℕ) (hq : 2 ≤ q) (hl : 1 ≤ l) :
    towerGeomSum q l k ∣ towerPow q l (k + 1) - 1 := by
  have h1 : 1 ≤ towerPow q l (k + 1) := le_trans (by norm_num) (two_le_towerPow q l (k + 1) hq hl)
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub h1, towerPow_succ]
  unfold towerGeomSum
  push_cast
  exact Dvd.intro _ (geom_sum_mul _ _)

theorem towerPow_sub_one_dvd_of_lt (q l j k : ℕ) (hjk : j < k) :
    towerPow q l (j + 1) - 1 ∣ towerPow q l k - 1 := by
  have h : towerPow q l k = towerPow q l (j + 1) ^ (l ^ (k - (j + 1))) := by
    unfold towerPow
    rw [← pow_mul, ← pow_add]
    congr 2
    omega
  rw [h]
  simpa using Nat.sub_dvd_pow_sub_pow (towerPow q l (j + 1)) 1 (l ^ (k - (j + 1)))

theorem dvd_of_dvd_towerGeomSum_of_lt (q l j k d : ℕ) (hq : 2 ≤ q) (hl : 1 ≤ l) (hjk : j < k)
    (hj : d ∣ towerGeomSum q l j) (hk : d ∣ towerGeomSum q l k) : d ∣ l := by
  have h1 : d ∣ towerPow q l k - 1 :=
    dvd_trans hj (dvd_trans (towerGeomSum_dvd_towerPow_succ_sub_one q l j hq hl) (towerPow_sub_one_dvd_of_lt q l j k hjk))
  have h2 : 1 ≤ towerPow q l k := le_trans (by norm_num) (two_le_towerPow q l k hq hl)
  have h3 : ((towerPow q l k - 1 : ℕ) : ℤ) ∣ (towerGeomSum q l k : ℤ) - (l : ℤ) := by
    rw [Nat.cast_sub h2]
    unfold towerGeomSum
    push_cast
    exact sub_one_dvd_geom_sum_sub_natCast _ _
  have h4 : (d : ℤ) ∣ (towerGeomSum q l k : ℤ) - (l : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr h1) h3
  have h5 : (d : ℤ) ∣ (l : ℤ) := by
    have := dvd_sub (Int.natCast_dvd_natCast.mpr hk) h4
    simpa using this
  exact Int.natCast_dvd_natCast.mp h5

end G
end PadicSections
