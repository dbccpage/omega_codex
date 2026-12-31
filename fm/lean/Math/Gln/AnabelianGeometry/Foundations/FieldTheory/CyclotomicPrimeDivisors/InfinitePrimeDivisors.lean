import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CyclotomicPrimeDivisors.CommonDivisors

namespace PadicSections
namespace G

theorem sq_dvd_towerGeomSum_of_no_other_prime (q l k : ℕ) (hq : 2 ≤ q) (hl : l.Prime)
    (h : ¬ ∃ r, r.Prime ∧ r ≠ l ∧ r ∣ towerGeomSum q l k) : l ^ 2 ∣ towerGeomSum q l k := by
  have hgt : l < towerGeomSum q l k := lt_geom_sum_of_two_le _ l (two_le_towerPow q l k hq hl.one_lt.le) hl.two_le
  have hne : towerGeomSum q l k ≠ 0 := by omega
  have hu : ∀ {d : ℕ}, d.Prime → d ∣ towerGeomSum q l k → d = l := by
    intro d hd hdv
    by_contra hdl
    exact h ⟨d, hd, hdl, hdv⟩
  have he := Nat.eq_prime_pow_of_unique_prime_dvd hne hu
  rw [he]
  apply pow_dvd_pow
  by_contra hlt
  push Not at hlt
  have : (towerGeomSum q l k).primeFactorsList.length ≤ 1 := by omega
  have hle : towerGeomSum q l k ≤ l :=
    calc towerGeomSum q l k = l ^ (towerGeomSum q l k).primeFactorsList.length := he
      _ ≤ l ^ 1 := Nat.pow_le_pow_right hl.pos this
      _ = l := pow_one l
  omega

theorem exists_prime_dvd_towerGeomSum_or_succ (q l n : ℕ) (hq : 2 ≤ q) (hl : l.Prime) :
    (∃ r, r.Prime ∧ r ≠ l ∧ r ∣ towerGeomSum q l n) ∨
      (∃ r, r.Prime ∧ r ≠ l ∧ r ∣ towerGeomSum q l (n + 1)) := by
  by_contra h
  push Not at h
  have h1 := sq_dvd_towerGeomSum_of_no_other_prime q l n hq hl (by push Not; exact h.1)
  have h2 := sq_dvd_towerGeomSum_of_no_other_prime q l (n + 1) hq hl (by push Not; exact h.2)
  have h3 := dvd_of_dvd_towerGeomSum_of_lt q l n (n + 1) (l ^ 2) hq hl.one_lt.le (by omega) h1 h2
  have h4 := Nat.le_of_dvd hl.pos h3
  have h5 : l < l ^ 2 := by nlinarith [hl.two_le]
  omega

theorem infinite_primes_dvd_pow_prime_pow_sub_one (q l : ℕ) (hq : 2 ≤ q) (hl : l.Prime) :
    {r : ℕ | r.Prime ∧ r ≠ l ∧ ∃ k, r ∣ q ^ (l ^ k) - 1}.Infinite := by
  classical
  let s : Set ℕ := {k | ∃ r, r.Prime ∧ r ≠ l ∧ r ∣ towerGeomSum q l k}
  let f : ℕ → ℕ := fun k => if h : ∃ r, r.Prime ∧ r ≠ l ∧ r ∣ towerGeomSum q l k then
    Classical.choose h else 0
  have hf : ∀ k ∈ s, (f k).Prime ∧ f k ≠ l ∧ f k ∣ towerGeomSum q l k := by
    intro k hk
    have hk' : ∃ r, r.Prime ∧ r ≠ l ∧ r ∣ towerGeomSum q l k := hk
    simp only [f, dif_pos hk']
    exact Classical.choose_spec hk'
  have hs : s.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    rcases exists_prime_dvd_towerGeomSum_or_succ q l (a + 1) hq hl with h | h
    · exact ⟨a + 1, h, by omega⟩
    · exact ⟨a + 2, h, by omega⟩
  refine Set.infinite_of_injOn_mapsTo (f := f) (s := s) ?_ ?_ hs
  · intro j hj k hk hjk
    by_contra hne
    have hfj := hf j hj
    have hfk := hf k hk
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := dvd_of_dvd_towerGeomSum_of_lt q l j k (f j) hq hl.one_lt.le h hfj.2.2 (hjk ▸ hfk.2.2)
      exact hfj.2.1 ((Nat.prime_dvd_prime_iff_eq hfj.1 hl).mp this)
    · have := dvd_of_dvd_towerGeomSum_of_lt q l k j (f k) hq hl.one_lt.le h hfk.2.2 (hjk ▸ hfj.2.2)
      exact hfk.2.1 ((Nat.prime_dvd_prime_iff_eq hfk.1 hl).mp this)
  · intro k hk
    have hfk := hf k hk
    exact ⟨hfk.1, hfk.2.1, k + 1, dvd_trans hfk.2.2 (towerGeomSum_dvd_towerPow_succ_sub_one q l k hq hl.one_lt.le)⟩

end G
end PadicSections
