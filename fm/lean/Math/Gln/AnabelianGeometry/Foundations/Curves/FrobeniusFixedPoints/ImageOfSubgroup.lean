import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels

theorem map_mem_map_inf_of_not_dvd {G : Type} [AddCommGroup G] (l : ℕ) (hl : l.Prime) (P0 : AddSubgroup G) (φ : G →+ G)
    (hφ : ∀ x ∈ P0, ∀ N : ℕ, ¬ l ∣ N → N • x = 0 → φ x = 0)
    (Am Aj : AddSubgroup G) (hfin : (Aj : Set G).Finite) (R : ℕ) (hR : ¬ l ∣ R)
    (hRx : ∀ x ∈ Aj, R • x ∈ Am) : ∀ x ∈ Aj, x ∈ P0 → φ x ∈ (Am ⊓ P0).map φ := by
  intro x hxj hxP
  have hfo : IsOfFinAddOrder x := by
    have : Finite Aj := hfin.to_subtype
    have h := isOfFinAddOrder_of_finite (⟨x, hxj⟩ : Aj)
    simpa using (Aj.subtype.isOfFinAddOrder h)
  set n := addOrderOf x with hn
  have hn0 : n ≠ 0 := (addOrderOf_pos_iff.2 hfo).ne'
  have hnx : n • x = 0 := addOrderOf_nsmul_eq_zero x
  obtain ⟨e, n', hn', hne⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 l hl.ne_one
  have hc1 : Nat.Coprime (l ^ e) n' := Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hl).2 hn')
  have hb1 := Nat.gcd_eq_gcd_ab (l ^ e) n'
  rw [hc1.gcd_eq_one, Nat.cast_one] at hb1
  set a := Nat.gcdA (l ^ e) n'
  set b := Nat.gcdB (l ^ e) n'
  have hnc : (n : ℤ) = ((l ^ e : ℕ) : ℤ) * (n' : ℤ) := by exact_mod_cast hne
  have hnz : (n : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hnx
  set x1 := ((n' : ℤ) * b) • x
  set x2 := (((l ^ e : ℕ) : ℤ) * a) • x
  have hx12 : x = x1 + x2 := by
    rw [← add_smul, add_comm, ← hb1, one_smul]
  have hx2 : φ x2 = 0 := by
    refine hφ x2 (P0.zsmul_mem hxP _) n' hn' ?_
    · rw [← natCast_zsmul, smul_smul, show (n' : ℤ) * (((l ^ e : ℕ) : ℤ) * a) = a * (n : ℤ) by
        rw [hnc]; ring, mul_smul, hnz, smul_zero]
  have hx1 : ((l ^ e : ℕ) : ℤ) • x1 = 0 := by
    rw [smul_smul, show ((l ^ e : ℕ) : ℤ) * ((n' : ℤ) * b) = b * (n : ℤ) by rw [hnc]; ring, mul_smul, hnz,
      smul_zero]
  have hc2 : Nat.Coprime R (l ^ e) := Nat.Coprime.pow_right e
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).2 hR))
  have hb2 := Nat.gcd_eq_gcd_ab R (l ^ e)
  rw [hc2.gcd_eq_one, Nat.cast_one] at hb2
  have hx1' : x1 = Nat.gcdA R (l ^ e) • ((R : ℤ) • x1) := by
    rw [smul_smul, mul_comm]
    have : x1 = ((R : ℤ) * Nat.gcdA R (l ^ e) + ((l ^ e : ℕ) : ℤ) * Nat.gcdB R (l ^ e)) • x1 := by
      rw [← hb2, one_smul]
    conv_lhs => rw [this]
    rw [add_smul, mul_comm ((l ^ e : ℕ) : ℤ), mul_smul _ ((l ^ e : ℕ) : ℤ), hx1, smul_zero, add_zero]
  have hR1 : (R : ℤ) • x1 ∈ Am ⊓ P0 := by
    refine ⟨?_, P0.zsmul_mem (P0.zsmul_mem hxP _) _⟩
    rw [smul_comm]
    exact Am.zsmul_mem (by rw [natCast_zsmul]; exact hRx x hxj) _
  rw [hx12, map_add, hx2, add_zero, hx1', map_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_map_of_mem φ hR1) _

end PadicSections.G.LocalCurveModels
