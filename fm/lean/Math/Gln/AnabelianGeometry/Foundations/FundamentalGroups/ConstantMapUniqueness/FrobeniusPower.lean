import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FrobeniusPowerLevels

noncomputable section

namespace PadicSections
namespace G

open FiniteSubfieldLevels ConstantMapFrobeniusRigidity

theorem frobeniusRelatedOfPowerRelation_holds : FrobeniusRelatedOfPowerRelation := by
  intro p _ K' _ _ j1 j2 hB1 hA1 hB2 hA2 hP
  obtain ⟨m1, m2, hm1, hm2, hrel⟩ := hP
  have hp : p.Prime := Fact.out
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) _).injective p
  let A : ℕ → ℕ := fun b => (b + 1).factorial
  have hA0 : ∀ b, NeZero (A b) := fun b => ⟨(Nat.factorial_pos _).ne'⟩
  have hA1' : ∀ b, 1 ≤ A b := fun b => Nat.factorial_pos _
  have g1 : ∀ b, Good p (A b) j1 := fun b => goodOf hB1 hA1 (A b) (hA1' b)
  have g2 : ∀ b, Good p (A b) j2 := fun b => goodOf hB2 hA2 (A b) (hA1' b)
  have hex : ∀ b, ∃ n < A b, ∀ x, x ∈ lev (HE.Cl (RatFunc (ZMod p))) p (A b) →
      j1 x = j2 x ^ (p ^ n) := fun b => by
    haveI := hA0 b
    exact levFrob (A b) (g1 b) (g2 b)
  choose J hJlt hJ using hex
  have hmaps : ∀ b x, x ∈ lev (HE.Cl (RatFunc (ZMod p))) p (A b) → j2 x ∈ lev (HE.Cl K') p (A b) := by
    intro b x hx
    haveI := hA0 b
    obtain ⟨e, he⟩ := levEquiv (A b) (g2 b)
    have h := (e ⟨x, hx⟩).2
    rwa [he] at h
  have hdiv : ∀ b, (((p ^ A b - 1) / Nat.gcd 1 (p ^ A b - 1) : ℕ) : ℤ) ∣ m1 * (p : ℤ) ^ (J b) - m2 := by
    intro b
    haveI := hA0 b
    rw [Nat.gcd_one_left, Nat.div_one]
    apply lev_dvd (R := HE.Cl K') (A b)
    intro y hy hy0
    obtain ⟨x, hx, rfl⟩ := levSurj (A b) (g2 b) (mem_lev.2 hy)
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (g2 b).2.2.1
    have h := hrel x ⟨A b, hA1' b, mem_lev.1 hx⟩ hx0
    rw [hJ b x hx] at h
    rw [zpow_sub₀ hy0, div_eq_one_iff_eq (zpow_ne_zero _ hy0), ← h,
      show m1 * (p : ℤ) ^ (J b) = ((p ^ J b : ℕ) : ℤ) * m1 by push_cast; ring, zpow_mul, zpow_natCast]
  have hcompat : ∀ b, J (b + 1) % A b = J b := by
    intro b
    haveI := hA0 b
    have hdvd : A b ∣ A (b + 1) := Nat.factorial_dvd_factorial (by omega)
    have h := frob_uniq (R := HE.Cl K') (A b) (u := J (b + 1)) (v := J b) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := levSurj (A b) (g2 b) (mem_lev.2 hy)
      have hx' : x ∈ lev (HE.Cl (RatFunc (ZMod p))) p (A (b + 1)) := mem_lev.2 (by
        rw [pow_mod_lev (mem_lev.1 hx), Nat.mod_eq_zero_of_dvd hdvd, pow_zero, pow_one])
      rw [← hJ (b + 1) x hx', ← hJ b x hx])
    rwa [Nat.mod_eq_of_lt (hJlt b)] at h
  obtain ⟨i, hi, -⟩ := freeRat_holds p 1 m1 m2 A J hp one_pos hm1 hm2 (fun b => Nat.factorial_pos _)
    (fun b => Nat.factorial_dvd_factorial (by omega))
    (fun M => ⟨M, Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.self_le_factorial _)⟩) hJlt hcompat hdiv
  have hlev : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∃ n,
      x ∈ lev (HE.Cl (RatFunc (ZMod p))) p (A n) := by
    rintro x ⟨n, hn1, hxn⟩
    refine ⟨n, mem_lev.2 ?_⟩
    rw [pow_mod_lev hxn, Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by omega) (by omega)), pow_zero,
      pow_one]
  rcases le_or_gt 0 i with hi0 | hi0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    refine ⟨k, Or.inr fun x hx => ?_⟩
    obtain ⟨n, hxl⟩ := hlev x hx
    have hyl := hmaps n x hxl
    have hmod : J n % A n = k % A n := by
      have h := hi n
      unfold Int.ModEq at h
      exact_mod_cast h
    rw [hJ n x hxl, pow_mod_lev (mem_lev.1 hyl) (J n), pow_mod_lev (mem_lev.1 hyl) k, hmod]
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hi0.le
    refine ⟨k, Or.inl fun x hx => ?_⟩
    obtain ⟨n, hxl⟩ := hlev x hx
    have hyl := hmaps n x hxl
    have hmod : (J n + k) % A n = 0 := by
      have h := (hi n).add_right (k : ℤ)
      rw [hk, neg_add_cancel] at h
      unfold Int.ModEq at h
      rw [Int.zero_emod] at h
      have h2 : (((J n + k) % A n : ℕ) : ℤ) = 0 := by push_cast; exact h
      exact_mod_cast h2
    rw [hJ n x hxl, ← pow_mul, ← pow_add, pow_mod_lev (mem_lev.1 hyl), hmod, pow_zero, pow_one]

end G
end PadicSections
