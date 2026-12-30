import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.NoncongruentCaseStatement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F

def FermatDetIsNthPower : Prop := ∀ (N n u p f : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (L : Fld) (c : Qb), Par N n u → ¬ p ∣ N → ¬ n ∣ N → 0 < f → p ^ f ≡ 1 [MOD N] → n < p →
  FiniteDimensional ℚ L → K0 N n u ≤ L → PolarisedDeformation.CM (PolarisedDeformation.kp L) L → c ∈ PolarisedDeformation.kp L → c ≠ 0 →
  (∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  ∀ g ∈ Gal L, ∃ x : kl p, x ^ (p ^ f) = x ∧ x ^ n = (red (F.R c 0) g).val.det

def SubfieldUnitIsNthPower : Prop := ∀ (n p a f : ℕ) [Fact p.Prime] (x : kl p), n.Prime → 0 < a → a ∣ f → x ≠ 0 → x ^ (p ^ a) = x →
  (n ∣ f / a ∨ ¬ n ∣ p ^ f - 1) → ∃ y : kl p, y ^ (p ^ f) = y ∧ y ^ n = x
end DworkFamily.Q
end
end
section

open Finset

noncomputable section
namespace DworkFamily.Q
namespace FiniteFieldNthRoot

theorem root_of (K : Type*) [Field K] [IsAlgClosed K] (n A m : ℕ) (hn : n.Prime) (hA : 1 ≤ A) (x : K)
    (hx : x ≠ 0) (hxA : x ^ A = x) (h : n ∣ m ∨ ¬ n ∣ A ^ m - 1) :
    ∃ y : K, y ^ (A ^ m) = y ∧ y ^ n = x := by
  obtain ⟨B, rfl⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
  have hS : (∑ i ∈ range m, (B + 1) ^ i) * B + 1 = (B + 1) ^ m := geom_sum_mul_add B m
  obtain ⟨S, hSd⟩ : ∃ S, S = ∑ i ∈ range m, (B + 1) ^ i := ⟨_, rfl⟩
  rw [← hSd] at hS
  have hq : (B + 1) ^ m - 1 = S * B := by omega
  have hxB : x ^ B = 1 := mul_right_cancel₀ hx (by rw [← pow_succ, hxA, one_mul])
  have hfix : ∀ y : K, y ^ (S * B) = 1 → y ^ ((B + 1) ^ m) = y := fun y hy => by
    rw [← hS, pow_succ, hy, one_mul]
  by_cases hd : n ∣ S
  · obtain ⟨T, hT⟩ := hd
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hn.pos
    refine ⟨y, hfix y ?_, hy⟩
    rw [hT, show n * T * B = n * B * T by ring, pow_mul, pow_mul, hy, hxB, one_pow]
  · have hnq : ¬ n ∣ S * B := by
      intro hdv
      rcases h with hm | hm
      · rcases (hn.dvd_mul).1 hdv with h1 | h1
        · exact hd h1
        · apply hd
          have hB : (B : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff B n).2 h1
          have hSm : (S : ZMod n) = (m : ZMod n) := by simp [hSd, hB]
          exact (ZMod.natCast_eq_zero_iff S n).1
            (by rw [hSm]; exact (ZMod.natCast_eq_zero_iff m n).2 hm)
      · exact hm (by rw [hq]; exact hdv)
    have hc : Nat.Coprime n (S * B) := (Nat.Prime.coprime_iff_not_dvd hn).2 hnq
    have hb := Nat.gcd_eq_gcd_ab n (S * B)
    rw [hc.gcd_eq_one] at hb
    obtain ⟨u, hu⟩ : ∃ u, u = Nat.gcdA n (S * B) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = Nat.gcdB n (S * B) := ⟨_, rfl⟩
    rw [← hu, ← hv] at hb
    have hx1 : x ^ (S * B) = 1 := by rw [mul_comm, pow_mul, hxB, one_pow]
    refine ⟨x ^ u, hfix _ ?_, ?_⟩
    · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx1, one_zpow]
    · have h1 : x ^ (((S * B : ℕ) : ℤ) * v) = 1 := by
        rw [zpow_mul, zpow_natCast, hx1, one_zpow]
      have h2 : x ^ (((1 : ℕ) : ℤ)) = x ^ ((n : ℤ) * u) * x ^ (((S * B : ℕ) : ℤ) * v) := by
        rw [← zpow_add₀ hx, hb]
      rw [h1, mul_one, Nat.cast_one, zpow_one] at h2
      rw [← zpow_natCast, ← zpow_mul, mul_comm u]
      exact h2.symm

end FiniteFieldNthRoot

theorem subfield_unit_isNthPower : SubfieldUnitIsNthPower := by
  intro n p a f _ x hn ha haf hx hxa h
  obtain ⟨m, rfl⟩ := haf
  rw [Nat.mul_div_cancel_left m ha, pow_mul] at h
  rw [pow_mul]
  have : IsAlgClosed (AutomorphyLiftingStatement.kl p) := ValuationSubring.isAlgClosed_residueField _
  exact FiniteFieldNthRoot.root_of (AutomorphyLiftingStatement.kl p) n (p ^ a) m hn (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos) x hx hxa h

end DworkFamily.Q

end
end
