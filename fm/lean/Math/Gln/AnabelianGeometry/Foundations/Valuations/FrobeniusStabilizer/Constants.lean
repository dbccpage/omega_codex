import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusStabilizer.Statement

noncomputable section

namespace PadicSections
namespace G

theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₃ {R : Type} [Monoid R] {p N : ℕ} {c : R} (h : c ^ (p ^ N) = c) (q : ℕ) :
    c ^ (p ^ (N * q)) = c := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem pow_pow_eq_pow_pow_mod₄ {R : Type} [Monoid R] {p N : ℕ} {c : R} (h : c ^ (p ^ N) = c) (n : ℕ) :
    c ^ (p ^ n) = c ^ (p ^ (n % N)) := by
  conv_lhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, pow_pow_mul_eq_self_of_pow_pow_eq_self₃ h]

theorem constants_sub_mem {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]
    {c d : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) (hd : d ∈ HE.kSet (K := K) p) :
    c - d ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha1, ha⟩ := hc
  obtain ⟨b, hb1, hb⟩ := hd
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  rw [sub_pow_char_pow, pow_pow_mul_eq_self_of_pow_pow_eq_self₃ ha b, mul_comm, pow_pow_mul_eq_self_of_pow_pow_eq_self₃ hb a]

theorem constants_map_mem {K : Type} [Field K] (p : ℕ) (g : HE.GK K) {c : HE.Cl K}
    (hc : c ∈ HE.kSet (K := K) p) : g c ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha1, ha⟩ := hc
  exact ⟨a, ha1, by rw [← map_pow, ha]⟩

theorem constants_pow_mem {K : Type} [Field K] (p : ℕ) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p)
    (n : ℕ) : c ^ (p ^ n) ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha1, ha⟩ := hc
  exact ⟨a, ha1, by rw [← pow_mul, mul_comm, pow_mul, ha]⟩

theorem constants_mem_valuationSubring₃ {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (s : ValuationSubring (HE.Cl K))
    {b : HE.Cl K} (hb : b ∈ HE.kSet (K := K) p) : b ∈ s ∧ b⁻¹ ∈ s := by
  by_cases h0 : b = 0
  · subst h0; simp
  obtain ⟨a, ha1, ha⟩ := hb
  have hp2 : 2 ≤ p ^ a :=
    le_trans (Nat.Prime.two_le Fact.out) (Nat.le_self_pow (by omega) p)
  have hone : b ^ (p ^ a - 1) = 1 := by
    have : b ^ (p ^ a - 1) * b = 1 * b := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), ha, one_mul]
    exact mul_right_cancel₀ h0 this
  have hinv : b⁻¹ = b ^ (p ^ a - 2) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ h0, ← pow_succ,
      show p ^ a - 2 + 1 = p ^ a - 1 by omega, hone]
  have hbinv : b = b⁻¹ ^ (p ^ a - 2) := by
    rw [inv_pow, ← hinv, inv_inv]
  rcases s.mem_or_inv_mem b with h | h
  · exact ⟨h, hinv ▸ s.pow_mem h _⟩
  · exact ⟨hbinv ▸ s.pow_mem h _, h⟩

theorem constantsGalois_unit {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (s : ValuationSubring (HE.Cl K))
    {b : HE.Cl K} (hb : b ∈ HE.kSet (K := K) p) (hlt : s.valuation b < 1) : b = 0 := by
  by_contra h0
  obtain ⟨h1, h2⟩ := constants_mem_valuationSubring₃ p s hb
  let u : sˣ := ⟨⟨b, h1⟩, ⟨b⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩
  have e := ValuationSubring.valuation_unit s u
  have : ((u : s) : HE.Cl K) = b := rfl
  rw [this] at e
  rw [e] at hlt
  exact lt_irrefl _ hlt

theorem inertiaFixesConstants_holds₂ : InertiaFixesConstants := by
  intro p _ K _ _ g s hg c hc
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hcs := (constants_mem_valuationSubring₃ p s hc).1
  have h := constantsGalois_unit p s (constants_sub_mem p (constants_map_mem p g hc) hc) (hg.2 c hcs)
  exact sub_eq_zero.mp h

theorem frobeniusDegreeOnConstants_holds : FrobeniusDegreeOnConstants := by
  intro p _ K _ _ g s n hF
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hmain : ∀ c ∈ HE.kSet (K := K) p, g c = c ^ (p ^ n) := by
    intro c hc
    have hcs := (constants_mem_valuationSubring₃ p s hc).1
    exact sub_eq_zero.mp (constantsGalois_unit p s (constants_sub_mem p (constants_map_mem p g hc) (constants_pow_mem p hc n))
      (hF.2.2 c hcs))
  refine ⟨hmain, ?_⟩
  intro N c hc hcN
  rw [hmain c hc, pow_pow_eq_pow_pow_mod₄ hcN n]
  congr 2
  show n % N = ((n : ZMod N)).val
  rw [ZMod.val_natCast]

theorem fixedPrimitiveRootCongruence_holds : FixedPrimitiveRootCongruence := by
  intro p _ K _ _ L z hpL hz
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (Nat.coprime_zero_right p |>.mp hpL) (Nat.Prime.one_lt Fact.out).ne'
    · exact h
  have hord : orderOf z = L := hz.eq_orderOf.symm
  have hz0 : z ≠ 0 := hz.ne_zero hL0.ne'
  have hp1 : ∀ n, 1 ≤ p ^ n := fun n => Nat.one_le_pow _ _ (Nat.Prime.pos Fact.out)
  refine ⟨⟨Nat.totient L, Nat.totient_pos.mpr hL0, ?_⟩, ?_⟩
  · have hd : L ∣ p ^ Nat.totient L - 1 :=
      (Nat.modEq_iff_dvd' (hp1 _)).mp (Nat.ModEq.pow_totient hpL).symm
    have h1 := (hz.pow_eq_one_iff_dvd _).mpr hd
    calc z ^ (p ^ Nat.totient L) = z ^ (p ^ Nat.totient L - 1) * z := by
          rw [← pow_succ, Nat.sub_add_cancel (hp1 _)]
      _ = z := by rw [h1, one_mul]
  · intro n hn
    have h1 : z ^ (p ^ n - 1) = 1 := by
      have : z ^ (p ^ n - 1) * z = 1 * z := by
        rw [← pow_succ, Nat.sub_add_cancel (hp1 _), hn, one_mul]
      exact mul_right_cancel₀ hz0 this
    exact ((Nat.modEq_iff_dvd' (hp1 _)).mpr ((hz.pow_eq_one_iff_dvd _).mp h1)).symm

end G
end PadicSections

end
