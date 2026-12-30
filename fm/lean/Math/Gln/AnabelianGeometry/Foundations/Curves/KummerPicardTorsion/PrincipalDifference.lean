import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerData

namespace PadicSections
namespace G

open PadicSections.B HE

variable {K : Type} [Field K] {L : Subfield (Cl K)} {k : Type} [Field k] [Algebra k L]

theorem frobenius_exists_pow_prime_pow_eq_self_of_pow_eq_one {R : Type} [Field R] {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hcop : Nat.Coprime p m) (z : R) (hz : z ^ m = 1) : ∃ t : ℕ, 1 ≤ t ∧ z ^ (p ^ t) = z := by
  refine ⟨Nat.totient m, Nat.totient_pos.mpr hm, ?_⟩
  have hmod : p ^ Nat.totient m % m = 1 % m := Nat.ModEq.pow_totient hcop
  have key : ∀ a : ℕ, z ^ a = z ^ (a % m) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, hz, one_pow, one_mul]
  rw [key, hmod, ← key, pow_one]

theorem isCharKummerDatum_agree {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hpn : ¬ p ∣ n)
    (S : Subfield (Cl K)) (hSL : S ≤ L)
    (hS : ∀ c : Cl K, (∃ t : ℕ, 1 ≤ t ∧ c ^ (p ^ t) = c) → c ∈ S)
    (hSf : ∀ c ∈ S, ∃ t : ℕ, 1 ≤ t ∧ c ^ (p ^ t) = c)
    (hconst : ∀ q : L, q ≠ 0 → IsDivOf k L q 0 → (q : Cl K) ∈ S)
    {χ χ' : GK K → Cl K} {f f' : L} {α α' : Cl K} {D D' : HDiv k L}
    (h : IsCharKummerDatum k n χ f α D) (h' : IsCharKummerDatum k n χ' f' α' D')
    (hP : D' - D ∈ Prin k L) : ∀ g ∈ GeometricGroupOfSubfield L, χ g = χ' g := by
  obtain ⟨u, hu0, hdu⟩ := hP
  have ha := isCharKummerDatum_ne hn h
  have ha' := isCharKummerDatum_ne hn h'
  have hf0 : (f : Cl K) ≠ 0 := fun h0 => h.1 (Subtype.ext (by simpa using h0))
  have hu0' : (u : Cl K) ≠ 0 := fun h0 => hu0 (Subtype.ext (by simpa using h0))
  set q : L := f' * (f * u ^ n)⁻¹ with hq
  have hq0 : q ≠ 0 := mul_ne_zero h'.1 (inv_ne_zero (mul_ne_zero h.1 (pow_ne_zero _ hu0)))
  have hdq : IsDivOf k L q 0 := by
    have e := isDivOf_mul_add₆ h'.2.2.2
      (isDivOf_inv_neg₃ (isDivOf_mul_add₆ h.2.2.2 (isDivOf_pow_nsmul₄ hdu n)))
    have e0 : n • D' + -(n • D + n • (D' - D)) = 0 := by
      rw [smul_sub]; abel
    rw [e0] at e
    exact e
  have hqS := hconst q hq0 hdq
  set γ : Cl K := α' * (α * u)⁻¹ with hγ
  have hγn : γ ^ n = (q : Cl K) := by
    rw [hγ, hq, mul_pow, inv_pow, mul_pow, h.2.1, h'.2.1]
    simp
  obtain ⟨t, ht, hct⟩ := hSf _ hqS
  have hq0' : (q : Cl K) ≠ 0 := fun h0 => hq0 (Subtype.ext (by simpa using h0))
  have hpt : 1 < p ^ t := Nat.one_lt_pow (by omega) hp.one_lt
  have hc1 : (q : Cl K) ^ (p ^ t - 1) = 1 := by
    have e : (q : Cl K) ^ (p ^ t - 1) * (q : Cl K) = 1 * (q : Cl K) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hct, one_mul]
    exact mul_right_cancel₀ hq0' e
  have hγm : γ ^ (n * (p ^ t - 1)) = 1 := by rw [pow_mul, hγn, hc1]
  have hcop1 : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
  have hcop2 : Nat.Coprime p (p ^ t - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have h2 : p ∣ p ^ t := dvd_pow_self p (by omega)
    have h3 := Nat.dvd_sub h2 hd
    rw [Nat.sub_sub_self (by omega)] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  obtain ⟨s, hs, hγs⟩ := frobenius_exists_pow_prime_pow_eq_self_of_pow_eq_one hp (Nat.mul_pos (by omega) (by omega))
    (Nat.Coprime.mul_right hcop1 hcop2) γ hγm
  have hγS := hS γ ⟨s, hs, hγs⟩
  have hγL := hSL hγS
  have hαu : α' = γ * (α * u) := by
    rw [hγ, mul_assoc, inv_mul_cancel₀ (mul_ne_zero ha hu0'), mul_one]
  clear_value γ
  intro g hg
  have e1 := h'.2.2.1 g hg
  have e2 : g α' = χ g * α' := by
    rw [hαu, map_mul, map_mul, hg γ hγL, hg u u.2, h.2.2.1 g hg]
    ring
  rw [e1] at e2
  exact (mul_right_cancel₀ ha' e2).symm

end G
end PadicSections
