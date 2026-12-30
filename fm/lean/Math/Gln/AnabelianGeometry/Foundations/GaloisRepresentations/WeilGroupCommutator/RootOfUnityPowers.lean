import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.FrobeniusStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.ResidueFieldAction
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.OnRootsOfUnity
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.CyclotomicUnion
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

section A
variable {l : ℕ} [Fact l.Prime]

theorem eq_of_pow_prime_pow_eq_of_pow_eq_one {M : ℕ} (hlM : ¬ l ∣ M) (m : ℕ) {u v : ℂ_[l]} (hu : u ^ M = 1) (hv : v ^ M = 1)
    (h : u ^ l ^ m = v ^ l ^ m) : u = v := by
  have hM0 : M ≠ 0 := by rintro rfl; exact hlM (dvd_zero l)
  have hv0 : v ≠ 0 := by rintro rfl; rw [zero_pow hM0] at hv; exact zero_ne_one hv
  have hcop : Nat.Coprime (l ^ m) M := Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hlM)
  have h1 : (u * v⁻¹) ^ M = 1 := by rw [mul_pow, inv_pow, hu, hv, inv_one, mul_one]
  have h2 : (u * v⁻¹) ^ l ^ m = 1 := by rw [mul_pow, inv_pow, h, mul_inv_cancel₀ (pow_ne_zero _ hv0)]
  have h3 := pow_gcd_eq_one.2 ⟨h2, h1⟩
  rw [hcop, pow_one] at h3
  calc u = u * v⁻¹ * v := by rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
    _ = v := by rw [h3, one_mul]

theorem pow_apply_rootOfUnity_eq_pow {Φ : Au l} {f' : ℕ} (hΦ : ∀ (ζ : ℂ_[l]) (n : ℕ), 0 < n → ¬ l ∣ n → ζ ^ n = 1 → Φ ζ = ζ ^ l ^ f')
    (i : ℕ) : ∀ (ζ : ℂ_[l]) (n : ℕ), 0 < n → ¬ l ∣ n → ζ ^ n = 1 → (Φ ^ i) ζ = ζ ^ l ^ (f' * i) := by
  induction i with
  | zero => intro ζ _ _ _ _; simp
  | succ i ih =>
    intro ζ n hn hln hζ
    rw [pow_succ]
    show (Φ ^ i) (Φ ζ) = _
    have hζ' : (ζ ^ l ^ f') ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
    rw [hΦ ζ n hn hln hζ, ih _ n hn hln hζ', ← pow_mul, ← pow_add, mul_add, mul_one, add_comm]

theorem dvd_of_pow_sub_one_dvd_pow_sub_one {a f x : ℕ} (ha : 1 < a) (hf : 0 < f) (h : ((a : ℤ) ^ f - 1) ∣ (a : ℤ) ^ x - 1) : f ∣ x := by
  have hx : x = f * (x / f) + x % f := (Nat.div_add_mod x f).symm
  have hs : x % f < f := Nat.mod_lt x hf
  have hd1 : ((a : ℤ) ^ f - 1) ∣ (a : ℤ) ^ (f * (x / f)) - 1 := by
    have := sub_dvd_pow_sub_pow ((a : ℤ) ^ f) 1 (x / f)
    rwa [one_pow, ← pow_mul] at this
  have e : (a : ℤ) ^ x - 1 = (a : ℤ) ^ (x % f) * ((a : ℤ) ^ (f * (x / f)) - 1) + ((a : ℤ) ^ (x % f) - 1) := by
    conv_lhs => rw [hx]
    rw [pow_add]; ring
  have hd2 : ((a : ℤ) ^ f - 1) ∣ (a : ℤ) ^ (x % f) - 1 := by
    have := dvd_sub h (dvd_mul_of_dvd_right hd1 ((a : ℤ) ^ (x % f)))
    rwa [e, add_sub_cancel_left] at this
  have ha' : (1 : ℤ) < a := by exact_mod_cast ha
  have hlt : (a : ℤ) ^ (x % f) - 1 < (a : ℤ) ^ f - 1 := by
    have := pow_lt_pow_right₀ ha' hs; linarith
  have hnn : 0 ≤ (a : ℤ) ^ (x % f) - 1 := by
    have := one_le_pow₀ (M₀ := ℤ) ha'.le (n := x % f); linarith
  have h0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hnn hlt hd2
  have h1 : (a : ℤ) ^ (x % f) = 1 := by linarith
  have h2 : x % f = 0 := by
    by_contra hne
    have := one_lt_pow₀ ha' hne
    linarith
  exact Nat.dvd_of_mod_eq_zero h2

theorem exists_pow_prime_pow_eq_self {M : ℕ} (hM : 0 < M) (hlM : ¬ l ∣ M) {θ : ℂ_[l]} (hθ : θ ^ M = 1) {f' b m : ℕ} (hf : 0 < f')
    (hd : f' ∣ b + m) : ∃ i, θ ^ l ^ (b + f' * i + m) = θ := by
  have hR : 0 < M.totient := Nat.totient_pos.2 hM
  have hcop : Nat.Coprime l M := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hlM
  have hmod : l ^ M.totient ≡ 1 [MOD M] := Nat.ModEq.pow_totient hcop
  have h1le : 1 ≤ l ^ M.totient := Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h1le).1 hmod.symm
  have hfix1 : θ ^ l ^ M.totient = θ := by
    have e : l ^ M.totient = M * t + 1 := by omega
    rw [e, pow_add, pow_mul, hθ, one_pow, one_mul, pow_one]
  have hfixk : ∀ c, θ ^ l ^ (M.totient * c) = θ := by
    intro c
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hfix1]
  have hdiv : f' ∣ f' * M.totient * (b + m + 1) - (b + m) :=
    Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right f' _) _) hd
  have hge : b + m ≤ f' * M.totient * (b + m + 1) := by
    have : 1 ≤ f' * M.totient := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hf.ne' hR.ne')
    nlinarith
  refine ⟨(f' * M.totient * (b + m + 1) - (b + m)) / f', ?_⟩
  have e1 : f' * ((f' * M.totient * (b + m + 1) - (b + m)) / f') = f' * M.totient * (b + m + 1) - (b + m) :=
    Nat.mul_div_cancel' hdiv
  have e2 : b + f' * ((f' * M.totient * (b + m + 1) - (b + m)) / f') + m = M.totient * (f' * (b + m + 1)) := by
    rw [e1]; have : f' * M.totient * (b + m + 1) = M.totient * (f' * (b + m + 1)) := by ring
    omega
  rw [e2]; exact hfixk _
end A

end PadicSections.G.LocalCurveModels
