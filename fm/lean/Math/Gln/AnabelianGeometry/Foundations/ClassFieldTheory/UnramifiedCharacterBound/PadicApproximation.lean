import Mathlib

namespace PadicSections
namespace G

theorem exists_pow_dvd_appr_sub_one_not_succ_dvd (r : ℕ) [hr : Fact r.Prime] (β : ℤ_[r]) (hβ : β ≠ 1) :
    ∃ v : ℕ, ∀ M : ℕ, v + 1 ≤ M →
      (r : ℤ) ^ v ∣ ((PadicInt.appr β M : ℕ) : ℤ) - 1 ∧
        ¬ (r : ℤ) ^ (v + 1) ∣ ((PadicInt.appr β M : ℕ) : ℤ) - 1 := by
  have hx : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
  refine ⟨(β - 1).valuation, fun M hM => ?_⟩
  set v := (β - 1).valuation
  set k : ℤ := ((PadicInt.appr β M : ℕ) : ℤ) - 1
  have hk : ((k : ℤ) : ℤ_[r]) = (β - 1) - (β - (PadicInt.appr β M : ℤ_[r])) := by
    simp only [k]; push_cast; ring
  have hA := PadicInt.appr_spec M β
  have hsub : ∀ n : ℕ, n ≤ M → β - (PadicInt.appr β M : ℤ_[r]) ∈
      (Ideal.span {(r : ℤ_[r]) ^ n} : Ideal ℤ_[r]) := by
    intro n hn
    have hle : (Ideal.span {(r : ℤ_[r]) ^ M} : Ideal ℤ_[r]) ≤ Ideal.span {(r : ℤ_[r]) ^ n} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hn)
    exact hle hA
  have h1 : β - 1 ∈ (Ideal.span {(r : ℤ_[r]) ^ v} : Ideal ℤ_[r]) :=
    (PadicInt.mem_span_pow_iff_le_valuation _ hx v).mpr le_rfl
  constructor
  · rw [← PadicInt.norm_int_le_pow_iff_dvd, PadicInt.norm_le_pow_iff_mem_span_pow, hk]
    exact Ideal.sub_mem _ h1 (hsub v (by omega))
  · intro hd
    rw [← PadicInt.norm_int_le_pow_iff_dvd, PadicInt.norm_le_pow_iff_mem_span_pow, hk] at hd
    have h3 : β - 1 ∈ (Ideal.span {(r : ℤ_[r]) ^ (v + 1)} : Ideal ℤ_[r]) := by
      have := Ideal.add_mem _ hd (hsub (v + 1) hM)
      simpa using this
    have := (PadicInt.mem_span_pow_iff_le_valuation _ hx (v + 1)).mp h3
    omega

theorem torsion_pow_mul_eq_zero_of_intCast_mul_eq_zero (r c v : ℕ) (hr : r.Prime) (t : ZMod (r ^ c)) (k : ℤ)
    (hk : (k : ZMod (r ^ c)) * t = 0) (h1 : (r : ℤ) ^ v ∣ k) (h2 : ¬ (r : ℤ) ^ (v + 1) ∣ k) :
    (r : ZMod (r ^ c)) ^ v * t = 0 := by
  obtain ⟨u, rfl⟩ := h1
  have hu : ¬ (r : ℤ) ∣ u := by
    intro hd
    apply h2
    rw [pow_succ]
    exact mul_dvd_mul_left _ hd
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have cop : IsCoprime ((r : ℤ) ^ c) u := ((hp.coprime_iff_not_dvd).mpr hu).pow_left
  obtain ⟨α, β, hab⟩ := cop
  have hcast : (α : ZMod (r ^ c)) * (r : ZMod (r ^ c)) ^ c + (β : ZMod (r ^ c)) * (u : ZMod (r ^ c)) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod (r ^ c))) hab
    push_cast at this
    exact this
  have hrc : (r : ZMod (r ^ c)) ^ c = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hu0 : (u : ZMod (r ^ c)) * ((r : ZMod (r ^ c)) ^ v * t) = 0 := by
    push_cast at hk
    rw [← hk]; ring
  calc (r : ZMod (r ^ c)) ^ v * t
      = ((α : ZMod (r ^ c)) * (r : ZMod (r ^ c)) ^ c + (β : ZMod (r ^ c)) * (u : ZMod (r ^ c))) *
          ((r : ZMod (r ^ c)) ^ v * t) := by rw [hcast, one_mul]
    _ = (α : ZMod (r ^ c)) * ((r : ZMod (r ^ c)) ^ c * ((r : ZMod (r ^ c)) ^ v * t)) +
          (β : ZMod (r ^ c)) * ((u : ZMod (r ^ c)) * ((r : ZMod (r ^ c)) ^ v * t)) := by ring
    _ = 0 := by rw [hrc, hu0]; ring

end G
end PadicSections
