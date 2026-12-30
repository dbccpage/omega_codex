import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.WittDivisibility.FunctionalLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.PadicFunctionalLift

theorem dvd_of_forall_functional {p : ℕ} [hp : Fact p.Prime] {κ : Type} [Field κ] [CharP κ p]
    [PerfectRing κ p] {k : ℕ} (w : WittVector p κ)
    (h : ∀ ℓ : WittVector p κ →+ ℤ_[p], (p : ℤ_[p]) ^ k ∣ ℓ w) :
    (p : WittVector p κ) ^ k ∣ w := by
  classical
  by_contra hw
  have hw0 : w ≠ 0 := fun h0 => hw (h0 ▸ dvd_zero _)
  obtain ⟨m, u, hu, rfl⟩ := WittVector.exists_eq_pow_p_mul w hw0
  have hmk : m < k := by
    by_contra H
    push_neg at H
    exact hw (Dvd.dvd.mul_right (pow_dvd_pow _ H) _)
  have hpW : (p : WittVector p κ) ≠ 0 := by
    intro h0
    have h1 := WittVector.coeff_p_pow p κ 1
    rw [pow_one, h0, WittVector.zero_coeff] at h1
    exact zero_ne_one h1
  have htf : ∀ x : WittVector p κ, p • x = 0 → x = 0 := by
    intro x hx
    rw [nsmul_eq_mul] at hx
    exact (mul_eq_zero.1 hx).resolve_left hpW
  letI : Algebra (ZMod p) κ := ZMod.algebra κ p
  obtain ⟨μ, hμ⟩ : ∃ μ : Module.Dual (ZMod p) κ, μ (u.coeff 0) ≠ 0 := by
    by_contra H
    push_neg at H
    exact hu ((Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 H)
  let c0 : WittVector p κ →+ κ := AddMonoidHom.mk' (fun x => x.coeff 0) WittVector.add_coeff_zero
  obtain ⟨ℓ, hℓ⟩ := lift htf (μ.toAddMonoidHom.comp c0)
  have h1 := h ℓ
  have hmul : ℓ ((p : WittVector p κ) ^ m * u) = (p : ℤ_[p]) ^ m * ℓ u := by
    have e : (p : WittVector p κ) ^ m * u = (p ^ m : ℕ) • u := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [e, map_nsmul, nsmul_eq_mul]
    push_cast
    ring
  rw [hmul] at h1
  have hnd : ¬ (p : ℤ_[p]) ∣ ℓ u := by
    intro hd
    have h2 : PadicInt.toZMod (ℓ u) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
      exact hd
    rw [hℓ] at h2
    exact hμ h2
  obtain ⟨c, hc⟩ := h1
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e2 : (p : ℤ_[p]) ^ m * ℓ u = (p : ℤ_[p]) ^ m * ((p : ℤ_[p]) ^ (k - m) * c) := by
    rw [hc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmk.le]
  have e3 := mul_left_cancel₀ (pow_ne_zero m hp0) e2
  apply hnd
  rw [e3]
  exact Dvd.dvd.mul_right (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hmk)) _

end ArtinAllFieldsProofs.PadicFunctionalLift
