import Mathlib

namespace PadicSections.G.SemisimpleOfForm

theorem isSemisimpleRing_of_anisotropic_form {R : Type*} [Ring R] [IsArtinianRing R] (F : R → R → ℚ) (hsym : ∀ a b, F a b = F b a)
    (h0 : ∀ a, F a 0 = 0) (haniso : ∀ a, F a a = 0 → a = 0)
    (hadj : ∀ z, ∃ z', ∀ a b, F (z * a) b = F a (z' * b)) : IsSemisimpleRing R := by
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  rw [Ideal.jacobson_bot] at hm
  have key : ∀ c : R, (∀ a b, F (c * a) b = F a (c * b)) → c * c = 0 → c = 0 := by
    intro c hc hcc
    have : ∀ a, c * a = 0 := fun a => haniso _ (by rw [hc, ← mul_assoc, hcc, zero_mul, h0])
    simpa using this 1
  have hpow : ∀ c : R, (∀ a b, F (c * a) b = F a (c * b)) → ∀ j : ℕ,
      ∀ a b, F (c ^ j * a) b = F a (c ^ j * b) := by
    intro c hc j
    induction j with
    | zero => intro a b; simp
    | succ j ih =>
      intro a b
      rw [pow_succ, mul_assoc, ih, hc]
      congr 1
      rw [← mul_assoc, ← pow_succ', pow_succ]
  have nil : ∀ c : R, (∀ a b, F (c * a) b = F a (c * b)) → ∀ k : ℕ, c ^ (k + 1) = 0 → c = 0 := by
    intro c hc k
    induction k with
    | zero => intro h; simpa using h
    | succ k ih =>
      intro hk
      apply ih
      apply key _ (hpow c hc (k + 1))
      rw [← pow_add, show k + 1 + (k + 1) = (k + 1 + 1) + k by ring, pow_add, hk, zero_mul]
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨x', hx'⟩ := hadj x
  have hx'adj : ∀ a c, F (x' * a) c = F a (x * c) := by
    intro a c
    rw [hsym, ← hx', hsym]
  set b := x' * x with hb
  have hbJ : b ∈ Ring.jacobson R := Ideal.mul_mem_left _ _ hx
  have hbsa : ∀ a c, F (b * a) c = F a (b * c) := by
    intro a c
    rw [hb, mul_assoc, hx'adj, hx', mul_assoc]
  have hbm : b ^ (m + 1) = 0 := by
    have : b ^ m ∈ Ring.jacobson R ^ m := Submodule.pow_mem_pow _ hbJ m
    rw [hm] at this
    rw [pow_succ, (Submodule.mem_bot R).1 this, zero_mul]
  have hb0 := nil b hbsa m hbm
  have : ∀ a, x * a = 0 := by
    intro a
    apply haniso
    rw [hx', ← mul_assoc, ← hb, hb0, zero_mul, h0]
  exact (Submodule.mem_bot R).2 (by simpa using this 1)

end PadicSections.G.SemisimpleOfForm
