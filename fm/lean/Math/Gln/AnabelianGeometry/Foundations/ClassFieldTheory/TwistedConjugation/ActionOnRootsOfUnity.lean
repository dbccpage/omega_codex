import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TwistedConjugation.FiniteOrderEigenvector
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.PowerRelationIterates

namespace PadicSections
namespace G

theorem aut_pow_apply_eq_of_fixed {E A : Type} [Field E] [Field A] [Algebra E A] {x : GaloisClosureAutGroup E A} {u : A}
    (h : x u = u) : ∀ k : ℕ, (x ^ k) u = u
  | 0 => by simp
  | k + 1 => by rw [pow_succ', AlgEquiv.mul_apply, aut_pow_apply_eq_of_fixed h k, h]

theorem pow_apply_rootOfUnity_eq_pow_appr_key {E A : Type} [Field E] [Field A] [Algebra E A] [IsAlgClosed A] {r : ℕ}
    [Fact r.Prime] {x y : GaloisClosureAutGroup E A} {a : ℤ_[r]} (hxR : IsProPrimeElement r x) (hrel : IsConjugateAdicPower r x y a)
    (hfixU : ∀ (c : ℕ) (z : A), z ^ (r ^ c) = 1 → x z = z)
    {θ ν : A} {e j : ℕ} (hθ0 : θ ≠ 0) (hνp : IsPrimitiveRoot ν (r ^ e)) (he1 : 1 ≤ e)
    (hxθ : x θ = ν * θ) (hjf : (y ^ j) (θ ^ (r ^ e)) = θ ^ (r ^ e)) (d : ℕ) (ζ : A)
    (hζ : ζ ^ (r ^ (d + e)) = 1) : (y ^ j) ζ = ζ ^ (PadicInt.appr (a ^ j) (d + e)) := by
  have hr : r.Prime := Fact.out
  have hf0 : θ ^ (r ^ e) ≠ 0 := pow_ne_zero _ hθ0
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (θ ^ (r ^ e)) (pow_pos hr.pos (d + e))
  have hα0 : α ≠ 0 := by
    rintro rfl; rw [zero_pow (pow_ne_zero _ hr.ne_zero)] at hα; exact hf0 hα.symm
  obtain ⟨lam, hxα⟩ : ∃ lam : A, x α = lam * α :=
    ⟨x α * α⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hα0, mul_one]⟩
  have hlam : lam ^ (r ^ d) = ν := by
    obtain ⟨ξ, hαd⟩ : ∃ ξ : A, α ^ (r ^ d) = ξ * θ :=
      ⟨α ^ (r ^ d) * θ⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hθ0, mul_one]⟩
    have hξ : ξ ^ (r ^ e) = 1 := by
      have e0 : (ξ * θ) ^ (r ^ e) = θ ^ (r ^ e) := by
        rw [← hαd, ← pow_mul, ← pow_add, hα]
      rw [mul_pow] at e0
      exact mul_right_cancel₀ hf0 (e0.trans (one_mul _).symm)
    have e1 : x (α ^ (r ^ d)) = lam ^ (r ^ d) * α ^ (r ^ d) := by rw [map_pow, hxα, mul_pow]
    have e2 : x (α ^ (r ^ d)) = ν * α ^ (r ^ d) := by
      rw [hαd, map_mul, hfixU e ξ hξ, hxθ]; ring
    exact mul_right_cancel₀ (pow_ne_zero _ hα0) (e1.symm.trans e2)
  have hlp : IsPrimitiveRoot lam (r ^ (d + e)) := isPrimitiveRoot_prime_pow_add_of_pow_eq hr hνp he1 hlam
  have hxl : x lam = lam := hfixU _ lam hlp.pow_eq_one
  have hxN : ∀ k : ℕ, (x ^ k) α = lam ^ k * α := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hxl, hxα]; ring
  obtain ⟨μ, hyα⟩ : ∃ μ : A, (y ^ j) α = μ * α :=
    ⟨(y ^ j) α * α⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hα0, mul_one]⟩
  have hμ : μ ^ (r ^ (d + e)) = 1 := by
    have e0 : (μ * α) ^ (r ^ (d + e)) = θ ^ (r ^ e) := by rw [← hyα, ← map_pow, hα, hjf]
    rw [mul_pow, hα] at e0
    exact mul_right_cancel₀ hf0 (e0.trans (one_mul _).symm)
  have hμ0 : μ ≠ 0 := by
    rintro rfl; rw [zero_pow (pow_ne_zero _ hr.ne_zero)] at hμ; exact zero_ne_one hμ
  have hxμ : x μ = μ := hfixU _ μ hμ
  have hfixβ : (x ^ (r ^ (d + e))) ((y ^ j) α) = (y ^ j) α := by
    rw [hyα, map_mul, aut_pow_apply_eq_of_fixed hxμ, hxN, hlp.pow_eq_one, one_mul]
  have hS1 := actsAsPadicPower_conj_pow hxR hrel j (d + e) ((y ^ j) α) hfixβ
  have hinv : ((y ^ j)⁻¹) ((y ^ j) α) = α := (y ^ j).symm_apply_apply α
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hinv, hxα, map_mul, hyα, map_mul,
    aut_pow_apply_eq_of_fixed hxμ, hxN] at hS1
  have hyl : (y ^ j) lam = lam ^ PadicInt.appr (a ^ j) (d + e) := by
    have e3 : (y ^ j) lam * (μ * α) = lam ^ PadicInt.appr (a ^ j) (d + e) * (μ * α) := by
      rw [hS1]; ring
    exact mul_right_cancel₀ (mul_ne_zero hμ0 hα0) e3
  have : NeZero (r ^ (d + e)) := ⟨pow_ne_zero _ hr.ne_zero⟩
  obtain ⟨i, -, rfl⟩ := hlp.eq_pow_of_pow_eq_one hζ
  rw [map_pow, hyl, ← pow_mul, ← pow_mul, mul_comm]

end G
end PadicSections
