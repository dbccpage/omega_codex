import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace HenselLiftingFibre

open Polynomial

variable {R : Type} [CommRing R] (I : Ideal R) (κ : ℕ) (hI : I ^ κ = ⊥)
include hI

theorem nil_of_mem {x : R} (hx : x ∈ I) : IsNilpotent x := by
  refine ⟨κ, ?_⟩
  have : x ^ κ ∈ I ^ κ := Ideal.pow_mem_pow hx κ
  rw [hI] at this
  exact (Submodule.mem_bot R).1 this

theorem adic : IsAdicComplete I R := by
  have hb : ∀ n, κ ≤ n → (I ^ n • ⊤ : Submodule R R) = ⊥ := by
    intro n hn
    rw [smul_eq_mul, Ideal.mul_top]
    exact eq_bot_mono (Ideal.pow_le_pow_right hn) hI
  have h1 : IsHausdorff I R := by
    refine ⟨fun x hx => ?_⟩
    have := hx κ
    rw [hb κ le_rfl, SModEq.zero, Submodule.mem_bot] at this
    exact this
  have h2 : IsPrecomplete I R := by
    refine ⟨fun f hf => ⟨f κ, fun n => ?_⟩⟩
    rcases le_total n κ with h | h
    · exact hf h
    · have := hf h
      rw [hb κ le_rfl] at this
      have e : f κ = f n := by
        have h3 := SModEq.sub_mem.1 this
        rw [Submodule.mem_bot, sub_eq_zero] at h3
        exact h3
      rw [e]
  exact IsAdicComplete.mk

theorem hensel_exists_isRoot_sub_mem (f : R[X]) (hf : f.Monic) (a₀ : R) (h0 : f.eval a₀ ∈ I)
    (hu : IsUnit (f.derivative.eval a₀)) : ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I := by
  have := adic I κ hI
  exact HenselianRing.is_henselian f hf a₀ h0 (hu.map _)

theorem hensel_isRoot_unique (f : R[X]) (a b : R) (ha : f.IsRoot a) (hb : f.IsRoot b) (hab : b - a ∈ I)
    (hu : IsUnit (f.derivative.eval a)) : b = a := by
  obtain ⟨c, hc⟩ := f.binomExpansion a (b - a)
  rw [add_sub_cancel, hb.eq_zero, ha.eq_zero, zero_add] at hc
  have hn : IsNilpotent (c * (b - a)) := by
    obtain ⟨n, hn⟩ := nil_of_mem I κ hI hab
    exact ⟨n, by rw [mul_pow, hn, mul_zero]⟩
  have hu2 : IsUnit (f.derivative.eval a + c * (b - a)) := by
    have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
    exact this
  have : (b - a) * (f.derivative.eval a + c * (b - a)) = 0 := by
    linear_combination -hc
  have := (hu2.mul_left_eq_zero).1 this
  exact sub_eq_zero.1 this

end HenselLiftingFibre
end G
end PadicSections
