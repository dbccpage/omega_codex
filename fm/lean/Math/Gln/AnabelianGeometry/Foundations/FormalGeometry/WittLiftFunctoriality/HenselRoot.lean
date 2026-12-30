import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Hensel.NilpotentIdeal

noncomputable section

namespace PadicSections
namespace G
namespace ModelInclusionRootLifting

open Polynomial

variable {B L : Type} [CommRing B] [Field L] (p n : ℕ) (hn : (p : B) ^ n = 0) (ρ : B →+* L)
  (hker : ∀ b, ρ b = 0 ↔ b ∈ Ideal.span {(p : B)})
include hn hker

theorem unit_of (x v : B) (h : ρ v * ρ x = 1) : IsUnit x := by
  have h1 : v * x - 1 ∈ Ideal.span {(p : B)} := by
    rw [← hker, map_sub, map_mul, h, map_one, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
  have hnil : IsNilpotent (c * p) := ⟨n, by rw [mul_pow, hn, mul_zero]⟩
  have hu : IsUnit (v * x) := by
    have : v * x = c * p + 1 := by rw [hc]; ring
    rw [this]; exact hnil.isUnit_add_one
  exact isUnit_of_mul_isUnit_right hu

theorem span_nil : ∃ m : ℕ, Ideal.span {(p : B)} ^ m = ⊥ :=
  ⟨n, by rw [Ideal.span_singleton_pow, hn, Ideal.span_singleton_eq_bot]⟩

theorem root_uniq (F : B[X]) (a b : B) (ha : F.eval a = 0) (hb : F.eval b = 0) (hab : ρ a = ρ b)
    (hu : IsUnit (F.derivative.eval a)) : a = b := by
  have hI := span_nil p n hn ρ hker
  obtain ⟨c, -, hc⟩ := HenselNilpotentIteration.hensn_holds B _ hI F a (by rw [ha]; exact Ideal.zero_mem _) hu
  have h1 := hc a ⟨by rw [sub_self]; exact Ideal.zero_mem _, ha⟩
  have h2 := hc b ⟨by rw [← hker, map_sub, hab, sub_self], hb⟩
  rw [h1, h2]

theorem root_ex (F : B[X]) (a0 : B) (h0 : ρ (F.eval a0) = 0) (v : B)
    (hv : ρ v * ρ (F.derivative.eval a0) = 1) :
    ∃ t, F.eval t = 0 ∧ ρ t = ρ a0 ∧ IsUnit (F.derivative.eval t) := by
  have hI := span_nil p n hn ρ hker
  have hu := unit_of p n hn ρ hker _ v hv
  obtain ⟨t, ⟨ht1, ht2⟩, -⟩ := HenselNilpotentIteration.hensn_holds B _ hI F a0 ((hker _).mp h0) hu
  have hρ : ρ t = ρ a0 := by
    have := (hker _).mpr ht1
    rw [map_sub, sub_eq_zero] at this; exact this
  refine ⟨t, ht2, hρ, unit_of p n hn ρ hker _ v ?_⟩
  have hd : ρ (F.derivative.eval t) = ρ (F.derivative.eval a0) := by
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub t a0 F.derivative
    have : ρ (t - a0) = 0 := by rw [map_sub, hρ, sub_self]
    rw [← sub_eq_zero, ← map_sub, hd, map_mul, this, zero_mul]
  rw [hd]; exact hv

end ModelInclusionRootLifting
end G
end PadicSections
