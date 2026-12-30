import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.MaximalIdeal

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime]

theorem one_le_norm_of_isUnit_subring (W0 : Subring (PadicAlgCl p)) (hn : ∀ x ∈ W0, ‖x‖ ≤ 1)
    (d : W0) (hd : IsUnit d) : 1 ≤ ‖(d : PadicAlgCl p)‖ := by
  obtain ⟨u, rfl⟩ := hd
  have h1 : (u : W0) * ((u⁻¹ : W0ˣ) : W0) = 1 := u.mul_inv
  have h2 := congrArg (fun y : W0 => ‖(y : PadicAlgCl p)‖) h1
  simp only [Subring.coe_mul, Subring.coe_one, norm_mul, norm_one] at h2
  have h3 := hn _ ((u⁻¹ : W0ˣ) : W0).2
  have h4 := hn _ (u : W0).2
  nlinarith [norm_nonneg ((u : W0) : PadicAlgCl p), norm_nonneg ((((u⁻¹ : W0ˣ) : W0)) : PadicAlgCl p)]

theorem norm_le_norm_prime_pow_iff_dvd (W0 : Subring (PadicAlgCl p)) (hn : ∀ x ∈ W0, ‖x‖ ≤ 1)
    (hloc : ∀ x : W0, IsUnit x ∨ (p : W0) ∣ x) (κ : ℕ) (x : W0) :
    ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : W0) ^ κ ∣ x := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpl := norm_prime_padicAlgCl_lt_one₃ (p := p)
  have hpn : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  constructor
  · intro h
    induction κ generalizing x with
    | zero => exact one_dvd _
    | succ κ ih =>
      rcases hloc x with hu | ⟨y, rfl⟩
      · exfalso
        have h1 := one_le_norm_of_isUnit_subring W0 hn x hu
        rw [norm_pow] at h
        have : ‖(p : PadicAlgCl p)‖ ^ (κ + 1) < 1 := pow_lt_one₀ hpn.le hpl (by omega)
        linarith
      · have hy : ‖(y : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ := by
          simp only [Subring.coe_mul, Subring.coe_natCast, norm_mul, norm_pow, pow_succ] at h ⊢
          nlinarith [norm_nonneg (y : PadicAlgCl p), pow_nonneg hpn.le κ]
        obtain ⟨c, hc⟩ := ih y hy
        exact ⟨c, by rw [hc, pow_succ]; ring⟩
  · rintro ⟨c, rfl⟩
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, norm_mul]
    have := hn _ c.2
    calc ‖(p : PadicAlgCl p) ^ κ‖ * ‖(c : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ * 1 :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := mul_one _

theorem isLocalRing_of_isUnit_or_prime_dvd (W0 : Subring (PadicAlgCl p)) (hnp : ¬ IsUnit (p : W0))
    (hloc : ∀ x : W0, IsUnit x ∨ (p : W0) ∣ x) : IsLocalRing W0 := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have hnu : ∀ x : W0, x ∈ nonunits W0 → (p : W0) ∣ x := fun x hx =>
    (hloc x).resolve_left hx
  obtain ⟨c, hc⟩ := hnu a ha
  obtain ⟨d, hd⟩ := hnu b hb
  intro hu
  apply hnp
  rw [hc, hd, ← mul_add] at hu
  exact isUnit_of_mul_isUnit_left hu

end Hzk
end G
end PadicSections
