import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.PicardFiniteness
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.CountingMap

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {M : Finset (B.HPlace ka K)} {n : ℕ}

theorem nat_eq_of_lt_of_intCast_dvd_sub {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n) (h : (n : ℤ) ∣ (b : ℤ) - a) :
    a = b :=
  Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_iff_dvd).2 h) ha hb

theorem selmerCountMap_injective [Finite ka] (hK : B.IsFunField ka K)
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hex : ∀ f : K, f ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K f D)
    (hn0 : 0 < n) (hnq : n ∣ Nat.card ka - 1) (d : SelmerCountData ka K M n)
    (hgen : ∀ x : kaˣ, x ∈ Subgroup.zpowers d.g) :
    Function.Injective (SelmerCountMap d) := by
  rintro ⟨x, i, e⟩ ⟨y, j, f⟩ hts
  simp only [SelmerCountMap] at hts
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hts
  obtain ⟨k, hk⟩ := hts
  change k ^ n = (SelmerCountElement d (x, i, e))⁻¹ * SelmerCountElement d (y, j, f) at hk
  have hw : SelmerCountElement d (y, j, f) = SelmerCountElement d (x, i, e) * k ^ n := by
    rw [hk, mul_inv_cancel_left]
  obtain ⟨Dk, hDk⟩ := hex (k : K) k.ne_zero
  have hdiv : SelmerCountElementDivisor d (y, j, f) = SelmerCountElementDivisor d (x, i, e) + n • Dk := by
    refine isDivOf_unique₇ hu (isDivOf_selmerCountElement d (y, j, f)) ?_
    rw [hw, Units.val_mul, Units.val_pow_eq_pow_val]
    exact isDivOf_mul₉ (isDivOf_selmerCountElement d (x, i, e)) (isDivOf_pow₈ hDk n)
  have hef : e = f := by
    funext P
    apply Fin.ext
    have h1 := dvd_selmerCountElementDivisor_sub d (x, i, e) P
    have h2 := dvd_selmerCountElementDivisor_sub d (y, j, f) P
    have h3 : SelmerCountElementDivisor d (y, j, f) P = SelmerCountElementDivisor d (x, i, e) P + n * Dk P := by
      rw [hdiv]; simp
    refine nat_eq_of_lt_of_intCast_dvd_sub (e P).isLt (f P).isLt ?_
    have e4 : ((f P : ℕ) : ℤ) - ((e P : ℕ) : ℤ) =
        (SelmerCountElementDivisor d (x, i, e) P - ((e P : ℕ) : ℤ)) -
          (SelmerCountElementDivisor d (y, j, f) P - ((f P : ℕ) : ℤ)) + n * Dk P := by
      rw [h3]; ring
    rw [e4]
    exact dvd_add (dvd_sub h1 h2) (dvd_mul_right _ _)
  subst hef
  have hxy : x = y := by
    have h5 : ((d.Dx y : B.HDiv ka K) - d.Dx x) = Dk := by
      ext v
      have := congrArg (fun D : B.HDiv ka K => D v) hdiv
      simp only [SelmerCountElementDivisor, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        nsmul_eq_mul] at this
      have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
      apply mul_left_cancel₀ hn'
      rw [Finsupp.sub_apply, mul_sub]
      linarith
    apply Subtype.ext
    rw [← d.hDx x, ← d.hDx y]
    refine QuotientAddGroup.eq.2 ?_
    rw [AddSubgroup.mem_addSubgroupOf]
    have e6 : ((-d.Dx x + d.Dx y : B.DegreeZeroDivisors ka K) : B.HDiv ka K) = Dk := by
      rw [← h5]; push_cast; abel
    rw [e6]
    exact ⟨k, k.ne_zero, hDk⟩
  subst hxy
  have hK1 : ((d.g : ka) : ka) ≠ 0 := d.g.ne_zero
  have hc : (k : K) ^ n = algebraMap ka K ((d.g : ka) ^ (j : ℕ) / (d.g : ka) ^ (i : ℕ)) := by
    have := congrArg (fun u : Kˣ => (u : K)) hw
    simp only [SelmerCountElement, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
      MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe] at this
    have hx0 : (x.1 : B.PicardZero ka K) = x.1 := rfl
    have hA : ((∏ P, d.a P ^ (e P : ℕ) : Kˣ) : K) ≠ 0 := Units.ne_zero _
    have hH : ((d.hx x : Kˣ) : K) ≠ 0 := Units.ne_zero _
    have hG : (algebraMap ka K (d.g : ka)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap ka K).injective]; exact hK1
    rw [map_div₀, map_pow, map_pow, eq_div_iff (pow_ne_zero _ hG)]
    apply mul_left_cancel₀ (mul_ne_zero hH hA)
    linear_combination -this
  obtain ⟨c, hcK⟩ := exists_algebraMap_eq_of_pow_eq_algebraMap hK hn0 hc
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hcK; exact k.ne_zero hcK.symm
  have hka : (d.g : ka) ^ (j : ℕ) = (d.g : ka) ^ (i : ℕ) * c ^ n := by
    have h7 : algebraMap ka K (c ^ n) = algebraMap ka K ((d.g : ka) ^ (j : ℕ) / (d.g : ka) ^ (i : ℕ)) := by
      rw [map_pow, hcK, hc]
    have h8 := (algebraMap ka K).injective h7
    rw [h8]; field_simp
  have hpow : d.g ^ ((j : ℕ) - (i : ℕ) : ℤ) = (Units.mk0 c hc0) ^ n := by
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0,
      zpow_sub₀ hK1, zpow_natCast, zpow_natCast, hka]
    field_simp
  have hdv := dvd_of_generator_zpow_eq_pow hgen hnq hpow
  have hij : (i : ℕ) = j := nat_eq_of_lt_of_intCast_dvd_sub i.isLt j.isLt hdv
  rw [Fin.ext hij]

end G
end PadicSections
