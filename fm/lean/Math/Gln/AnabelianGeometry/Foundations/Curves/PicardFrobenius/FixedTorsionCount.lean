import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.TorsionPeriodic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem frobeniusPowerPicardFixedCount_holds : FrobeniusPowerPicardFixedCount := by
  intro p k F _ _ _ hp hch hkc hF hfinT q s hq hs ho r hr hrp τ b hb hrel
  have hrP := hr.out
  have := hch
  obtain ⟨d, hd1, hqd⟩ := hq
  have hrk : ((r : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro h
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hrP).1 h).symm
  obtain ⟨M0, hM0, hM0x⟩ := exists_iterate_eq_self_on_pic0_torsion (PicardZero.push B.placeDegreeAutInvariant_holds.{0} s)
    (pic0_push_injective _ s) r (hfinT r hrP.one_le hrk)
  have hr2 := hrP.two_le
  have hM1 : 1 ≤ M0 * (r - 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hM1x : ∀ x : PicardZero k F, r • x = 0 →
      (⇑(PicardZero.push B.placeDegreeAutInvariant_holds.{0} s))^[M0 * (r - 1)] x = x := fun x hx =>
    (show Function.IsPeriodicPt (⇑(PicardZero.push B.placeDegreeAutInvariant_holds.{0} s)) M0 x from
      hM0x x hx).mul_const (r - 1)
  have hqr : (r : ℤ) ∣ (q : ℤ) ^ (M0 * (r - 1)) - 1 := by
    have hq0 : ((q : ℕ) : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      rw [hqd] at h
      exact hrp ((Nat.prime_dvd_prime_iff_eq hrP hp).1 (hrP.dvd_of_dvd_pow h))
    have h1 := ZMod.pow_card_sub_one_eq_one hq0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).1
    push_cast
    rw [pow_mul', h1, one_pow, sub_self]
  have hbM : b ^ (M0 * (r - 1)) ≠ 1 := hb _ hM1
  have hN : 1 ≤ M0 * (r - 1) * r ^ (b ^ (M0 * (r - 1)) - 1).valuation :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have hS0 := (picZero_frobenius_eigenvector_bound k F hkc hF B.placeDegreeAutInvariant_holds.{0}
    (q ^ (M0 * (r - 1) * r ^ (b ^ (M0 * (r - 1)) - 1).valuation))
    (ConstantPreservingAutPowers.pow s (M0 * (r - 1) * r ^ (b ^ (M0 * (r - 1)) - 1).valuation))
    ⟨d * (M0 * (r - 1) * r ^ (b ^ (M0 * (r - 1)) - 1).valuation),
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
      by rw [ringChar.eq k p, hqd, ← pow_mul]⟩
    (constantPreservingAut_pow_apply_algebraMap s q hs _) (pow_orb s ho _)).1
  have hS0f := hS0.to_subtype
  refine ⟨Nat.card {y : PicardZero k F | PicardZero.push B.placeDegreeAutInvariant_holds.{0}
    (ConstantPreservingAutPowers.pow s (M0 * (r - 1) * r ^ (b ^ (M0 * (r - 1)) - 1).valuation)) y = y}, fun c => ?_⟩
  obtain ⟨n, hτ, hbn⟩ := hrel c
  refine Nat.card_le_card_of_injective (fun D => ⟨D.1, ?_⟩)
    (fun x y h => Subtype.ext (by have := Subtype.ext_iff.1 h; exact this))
  obtain ⟨D, hD1, hD2⟩ := D
  show PicardZero.push _ _ D = D
  rw [pic0_push_pow_eq_iterate]
  show Function.IsPeriodicPt _ _ D
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    rw [pow_zero, one_smul] at hD1
    subst hD1
    exact iterate_map_zero _ _
  · have h1 : Function.IsPeriodicPt (⇑(PicardZero.push B.placeDegreeAutInvariant_holds.{0} s)) n D := by
      show _ = D
      rw [← pic0_push_pow_eq_iterate, ← hτ D hD1, hD2]
    have h2 : Function.IsPeriodicPt (⇑(PicardZero.push B.placeDegreeAutInvariant_holds.{0} s))
        (M0 * (r - 1) * r ^ (c - 1)) D :=
      iterate_eq_self_on_pow_torsion _ _ r hM1x (c - 1) D (by rw [Nat.sub_add_cancel hc]; exact hD1)
    have hdv : Nat.gcd n (M0 * (r - 1) * r ^ (c - 1)) ∣
        M0 * (r - 1) * r ^ (b ^ (M0 * (r - 1)) - 1).valuation :=
      ((Nat.dvd_gcd (Dvd.dvd.mul_left (Nat.gcd_dvd_left n _) (M0 * (r - 1)))
        (Nat.gcd_dvd_right n _)).trans (by rw [Nat.gcd_mul_left])).trans
        (mul_dvd_mul_left _ (gcd_prime_pow_dvd_pow_valuation_pow_sub_one r b _ hbM q hqr c n hc hbn))
    exact (h1.gcd h2).trans_dvd hdv

end G
end PadicSections

end
