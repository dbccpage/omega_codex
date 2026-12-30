import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InertiaSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
theorem eq_or_eq_conj_of_norm_eq (b b' : ℂ) (h : ‖b‖ = ‖b'‖) (h' : ‖1 - b‖ = ‖1 - b'‖) : b' = b ∨ b' = starRingEnd ℂ b := by
  have a := congrArg (· ^ 2) h
  have a' := congrArg (· ^ 2) h'
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at a a'
  have r : b'.re = b.re := by linarith
  have i : b'.im = b.im ∨ b'.im = -b.im := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [r] at a; nlinarith)
  exact i.imp (Complex.ext r) fun i => Complex.ext (by simpa using r) (by simpa using i)
theorem cx_holds₂ : CrossRatiosDetermineFourthPoint := by
  intro K _ _ _ p ζ ξ o β pp p2 hζ hx o0 hβ ne h1 h2
  obtain ⟨n, n1, hξ⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  let φ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  have p3 : 2 < p := pp.two_le.lt_of_ne p2.symm
  have z1 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one pp.one_lt)
  have z0 : ζ ≠ 0 := hζ.ne_zero pp.ne_zero
  have z2 : ζ ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt two_ne_zero p3)
  have b : ∀ x, x ≠ ζ ^ 2 → β x * (x - ζ ^ 2) = -ζ * (x - 1) := fun x h => by
    have := sub_ne_zero.2 h
    rw [hβ]; field_simp; ring
  have nm : ∀ x y : K, IsOfFinOrder (x / y) → ‖φ y‖ = ‖φ x‖ := fun x y h => by
    have := (φ.toMonoidHom.isOfFinOrder h).norm_eq_one
    rw [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_div₀, norm_div] at this
    exact (eq_of_div_eq_one this).symm
  have u : ∀ x : K, ∀ m ≠ 0, x ^ m = 1 → starRingEnd ℂ (φ x) * φ x = 1 := fun x m m0 h => by
    rw [Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) m0]; simp
  have b1 := congrArg φ (b o (ne o (.inl rfl)))
  have b2 := congrArg φ (b _ (ne _ (.inr rfl)))
  have n2 := φ.injective.ne z2
  have n0 := φ.injective.ne z0
  have no := φ.injective.ne o0
  have uz := u ζ p pp.ne_zero hζ.pow_eq_one
  have ux := u ξ _ n1.ne' hξ
  simp only [map_mul, map_sub, map_neg, map_pow, map_one, map_zero] at b1 b2 n2 n0 no
  refine φ.injective (Eq.trans ?_ (map_one φ).symm)
  obtain e | e := eq_or_eq_conj_of_norm_eq _ _ (nm _ _ h1) (by simpa using nm _ _ h2)
  · rw [e] at b2
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero no n0) n2) ?_
    linear_combination (φ ξ * φ o - φ ζ ^ 2) * b1 - (φ o - φ ζ ^ 2) * b2
  · have b3 := congrArg (starRingEnd ℂ) b1
    simp only [map_mul, map_sub, map_neg, map_pow, map_one, ← e] at b3
    have b4 : φ (β (ξ * o)) * (φ ζ ^ 2 * starRingEnd ℂ (φ o) - 1) = -φ ζ * (starRingEnd ℂ (φ o) - 1) := by
      linear_combination φ ζ ^ 2 * b3 + (φ (β (ξ * o)) * (starRingEnd ℂ (φ ζ) * φ ζ + 1) - φ ζ * (starRingEnd ℂ (φ o) - 1)) * uz
    have k : φ ξ * (starRingEnd ℂ (φ o) * φ o) = 1 := mul_right_cancel₀ (mul_ne_zero n0 n2) (by
      linear_combination (φ ζ ^ 2 * starRingEnd ℂ (φ o) - 1) * b2 - (φ ξ * φ o - φ ζ ^ 2) * b4)
    have k2 := congrArg norm k
    rw [Complex.conj_mul'] at k k2
    rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hξ, map_one]) n1.ne', one_mul, norm_one, norm_pow, Complex.norm_real, norm_norm] at k2
    rwa [← Complex.ofReal_pow, k2, Complex.ofReal_one, mul_one] at k
end ProPGrothendieck.AbsoluteGenusZero
