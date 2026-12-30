import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.Main

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.RootsOfUnitySystem
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.Un
noncomputable section
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]

theorem inertiaElement_mul {O : ValuationSubring Ω} {a b : Ω ≃ₐ[RatFunc K] Ω} (ha : Ine K O a) (hb : Ine K O b) :
    Ine K O (a * b) :=
  ⟨fun z hz => by rw [AlgEquiv.mul_apply, hb.1 z hz, ha.1 z hz], fun z => (hb.2 z).trans (ha.2 _)⟩

theorem inertiaElement_pow {O : ValuationSubring Ω} {a : Ω ≃ₐ[RatFunc K] Ω} (ha : Ine K O a) (n : ℕ) : Ine K O (a ^ n) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  | succ n ih => rw [pow_succ]; exact inertiaElement_mul ih ha

theorem pow_apply_eq_pow_mul_of_eigenvector₂ {a : Ω ≃ₐ[RatFunc K] Ω} {c s : Ω} (hc : a c = c) (h : a s = c * s) (n : ℕ) :
    (a ^ n) s = c ^ n * s := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc, h]; ring

theorem apply_eq_mul_of_pow_eq_pow {M : ℕ+} {a : Ω ≃ₐ[RatFunc K] Ω} (ha : ∀ z : Ω, IsAlgebraic K z → a z = z) {c s s' : Ω}
    (hs : s ≠ 0) (h : a s = c * s) (h' : s' ^ (M : ℕ) = s ^ (M : ℕ)) : a s' = c * s' := by
  have h1 : IsAlgebraic K (s' / s) := IsAlgebraic.of_pow M.pos (by
    rw [div_pow, h', div_self (pow_ne_zero _ hs)]; exact isAlgebraic_one)
  have h2 : s' = s' / s * s := (div_mul_cancel₀ s' hs).symm
  rw [h2, map_mul, ha _ h1, h]; ring

variable [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem inertiaAtInfinity_apply_root_X_inv {O : ValuationSubring Ω} (hO : AtI K O) {M : ℕ+} {ζ : Ω} (hζ : IsPrimitiveRoot ζ (M : ℕ))
    {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : Ine K O γ) {c r ξ : Ω} (hc : IsAlgebraic K c)
    (hr : r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - c) (h : ξ * γ r = r) (s : Ω)
    (hs : s ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹) : γ s = ξ * s := by
  have hX0 : algebraMap (RatFunc K) Ω RatFunc.X ≠ 0 := by
    have := X_sub_algebraic_ne_zero (K := K) (Ω := Ω) (c := 0) isAlgebraic_zero
    rwa [sub_zero] at this
  have hs0 : s ≠ 0 := fun e => inv_ne_zero hX0 (by rw [← hs, e, zero_pow M.ne_zero])
  have hz : IsAlgebraic K ζ := IsAlgebraic.of_pow M.pos (by rw [hζ.pow_eq_one]; exact isAlgebraic_one)
  have hz0 : ζ ≠ 0 := hζ.ne_zero M.ne_zero
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := γ s * s⁻¹) (by
    rw [mul_pow, ← map_pow, hs, map_inv₀, AlgEquiv.commutes, inv_pow, hs, mul_inv_cancel₀ (inv_ne_zero hX0)])
  have h1 : γ s = ζ ^ i * s := by rw [hi, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  obtain ⟨ν, hν, hνs⟩ := genI_holds K Ω O M ζ hO hζ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (M : ℕ) = n + 1 := ⟨M - 1, by have := M.pos; omega⟩
  have h2 : ζ ^ (n * i) * ζ ^ i = 1 := by rw [← pow_add, ← add_one_mul, ← hn, pow_mul, hζ.pow_eq_one, one_pow]
  have h3 := root_X_sub_eq_inv_mul_at_infinity hO hζ (inertiaElement_mul hγ (inertiaElement_pow hν (n * i + 1))) (fun s' hs' => by
    rw [AlgEquiv.mul_apply, pow_apply_eq_pow_mul_of_eigenvector₂ (hν.1 ζ hz) (hνs s' hs'), map_mul, map_pow, hγ.1 ζ hz,
      apply_eq_mul_of_pow_eq_pow hγ.1 hs0 h1 (hs'.trans hs.symm)]
    linear_combination ζ * s' * h2) hc hr
  rw [AlgEquiv.mul_apply, pow_apply_eq_pow_mul_of_eigenvector₂ (hν.1 _ hz.inv) (root_X_sub_eq_inv_mul_at_infinity hO hζ hν hνs hc hr), map_mul, map_pow,
    hγ.1 _ hz.inv] at h3
  have h4 : ζ⁻¹ ^ (n * i) = ζ ^ i := by rw [inv_pow]; exact inv_eq_of_mul_eq_one_right h2
  rw [pow_succ, h4] at h3
  have h5 : ζ ^ i * γ r = r := mul_left_cancel₀ (inv_ne_zero hz0) (by linear_combination h3)
  have h6 : γ r ≠ 0 := (map_ne_zero γ).2 (root_X_sub_algebraic_ne_zero hc hr)
  rw [h1, mul_right_cancel₀ h6 (h5.trans h.symm)]

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.RootsOfUnitySystem
