import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Tilt.GaloisAction

namespace AbsoluteGrothendieck.SenDataFromTilt.T1

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Ideal Filter Topology Polynomial

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

theorem padicComplex_exists_isPrimitiveRoot_prime : ∃ μ : ℂ_[p], IsPrimitiveRoot μ p := by
  have : NeZero (p : ℂ_[p]) := ⟨norm_pos_iff.mp (padicComplex_norm_prime_pos p)⟩
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (cyclotomic p ℂ_[p]) (by
    rw [degree_cyclotomic, Nat.totient_prime hp.out]
    have := hp.out.two_le
    exact_mod_cast (by omega : p - 1 ≠ 0))
  exact ⟨μ, (isRoot_cyclotomic_iff).mp hμ⟩

def primitivePthRoot : ℂ_[p] := Classical.choose (padicComplex_exists_isPrimitiveRoot_prime p)

theorem primitivePthRoot_prim : IsPrimitiveRoot (primitivePthRoot p) p := Classical.choose_spec (padicComplex_exists_isPrimitiveRoot_prime p)

def pPowerRootSystem : ℕ → ℂ_[p] := Classical.choose (padicComplex_exists_compatible_roots p (primitivePthRoot p))

theorem pPowerRootSystem_zero : pPowerRootSystem p 0 = primitivePthRoot p :=
  (Classical.choose_spec (padicComplex_exists_compatible_roots p (primitivePthRoot p))).1

theorem pPowerRootSystem_succ_pow (n : ℕ) : pPowerRootSystem p (n + 1) ^ p = pPowerRootSystem p n :=
  (Classical.choose_spec (padicComplex_exists_compatible_roots p (primitivePthRoot p))).2 n

def compatibleRootOfUnity : ℕ → ℂ_[p]
  | 0 => 1
  | n + 1 => pPowerRootSystem p n

theorem compatibleRootOfUnity_succ (n : ℕ) : compatibleRootOfUnity p (n + 1) ^ p = compatibleRootOfUnity p n := by
  cases n with
  | zero =>
    show pPowerRootSystem p 0 ^ p = 1
    rw [pPowerRootSystem_zero]; exact (primitivePthRoot_prim p).pow_eq_one
  | succ n => exact pPowerRootSystem_succ_pow p n

theorem compatibleRootOfUnity_one : compatibleRootOfUnity p 1 = primitivePthRoot p := pPowerRootSystem_zero p

theorem compatibleRootOfUnity_pow (n : ℕ) : compatibleRootOfUnity p n ^ p ^ n = 1 :=
  pow_prime_pow_eq_of_compatible_roots (compatibleRootOfUnity_succ p) n

theorem compatibleRootOfUnity_norm (n : ℕ) : ‖compatibleRootOfUnity p n‖ = 1 :=
  norm_root_one (pow_ne_zero _ hp.out.ne_zero) (compatibleRootOfUnity_pow p n)

def tiltIntegersEpsilon (n : ℕ) : TiltIntegers p :=
  preTiltOfRootSystem (fun k => compatibleRootOfUnity p (n + k)) (compatibleRootOfUnity_norm p (n + 0)).le
    (fun k => compatibleRootOfUnity_succ p (n + k))

theorem tiltIntegersEpsilon_coeff (n k : ℕ) : PreTilt.coeff k (tiltIntegersEpsilon p n) =
    Ideal.Quotient.mk _ ⟨compatibleRootOfUnity p (n + k), (compatibleRootOfUnity_norm p _).le⟩ := rfl

theorem tiltIntegersEpsilon_pow (n : ℕ) : tiltIntegersEpsilon p (n + 1) ^ p = tiltIntegersEpsilon p n := by
  apply Perfection.ext; intro k
  show PreTilt.coeff k (tiltIntegersEpsilon p (n + 1) ^ p) = PreTilt.coeff k (tiltIntegersEpsilon p n)
  rw [map_pow, tiltIntegersEpsilon_coeff, tiltIntegersEpsilon_coeff, ← map_pow]
  congr 1; apply Subtype.ext
  simp only [SubmonoidClass.coe_pow]
  rw [show n + 1 + k = (n + k) + 1 by omega, compatibleRootOfUnity_succ]

theorem tiltIntegersEpsilon_s0 (n : ℕ) : untiltHom p (tiltIntegersEpsilon p n) = compatibleRootOfUnity p n := by
  rw [untiltHom_apply, tiltIntegersEpsilon, preTiltOfRootSystem_untilt]; rfl

theorem tiltIntegersEpsilon_act (σ : baseGaloisGroup p) (n a : ℕ) (ha : ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = a) :
    σ • tiltIntegersEpsilon p n = tiltIntegersEpsilon p n ^ a := by
  apply Perfection.ext; intro k
  show PreTilt.coeff k (galoisHomTiltIntegers p σ (tiltIntegersEpsilon p n)) = PreTilt.coeff k (tiltIntegersEpsilon p n ^ a)
  rw [galoisHomTiltIntegers_coeff σ _ k _ (tiltIntegersEpsilon_coeff p n k), map_pow, tiltIntegersEpsilon_coeff, ← map_pow]
  congr 1; apply Subtype.ext
  rw [unitBallEndOfIsometry_apply, galoisRingEquivCp_apply, SubmonoidClass.coe_pow]
  show σ • compatibleRootOfUnity p (n + k) = compatibleRootOfUnity p (n + k) ^ a
  rw [inertiaCyclotomicChar_cyc (n + k) _ (compatibleRootOfUnity_pow p _) σ, ha, map_natCast, ZMod.val_natCast,
    ← pow_eq_pow_mod a (compatibleRootOfUnity_pow p _)]

theorem norm_tiltIntegersEpsilon_sub_one : ‖tiltIntegersInclusion p (tiltIntegersEpsilon p 0) - 1‖ = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) := by
  have hpp := hp.out
  have hq0 : 0 < ‖(p : ℂ_[p])‖ := padicComplex_norm_prime_pos p
  have hq1 : ‖(p : ℂ_[p])‖ < 1 := padicComplex_norm_prime_lt_one₄ p
  have hprim : IsPrimitiveRoot (compatibleRootOfUnity p 1) p := by rw [compatibleRootOfUnity_one]; exact primitivePthRoot_prim p
  have hz2 : compatibleRootOfUnity p 2 ^ p = compatibleRootOfUnity p 1 := compatibleRootOfUnity_succ p 1
  have h1 : (‖compatibleRootOfUnity p 2 - 1‖ ^ p) ^ (p - 1) = ‖(p : ℂ_[p])‖ := by
    rw [norm_zeta2 hprim hz2 hq0 hq1, norm_zeta1 hprim]
  have ha2q : ‖(p : ℂ_[p])‖ < ‖compatibleRootOfUnity p 2 - 1‖ := by
    by_contra hc
    push Not at hc
    have hlt : ‖compatibleRootOfUnity p 2 - 1‖ ^ p < ‖(p : ℂ_[p])‖ :=
      lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) hc p)
        (pow_lt_self_of_lt_one₀ hq0 hq1 hpp.one_lt)
    have hle : (‖compatibleRootOfUnity p 2 - 1‖ ^ p) ^ (p - 1) ≤ ‖compatibleRootOfUnity p 2 - 1‖ ^ p :=
      pow_le_of_le_one (by positivity) (hlt.le.trans hq1.le) (by have := hpp.two_le; omega)
    linarith
  have hd := untiltHom_add_sub (tiltIntegersEpsilon p 2 - 1) 1
  rw [sub_add_cancel, map_one, tiltIntegersEpsilon_s0] at hd
  have hs : ‖untiltHom p (tiltIntegersEpsilon p 2 - 1)‖ = ‖compatibleRootOfUnity p 2 - 1‖ := by
    have e : untiltHom p (tiltIntegersEpsilon p 2 - 1) = (compatibleRootOfUnity p 2 - 1) +
        -(compatibleRootOfUnity p 2 - untiltHom p (tiltIntegersEpsilon p 2 - 1) - 1) := by ring
    have hdl : ‖-(compatibleRootOfUnity p 2 - untiltHom p (tiltIntegersEpsilon p 2 - 1) - 1)‖ < ‖compatibleRootOfUnity p 2 - 1‖ := by
      rw [norm_neg]; exact lt_of_le_of_lt hd ha2q
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hdl.ne', max_eq_left hdl.le]
  have e21 : tiltIntegersEpsilon p 2 ^ p = tiltIntegersEpsilon p 1 := tiltIntegersEpsilon_pow p 1
  have e10 : tiltIntegersEpsilon p 1 ^ p = tiltIntegersEpsilon p 0 := tiltIntegersEpsilon_pow p 0
  have he : tiltIntegersEpsilon p 0 - 1 = ((tiltIntegersEpsilon p 2 - 1) ^ p) ^ p := by
    rw [sub_pow_char, one_pow, sub_pow_char, one_pow, e21, e10]
  rw [← map_one (tiltIntegersInclusion p), ← map_sub, tiltField_norm_eq_norm_untiltHom, he, map_pow, map_pow, norm_pow, norm_pow, hs]
  have hp1r : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  rw [← pow_left_inj₀ (by positivity) (by positivity)
    (show p - 1 ≠ 0 by have := hpp.two_le; omega)]
  rw [← pow_mul, mul_comm p (p - 1), pow_mul, h1, padicComplex_norm_prime₄, ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul (by positivity), Nat.cast_sub hpp.one_le, Nat.cast_one]
  rw [show -((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) - 1) = -(p : ℝ) by
    field_simp [(sub_pos.mpr hp1r).ne']]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

end

end AbsoluteGrothendieck.SenDataFromTilt.T1
