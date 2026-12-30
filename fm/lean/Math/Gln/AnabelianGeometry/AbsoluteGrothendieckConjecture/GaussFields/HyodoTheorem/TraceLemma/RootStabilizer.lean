import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Valuation

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.AlmostPurity₂ Polynomial

section

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem eps_pow_one (ε : ℕ → CC) (hε : isCompatibleRootsOfUnity p ε) (m : ℕ) :
    ε (m + 1) ^ p ^ m = ε 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_mul, hε.2.2 (m + 1), ih]

theorem compatibleRootsOfUnity_succ_pow_eq_one (ε : ℕ → CC) (hε : isCompatibleRootsOfUnity p ε) (m : ℕ) :
    ε (m + 1) ^ p ^ (m + 1) = 1 := by
  rw [pow_succ, pow_mul, eps_pow_one ε hε m, hε.2.2 0, hε.1]

theorem eps_order (ε : ℕ → CC) (hε : isCompatibleRootsOfUnity p ε) (m : ℕ) :
    orderOf (ε (m + 1)) = p ^ (m + 1) := by
  exact orderOf_eq_prime_pow (by rw [eps_pow_one ε hε m]; exact hε.2.1)
    (compatibleRootsOfUnity_succ_pow_eq_one ε hε m)

theorem gaussVariable_ne_zero₂ (S : gaussFieldSetting p CC) (i : Fin S.g) : S.y i ≠ 0 := by
  have h := S.gauss (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  have h1 : mvPolynomialGaussNorm (MvPolynomial.X i : MvPolynomial (Fin S.g) S.C') = 1 := by
    classical
    simp [mvPolynomialGaussNorm, MvPolynomial.support_X, MvPolynomial.coeff_X]
  rw [h1] at h
  intro h0
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem gaussVariable_root_ne_zero (S : gaussFieldSetting p CC) (r : ℕ → CC) (i : Fin S.g)
    (hr : isCompatiblePowRoots p (S.y i) r) (n : ℕ) : r n ≠ 0 := by
  induction n with
  | zero => rw [hr.1]; exact gaussVariable_ne_zero₂ S i
  | succ n ih =>
    intro h0
    apply ih
    rw [← hr.2 n, h0, zero_pow (Fact.out : p.Prime).ne_zero]

end

theorem kummerKernelEqRootStabilizer_thm : kummerKernelEqRootStabilizer := by
  intro p _ CC _ _ _ _ _ S ε r κ hK σ
  obtain ⟨hε, hri⟩ := hK
  constructor
  · intro hσ i n
    have h0 : κ i σ = 0 := hσ i
    rw [(hri i).2 σ n, h0, map_zero, ZMod.val_zero, pow_zero, one_mul]
  · intro hfix i
    rw [← PadicInt.ext_of_toZModPow]
    intro n
    rw [map_zero]
    cases n with
    | zero =>
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ m =>
      have hk := (hri i).2 σ (m + 1)
      rw [hfix i (m + 1)] at hk
      have hne := gaussVariable_root_ne_zero S (r i) i (hri i).1 (m + 1)
      have h1 : ε (m + 1) ^ (PadicInt.toZModPow (m + 1) (κ i σ)).val = 1 := by
        have := hk.symm
        rwa [mul_eq_right₀ hne] at this
      have hd := orderOf_dvd_of_pow_eq_one h1
      rw [eps_order ε hε m] at hd
      have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (m + 1) (κ i σ))]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

theorem constantFieldProperties_thm : constantFieldProperties := by
  intro p _ CC _ _ _ _ _ S
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have := S.C'_algClosed
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc n hn
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hc⟩ : S.C') hn
    exact ⟨d, d.2, by have h := congrArg Subtype.val hd; simpa using h⟩
  · have : NeZero ((p : ℕ) : S.C') := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
    have hdeg : (Polynomial.cyclotomic p S.C').degree ≠ 0 :=
      (Polynomial.degree_cyclotomic_pos p S.C' (Fact.out : p.Prime).pos).ne'
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p S.C') hdeg
    have hprim : IsPrimitiveRoot ζ p := (Polynomial.isRoot_cyclotomic_iff).mp hζ
    exact ⟨ζ, ζ.2, hprim.map_of_injective (f := S.C'.subtype) S.C'.subtype_injective⟩
  · intro q
    have hb : 0 < q.den := q.den_pos
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (((p : ℕ) : S.C')) hb
    have hdn : ‖(d : CC)‖ ^ q.den = (p : ℝ)⁻¹ := by
      have h := congrArg Subtype.val hd
      push_cast at h
      rw [← norm_pow, h]; exact S.norm_p
    have hd0 : (d : CC) ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow hb.ne'] at hdn
      exact (inv_pos.mpr hp0).ne' hdn.symm
    have hdr : ‖(d : CC)‖ = (p : ℝ) ^ (-(1 / (q.den : ℝ))) := by
      have h1 : (‖(d : CC)‖ ^ q.den) ^ (1 / (q.den : ℝ)) = ‖(d : CC)‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        rw [mul_one_div_cancel (by exact_mod_cast hb.ne'), Real.rpow_one]
      rw [← h1, hdn, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le]
    refine ⟨(d : CC) ^ q.num, ?_, ?_⟩
    · exact zpow_mem d.2 _
    · rcases negLogNormValuation_zero_or (p := p) ((d : CC) ^ q.num) with ⟨h0, -⟩ | ⟨-, hv⟩
      · exact absurd h0 (zpow_ne_zero _ hd0)
      · rw [hv, norm_zpow, hdr, ← Real.rpow_intCast, ← Real.rpow_mul hp0.le,
          Real.logb_rpow hp0 hp1.ne']
        congr 1
        rw [Rat.cast_def]
        ring
  · rcases negLogNormValuation_zero_or (p := p) ((p : ℕ) : CC) with ⟨h0, -⟩ | ⟨-, hv⟩
    · exfalso
      have := S.norm_p; rw [h0, norm_zero] at this
      exact (inv_pos.mpr hp0).ne' this.symm
    · rw [hv, S.norm_p, Real.logb_inv, Real.logb_self_eq_one hp1]
      simp

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
