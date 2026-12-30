import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Kummer.MinimalPolynomial

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial

variable {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))

theorem integral_generator_minpoly_properties (p : ℕ) [hp : Fact p.Prime] (C K : Subfield N) [FiniteDimensional K N]
    [IsGalois K N] (hC : isRootClosedConstantSet p v (C : Set N)) (hCK : C ≤ K)
    (hv : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z)
    (Y : N) (hYK : Y ∉ K) (hwK : Y ^ p ∈ K) (l : N) (hlC : l ∈ C) (ρ : ℝ)
    (hl : v l = (ρ : WithTop ℝ)) (hρ0 : 0 < ρ) (hρ1 : ((p : ℝ) - 1) * ρ < 1)
    (hY1 : ((p * ρ : ℝ) : WithTop ℝ) ≤ v (Y ^ p - 1)) :
    0 ≤ v ((Y - 1) / l) ∧
    IntermediateField.adjoin K {(Y - 1) / l} = IntermediateField.adjoin K {Y} ∧
    (∀ i, 0 ≤ v (algebraMap K N ((minpoly K ((Y - 1) / l)).coeff i))) ∧
    ((minpoly K ((Y - 1) / l)).map (algebraMap K N)).derivative.eval ((Y - 1) / l) =
      ((p : N) * (l ^ (p - 1))⁻¹) * Y ^ (p - 1) ∧
    v (Y ^ (p - 1)) = 0 ∧
    ∀ z ∈ IntermediateField.adjoin K {Y}, 0 ≤ v z → ∃ G : K[X],
      (∀ i, 0 ≤ v (algebraMap K N (G.coeff i))) ∧
      ((p : N) * (l ^ (p - 1))⁻¹) * z = aeval ((Y - 1) / l) G := by
  classical
  have hp0 : 0 < p := hp.out.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hvp1 : v (p : N) = ((1 : ℝ) : WithTop ℝ) := hC.2.2.2
  have hvp : (1 : WithTop ℝ) ≤ v (p : N) := by rw [hvp1, WithTop.coe_one]
  have hpN : (p : N) ≠ 0 := ne_zero_of_val v hvp1
  have hlK : l ∈ K := hCK hlC
  have hl0 : l ≠ 0 := ne_zero_of_val v hl
  have hal : ∀ z : K, algebraMap K N z = (z : N) := fun _ => rfl
  have hYp : v (Y ^ p) = ((0 : ℝ) : WithTop ℝ) := by
    apply val_eq_of_close v (x := 1) (by rw [v.map_one, WithTop.coe_zero])
    exact lt_of_lt_of_le (by exact_mod_cast (by positivity : (0 : ℝ) < p * ρ)) hY1
  have hYv : v Y = ((0 : ℝ) : WithTop ℝ) := by
    rw [val_zero_of_pow v hp0 (by rw [hYp, WithTop.coe_zero]), WithTop.coe_zero]
  have hY0 : Y ≠ 0 := ne_zero_of_val v hYv
  have hY1' : (ρ : WithTop ℝ) ≤ v (Y - 1) := by
    by_contra hlt
    push Not at hlt
    have hne : Y - 1 ≠ 0 := by
      intro h; rw [h, AddValuation.map_zero] at hlt; exact not_top_lt hlt
    obtain ⟨γ, hγ⟩ := exists_real_addValuation_of_ne_zero v hne
    have hγρ : γ < ρ := by rw [hγ] at hlt; exact_mod_cast hlt
    have hγ0 : 0 ≤ γ := by
      have : (0 : WithTop ℝ) ≤ v (Y - 1) :=
        le_addValuation_sub v (by rw [hYv, WithTop.coe_zero]) (by rw [v.map_one])
      rw [hγ] at this; exact_mod_cast this
    have hE := one_add_le_addValuation_frobenius_add_sub v p hvp hγ0 (s := 1) (t := Y - 1) (by rw [v.map_one])
      (le_of_eq hγ.symm)
    have hpow := addValuation_pow_eq_coe v hγ p
    have hlt2 : v ((Y - 1) ^ p) < v ((1 + (Y - 1)) ^ p - 1 ^ p - (Y - 1) ^ p) := by
      rw [hpow]; refine lt_of_lt_of_le ?_ hE
      exact_mod_cast (by nlinarith : (p : ℝ) * γ < 1 + γ)
    have hsum : Y ^ p - 1 = (Y - 1) ^ p + ((1 + (Y - 1)) ^ p - 1 ^ p - (Y - 1) ^ p) := by ring
    have h3 := v.map_add_eq_of_lt_left hlt2
    rw [← hsum, hpow] at h3
    rw [h3] at hY1
    have : (p : ℝ) * ρ ≤ p * γ := by exact_mod_cast hY1
    nlinarith
  set x := (Y - 1) / l with hx
  have hx0 : 0 ≤ v x := by
    have := coe_sub_le_addValuation_div v hY1' hl; rwa [sub_self, WithTop.coe_zero] at this
  have hxY : x ∈ IntermediateField.adjoin K {Y} := by
    have hl' : l ∈ IntermediateField.adjoin K {Y} :=
      IntermediateField.algebraMap_mem _ (⟨l, hlK⟩ : K)
    have hY' := IntermediateField.mem_adjoin_simple_self K Y
    exact IntermediateField.div_mem _
      (IntermediateField.sub_mem _ hY' (IntermediateField.one_mem _)) hl'
  have hYx : Y ∈ IntermediateField.adjoin K {x} := by
    have hl' : l ∈ IntermediateField.adjoin K {x} :=
      IntermediateField.algebraMap_mem _ (⟨l, hlK⟩ : K)
    have hx' := IntermediateField.mem_adjoin_simple_self K x
    have e : Y = l * x + 1 := by rw [hx, mul_div_cancel₀ _ hl0]; ring
    rw [e]
    exact IntermediateField.add_mem _ (IntermediateField.mul_mem _ hl' hx')
      (IntermediateField.one_mem _)
  have hadj : IntermediateField.adjoin K {x} = IntermediateField.adjoin K {Y} :=
    le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hxY)
      (IntermediateField.adjoin_simple_le_iff.mpr hYx)
  obtain ⟨ζ, hζC, hζ⟩ := hC.2.1
  have hζK : ζ ∈ K := hCK hζC
  have hζv : v ζ = ((0 : ℝ) : WithTop ℝ) := by
    rw [val_zero_of_pow v hp0 (by rw [hζ.pow_eq_one, v.map_one]), WithTop.coe_zero]
  have hζ0 : ζ ≠ 0 := ne_zero_of_val v hζv
  set wK : K := ⟨Y ^ p, hwK⟩ with hwK_def
  have hnp : ∀ b : K, b ^ p ≠ wK := by
    intro b hb
    have hb' : (b : N) ^ p = Y ^ p := by
      have := congrArg Subtype.val hb; simpa [wK] using this
    have hb0 : (b : N) ≠ 0 := by
      intro h; rw [h, zero_pow hp0.ne'] at hb'; exact hY0 (pow_eq_zero_iff hp0.ne' |>.mp hb'.symm)
    have h1 : (Y / b) ^ p = 1 := by rw [div_pow, ← hb', div_self (pow_ne_zero _ hb0)]
    have : NeZero p := ⟨hp0.ne'⟩
    obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    apply hYK
    have e : Y = ζ ^ i * b := by rw [hi, div_mul_cancel₀ _ hb0]
    rw [e]; exact K.mul_mem (K.pow_mem hζK i) b.2
  have hirr : Irreducible (X ^ p - Polynomial.C wK) := X_pow_sub_C_irreducible_of_prime hp.out hnp
  have hmin : ∀ j : ℕ, minpoly K (ζ ^ j * Y) = X ^ p - Polynomial.C wK := by
    intro j
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ hp0.ne')).symm
    rw [map_sub, map_pow, aeval_X, aeval_C, hal]
    show (ζ ^ j * Y) ^ p - Y ^ p = 0
    rw [mul_pow, ← pow_mul, mul_comm j p, pow_mul, hζ.pow_eq_one, one_pow, one_mul, sub_self]
  have hminY : minpoly K Y = X ^ p - Polynomial.C wK := by simpa using hmin 0
  have hσex : ∀ j : ℕ, ∃ σ : N ≃ₐ[K] N, σ Y = ζ ^ j * Y := by
    intro j
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := N)
      (x := ζ ^ j * Y) (y := Y)).mp (by rw [hmin j, hminY])
    exact ⟨σ, hσ⟩
  choose σ hσ using hσex
  set m : K := ⟨l⁻¹, K.inv_mem hlK⟩ with hm
  set F : K[X] := (X + Polynomial.C m) ^ p - Polynomial.C (wK * m ^ p) with hF
  have hmon : ((X + Polynomial.C m) ^ p).Monic := (monic_X_add_C m).pow p
  have hnd : ((X + Polynomial.C m) ^ p).natDegree = p := by
    rw [(monic_X_add_C m).natDegree_pow, natDegree_X_add_C, mul_one]
  have hFm : F.Monic := hmon.sub_of_left (lt_of_le_of_lt degree_C_le
    (by rw [degree_eq_natDegree hmon.ne_zero, hnd]; exact_mod_cast hp0))
  have hFd : F.natDegree = p := by rw [hF, natDegree_sub_C, hnd]
  have hFmap : F.map (algebraMap K N) = (X + Polynomial.C l⁻¹) ^ p - Polynomial.C (Y ^ p * l⁻¹ ^ p) := by
    rw [hF, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, map_X, map_C, map_C]
    rfl
  have hFev : ∀ z, aeval z F = (z + l⁻¹) ^ p - Y ^ p * l⁻¹ ^ p := by
    intro z; rw [← eval_map_algebraMap, hFmap]; simp
  have hder : ∀ z, (F.map (algebraMap K N)).derivative.eval z = (p : N) * (z + l⁻¹) ^ (p - 1) := by
    intro z; rw [hFmap, derivative_sub, derivative_C, sub_zero, derivative_X_add_C_pow]; simp
  set xs : ℕ → N := fun j => (ζ ^ j * Y - 1) / l with hxs
  have hxs0 : xs 0 = x := by simp [hxs, hx]
  have hxsl : ∀ j, xs j + l⁻¹ = ζ ^ j * Y * l⁻¹ := by
    intro j; simp only [hxs]; field_simp; ring
  have hroot : ∀ j ∈ Finset.range p, aeval (xs j) F = 0 := by
    intro j _
    rw [hFev, hxsl, mul_pow, mul_pow, ← pow_mul, mul_comm j p, pow_mul, hζ.pow_eq_one, one_pow,
      one_mul, sub_self]
  have hσl : ∀ j, σ j l = l := fun j => (σ j).commutes (⟨l, hlK⟩ : K)
  have hσx : ∀ j ∈ Finset.range p, σ j x = xs j := by
    intro j _
    rw [hx, map_div₀, map_sub, map_one, hσ j, hσl j]
  have hint : ∀ j ∈ Finset.range p, 0 ≤ v (xs j) := by
    intro j hj; rw [← hσx j hj, hv]; exact hx0
  have hinj : Set.InjOn xs (Finset.range p : Set ℕ) := by
    intro j hj k hk hjk
    have h1 := sub_left_inj.mp ((div_left_inj' hl0).mp hjk)
    exact hζ.pow_inj (Finset.mem_range.mp (Finset.mem_coe.mp hj))
      (Finset.mem_range.mp (Finset.mem_coe.mp hk)) (mul_right_cancel₀ hY0 h1)
  have hxint : IsIntegral K x := IsIntegral.of_finite K x
  have hYint : IsIntegral K Y := IsIntegral.of_finite K Y
  have hdeg : (minpoly K x).natDegree = p := by
    rw [← IntermediateField.adjoin.finrank hxint, hadj, IntermediateField.adjoin.finrank hYint,
      hminY, natDegree_X_pow_sub_C]
  have hFroot : aeval x F = 0 := by rw [← hxs0]; exact hroot 0 (Finset.mem_range.mpr hp0)
  have hminx : minpoly K x = F := (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxint) hFm
    (minpoly.dvd K x hFroot) (by rw [hFd, hdeg])).symm
  have hxl : x + l⁻¹ = Y * l⁻¹ := by rw [← hxs0, hxsl, pow_zero, one_mul]
  have hmv : v l⁻¹ = ((-ρ : ℝ) : WithTop ℝ) := addValuation_inv_eq_coe v hl
  refine ⟨hx0, hadj, ?_, ?_, ?_, ?_⟩
  ·
    intro i
    rw [hminx, ← coeff_map, hFmap, coeff_sub, coeff_X_add_C_pow, coeff_C]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [if_true, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have e : l⁻¹ ^ p - Y ^ p * l⁻¹ ^ p = -(Y ^ p - 1) * l⁻¹ ^ p := by ring
      rw [e]
      have h := coe_add_le_addValuation_mul v (le_addValuation_neg v hY1) (le_of_eq (addValuation_pow_eq_coe v hmv p).symm)
      refine le_trans (le_of_eq ?_) h
      rw [eq_comm, WithTop.coe_eq_zero]; ring
    · rw [if_neg hi0, sub_zero]
      by_cases hip : i < p
      · have hc := choose_val v p hvp hi0 hip
        have h1 := add_le_addValuation_mul_withTop v (le_of_eq (addValuation_pow_eq_coe v hmv (p - i)).symm) hc
        refine le_trans ?_ h1
        rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_nonneg]
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi0
        have : ((p - i : ℕ) : ℝ) ≤ (p : ℝ) - 1 := by rw [Nat.cast_sub hip.le]; linarith
        nlinarith
      · have : p - i = 0 := by omega
        rw [this, pow_zero, one_mul]; exact zero_le_addValuation_natCast v _
  ·
    rw [hminx, hder, hxl, mul_pow, inv_pow]; ring
  ·
    rw [addValuation_pow_eq_coe v hYv]; simp
  ·
    intro z hz hzv
    rw [← hadj] at hz
    have hmem : z ∈ (IntermediateField.adjoin K {x}).toSubalgebra := hz
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨g, hg⟩ := hmem
    set g' := g %ₘ F with hg'
    have hg'ev : aeval x g' = z := by rw [hg', aeval_modByMonic_eq_self_of_root hFroot]; exact hg
    have hg'deg : g'.degree < p := by
      have := degree_modByMonic_lt g hFm
      rwa [degree_eq_natDegree hFm.ne_zero, hFd] at this
    set c1K : K := ⟨(p : N) * (l ^ (p - 1))⁻¹,
      K.mul_mem (natCast_mem K p) (K.inv_mem (K.pow_mem hlK _))⟩ with hc1K
    have hc1 : ∀ j ∈ Finset.range p, 0 ≤ v (algebraMap K N c1K *
        (eval (xs j) (derivative (F.map (algebraMap K N))))⁻¹) := by
      intro j _
      rw [hal, hder, hxsl]
      have e : (p : N) * (l ^ (p - 1))⁻¹ * ((p : N) * (ζ ^ j * Y * l⁻¹) ^ (p - 1))⁻¹ =
          ((ζ ^ j * Y) ^ (p - 1))⁻¹ := by
        rw [mul_pow (ζ ^ j * Y) l⁻¹, inv_pow]
        have : (ζ ^ j * Y) ^ (p - 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hζ0) hY0)
        field_simp
      show 0 ≤ v ((p : N) * (l ^ (p - 1))⁻¹ * ((p : N) * (ζ ^ j * Y * l⁻¹) ^ (p - 1))⁻¹)
      rw [e, addValuation_inv_eq_coe v (addValuation_pow_eq_coe v (addValuation_mul_eq_coe v (addValuation_pow_eq_coe v hζv j) hYv) (p - 1))]
      simp
    refine ⟨Polynomial.C c1K * g', fun i => ?_, ?_⟩
    · rw [coeff_C_mul, map_mul]
      exact addValuation_coeff_bound_of_interpolation v K p xs hinj F hFm hFd hroot hint x σ hσx hv _ hc1 g' hg'deg
        (by rw [hg'ev]; exact hzv) i
    · rw [map_mul, aeval_C, hg'ev]; rfl

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
