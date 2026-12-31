import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthThree.HigherOrderDivision.Substitution
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem QR_deg (N : ℕ) : ∀ n l, n < l →
    (monomialDivQuotRem p N n).1.coeff l = 0 ∧ (monomialDivQuotRem p N n).2.coeff l = 0 := by
  intro n
  induction n with
  | zero =>
    intro l hl
    simp [monomialDivQuotRem, Polynomial.coeff_one]
    omega
  | succ n ih =>
    intro l hl
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [monomialDivQuotRem_succ]
    refine ⟨?_, ?_⟩
    · simp only
      rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C, if_neg (by omega),
        (ih l' (by omega)).1, add_zero]
    · simp only
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, (ih l' (by omega)).2,
        Polynomial.coeff_C_mul, onePlusXPowSubOne_coeff, if_neg (by omega)]
      rcases Nat.lt_or_ge n (N - 1) with h1 | h1
      · rw [(ih (N - 1) h1).2]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem polyInVariable_onePlusXPowSubOne {h : ℕ} (k : ℕ) (i : Fin h) :
    polyInVariable p i (onePlusXPowSubOne p (p ^ k)) = torsionIdealGen p k i := by
  simp [polyInVariable, onePlusXPowSubOne, torsionIdealGen, add_comm]

theorem torsionIdealGen_mem {h : ℕ} (k : ℕ) (ρ : ℝ) (i : Fin h) :
    torsionIdealGen p k i ∈ tateAlgebraEqualRadius ℂ_[p] h ρ :=
  sub_mem (pow_mem (add_mem (one_mem _) (tate_X p ρ i)) _) (one_mem _)

theorem polyFamilyCoeffBound_monomialDivQuotRem_fst (k : ℕ) : polyFamilyCoeffBound p (torsionPointRadius p k) (fun n => (monomialDivQuotRem p (p ^ k) n).1) :=
  polyFamilyCoeffBound_of_norm_coeff_le p (rho_radius_pos p k) fun n l => (norm_coeff_monomialDivQuotRem_le p k n).2 l

theorem polyFamilyCoeffBound_monomialDivQuotRem_snd (k : ℕ) : polyFamilyCoeffBound p (torsionPointRadius p k) (fun n => (monomialDivQuotRem p (p ^ k) n).2) :=
  polyFamilyCoeffBound_of_norm_coeff_le p (B := 1) (rho_radius_pos p k) fun n l => by
    rw [one_mul]; exact (norm_coeff_monomialDivQuotRem_le p k n).1 l

theorem eq_torsionIdealGen_mul_subst_quot_add_subst_rem {h k : ℕ} {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) (i : Fin h) :
    f = torsionIdealGen p k i * polyFamilySubst p i (fun n => (monomialDivQuotRem p (p ^ k) n).1) f +
      polyFamilySubst p i (fun n => (monomialDivQuotRem p (p ^ k) n).2) f := by
  have hρ := rho_radius_pos p k
  have hQ := polyFamilyCoeffBound_monomialDivQuotRem_fst p k
  have hR := polyFamilyCoeffBound_monomialDivQuotRem_snd p k
  have hωQ : polyFamilyCoeffBound p (torsionPointRadius p k)
      (fun n => onePlusXPowSubOne p (p ^ k) * (monomialDivQuotRem p (p ^ k) n).1) := by
    refine polyFamilyCoeffBound_of_norm_coeff_le p (B := 1) hρ fun n l => ?_
    have e : onePlusXPowSubOne p (p ^ k) * (monomialDivQuotRem p (p ^ k) n).1 =
        Polynomial.X ^ n - (monomialDivQuotRem p (p ^ k) n).2 := by
      rw [monomialDivQuotRem_eq p (p ^ k) n]; ring
    rw [e, Polynomial.coeff_sub, one_mul]
    refine (mul_le_mul_of_nonneg_right (complexPadic_norm_sub_le_max p _ _) (pow_nonneg hρ.le l)).trans ?_
    rw [max_mul_of_nonneg _ _ (pow_nonneg hρ.le l)]
    refine max_le ?_ ((norm_coeff_monomialDivQuotRem_le p k n).1 l)
    rw [Polynomial.coeff_X_pow]
    split_ifs with hl
    · subst hl; simp
    · simp only [norm_zero, zero_mul]; positivity
  calc f = polyFamilySubst p i (fun n => Polynomial.X ^ n) f := (polyFamilySubst_id p i f).symm
    _ = polyFamilySubst p i (fun n => onePlusXPowSubOne p (p ^ k) * (monomialDivQuotRem p (p ^ k) n).1 +
          (monomialDivQuotRem p (p ^ k) n).2) f := by
        congr 1; funext n; exact monomialDivQuotRem_eq p (p ^ k) n
    _ = polyFamilySubst p i (fun n => onePlusXPowSubOne p (p ^ k) * (monomialDivQuotRem p (p ^ k) n).1) f +
          polyFamilySubst p i (fun n => (monomialDivQuotRem p (p ^ k) n).2) f := polyFamilySubst_add p hρ hωQ hR hf i
    _ = polyInVariable p i (onePlusXPowSubOne p (p ^ k)) * polyFamilySubst p i (fun n => (monomialDivQuotRem p (p ^ k) n).1) f +
          polyFamilySubst p i (fun n => (monomialDivQuotRem p (p ^ k) n).2) f := by
        rw [← polyFamilySubst_mulPoly p hρ hQ hf i]
    _ = _ := by rw [polyInVariable_onePlusXPowSubOne]

theorem polyFamilySubst_degOther {h : ℕ} (i m : Fin h) (hm : m ≠ i) (P : ℕ → Polynomial ℂ_[p])
    {f : MvPowerSeries (Fin h) ℂ_[p]} {N : ℕ}
    (hf : ∀ L : Fin h →₀ ℕ, N ≤ L m → coeff L f = 0) :
    ∀ L : Fin h →₀ ℕ, N ≤ L m → coeff L (polyFamilySubst p i P f) = 0 := by
  intro L hL
  rw [polyFamilySubst_coeff]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  rw [hf _ (by simpa [Finsupp.update_apply, hm] using hL), zero_mul]

theorem polyFamilySubst_degSelf {h : ℕ} (i : Fin h) {P : ℕ → Polynomial ℂ_[p]} {N : ℕ}
    (hP : ∀ n l, N ≤ l → (P n).coeff l = 0) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    ∀ L : Fin h →₀ ℕ, N ≤ L i → coeff L (polyFamilySubst p i P f) = 0 := by
  intro L hL
  rw [polyFamilySubst_coeff]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  rw [hP n _ hL, mul_zero]

theorem exists_division_torsionIdealGen_finset {h k : ℕ} {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) (T : Finset (Fin h)) :
    ∃ (q : Fin h → MvPowerSeries (Fin h) ℂ_[p]) (r : MvPowerSeries (Fin h) ℂ_[p]),
      (∀ i, q i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
        polyradiusGaussNorm (fun _ => torsionPointRadius p k) (q i) ≤ p * polyradiusGaussNorm (fun _ => torsionPointRadius p k) f) ∧
      r ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p k) r ≤ polyradiusGaussNorm (fun _ => torsionPointRadius p k) f ∧
      (∀ m ∈ T, ∀ L : Fin h →₀ ℕ, p ^ k ≤ L m → coeff L r = 0) ∧
      f = ∑ i ∈ T, torsionIdealGen p k i * q i + r := by
  classical
  have hρ := rho_radius_pos p k
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hG : 0 ≤ polyradiusGaussNorm (fun _ => torsionPointRadius p k) f :=
    MvPowerSeries.gaussNorm_nonneg _ _ _ fun _ => norm_nonneg _
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0, f, fun i => ⟨zero_mem _, ?_⟩, hf, le_rfl, by simp, by simp⟩
    simp only [Pi.zero_apply]
    rw [show polyradiusGaussNorm (fun _ => torsionPointRadius p k) (0 : MvPowerSeries (Fin h) ℂ_[p]) = 0 from
      MvPowerSeries.gaussNorm_zero _ _ norm_zero]
    positivity
  | insert a T ha ih =>
    obtain ⟨q, r, hq, hr, hrG, hdeg, hfeq⟩ := ih
    set q' := polyFamilySubst p a (fun n => (monomialDivQuotRem p (p ^ k) n).1) r with hq'
    set r' := polyFamilySubst p a (fun n => (monomialDivQuotRem p (p ^ k) n).2) r with hr'
    have hd : r = torsionIdealGen p k a * q' + r' := eq_torsionIdealGen_mul_subst_quot_add_subst_rem p hr a
    have hQB : ∀ n l, ‖(monomialDivQuotRem p (p ^ k) n).1.coeff l‖ * torsionPointRadius p k ^ l ≤
        (p : ℝ) * torsionPointRadius p k ^ n := fun n l => (norm_coeff_monomialDivQuotRem_le p k n).2 l
    have hRB : ∀ n l, ‖(monomialDivQuotRem p (p ^ k) n).2.coeff l‖ * torsionPointRadius p k ^ l ≤
        1 * torsionPointRadius p k ^ n := fun n l => by rw [one_mul]; exact (norm_coeff_monomialDivQuotRem_le p k n).1 l
    have hQd : ∀ n l, n < l → (monomialDivQuotRem p (p ^ k) n).1.coeff l = 0 :=
      fun n l hl => (QR_deg p _ n l hl).1
    have hRd : ∀ n l, n < l → (monomialDivQuotRem p (p ^ k) n).2.coeff l = 0 :=
      fun n l hl => (QR_deg p _ n l hl).2
    refine ⟨Function.update q a q', r', fun i => ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hi : i = a
      · subst hi
        rw [Function.update_self]
        exact ⟨polyFamilySubst_mem p hρ hp0 hQB hQd hr i,
          (polyFamilySubst_gauss p hρ hp0 hQB hr i).trans (mul_le_mul_of_nonneg_left hrG hp0)⟩
      · rw [Function.update_of_ne hi]; exact hq i
    · exact polyFamilySubst_mem p hρ zero_le_one hRB hRd hr a
    · exact (polyFamilySubst_gauss p hρ zero_le_one hRB hr a).trans (by rw [one_mul]; exact hrG)
    · intro m hm L hL
      rcases Finset.mem_insert.1 hm with rfl | hm'
      · exact polyFamilySubst_degSelf p m (fun n l hl => coeff_monomialDivQuotRem_snd_eq_zero p hN n l hl) r L hL
      · have hma : m ≠ a := fun e => ha (e ▸ hm')
        exact polyFamilySubst_degOther p a m hma _ (hdeg m hm') L hL
    · calc f = ∑ i ∈ T, torsionIdealGen p k i * q i + r := hfeq
        _ = ∑ i ∈ T, torsionIdealGen p k i * q i + (torsionIdealGen p k a * q' + r') := by rw [← hd]
        _ = _ := by
          have hs : ∑ i ∈ T, torsionIdealGen p k i * Function.update q a q' i =
              ∑ i ∈ T, torsionIdealGen p k i * q i := Finset.sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
          rw [Finset.sum_insert ha, Function.update_self, hs]
          ring

theorem eq_zero_of_degree_lt_of_vanish_torsionPoint {h k : ℕ} {r : MvPowerSeries (Fin h) ℂ_[p]}
    (hdeg : ∀ m : Fin h, ∀ L : Fin h →₀ ℕ, p ^ k ≤ L m → coeff L r = 0)
    (hvan : ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → evalCpPowerSeries p z r = 0) : r = 0 := by
  classical
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  set B : Finset (Fin h →₀ ℕ) := (Fintype.piFinset fun _ : Fin h =>
    Finset.range (p ^ k)).image Finsupp.equivFunOnFinite.symm with hBdef
  have hB : ∀ L, coeff L r ≠ 0 → L ∈ B := by
    intro L hL
    refine Finset.mem_image.2 ⟨⇑L, Fintype.mem_piFinset.2 fun m => Finset.mem_range.2 ?_,
      by simp⟩
    by_contra hc
    exact hL (hdeg m L (not_lt.1 hc))
  set P : MvPolynomial (Fin h) ℂ_[p] := ∑ L ∈ B, MvPolynomial.monomial L (coeff L r) with hPdef
  have hPc : ∀ L, MvPolynomial.coeff L P = coeff L r := by
    intro L
    simp only [hPdef, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hL
    · rfl
    · by_contra hc
      exact hL (hB L (Ne.symm hc))
  set S : Fin h → Finset ℂ_[p] := fun _ =>
    (Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p])).image (· - 1) with hSdef
  have hcard : ∀ m, (S m).card = p ^ k := by
    intro m
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ k)
    rw [hSdef, Finset.card_image_of_injective _ (sub_left_injective), hω.card_nthRootsFinset]
  have hP0 : P = 0 := by
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P S (fun m => ?_) (fun x hx => ?_)
    · rw [hcard m, MvPolynomial.degreeOf_lt_iff hN]
      intro L hL
      rw [CompatibilityTheory.MvPolynomial.mem_support_iff, hPc] at hL
      by_contra hc
      exact hL (hdeg m L (not_lt.1 hc))
    · have hxT : isLevelTorsionPoint p k x := by
        intro m
        obtain ⟨ζ, hζ, hζx⟩ := Finset.mem_image.1 (hx m)
        rw [← hζx, add_sub_cancel]
        exact (Polynomial.mem_nthRootsFinset hN 1).1 hζ
      have h0 := hvan x hxT
      unfold evalCpPowerSeries at h0
      rw [tsum_eq_sum (s := B) fun M hM => by
        rw [show coeff M r = 0 from by_contra fun hc => hM (hB M hc), zero_mul]] at h0
      rw [← h0, hPdef, map_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  ext L
  rw [← hPc, hP0, CompatibilityTheory.MvPolynomial.coeff_zero, map_zero]

theorem eval_torsionIdealGen_eq_zero {h k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (i : Fin h) :
    evalCpPowerSeries p z (torsionIdealGen p k i) = 0 := by
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  have hX := tate_X p (torsionPointRadius p k) i
  have e : (⟨torsionIdealGen p k i, torsionIdealGen_mem p k _ i⟩ : tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) =
      (1 + ⟨X i, hX⟩) ^ (p ^ k) - 1 := Subtype.ext (by simp [torsionIdealGen])
  have := congrArg (tateAlgebraEvalHom p hzn) e
  rw [map_sub, map_pow, map_add, map_one] at this
  change evalCpPowerSeries p z (torsionIdealGen p k i) = _ at this
  rw [this]
  change (1 + evalCpPowerSeries p z (X i)) ^ (p ^ k) - 1 = 0
  rw [evalCpPowerSeries_X, hz i, sub_self]

theorem evalCpPowerSeries_finset_sum {h : ℕ} {ρ : ℝ} {z : Fin h → ℂ_[p]} (hz : ∀ m, ‖z m‖ ≤ ρ) {ι : Type*}
    (s : Finset ι) (F : ι → MvPowerSeries (Fin h) ℂ_[p])
    (hF : ∀ t ∈ s, F t ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) :
    evalCpPowerSeries p z (∑ t ∈ s, F t) = ∑ t ∈ s, evalCpPowerSeries p z (F t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalCpPowerSeries_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalCpPowerSeries_add p hz (hF a (Finset.mem_insert_self a s))
        (sum_mem fun t ht => hF t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => hF t (Finset.mem_insert_of_mem ht)]

theorem exists_eq_sum_torsionIdealGen_mul {h k : ℕ} {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k))
    (hvan : ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → evalCpPowerSeries p z f = 0) :
    ∃ q : Fin h → MvPowerSeries (Fin h) ℂ_[p],
      (∀ i, q i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
        polyradiusGaussNorm (fun _ => torsionPointRadius p k) (q i) ≤ p * polyradiusGaussNorm (fun _ => torsionPointRadius p k) f) ∧
      f = ∑ i, torsionIdealGen p k i * q i := by
  obtain ⟨q, r, hq, hr, -, hdeg, hfeq⟩ := exists_division_torsionIdealGen_finset p hf Finset.univ
  refine ⟨q, hq, ?_⟩
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin h)),
      torsionIdealGen p k i * q i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) :=
    fun i _ => mul_mem (torsionIdealGen_mem p k _ i) (hq i).1
  have hr0 : r = 0 := by
    refine eq_zero_of_degree_lt_of_vanish_torsionPoint p (fun m L hL => hdeg m (Finset.mem_univ m) L hL) fun z hz => ?_
    have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
    have h1 := congrArg (evalCpPowerSeries p z) hfeq
    rw [hvan z hz, evalCpPowerSeries_add p hzn (sum_mem hmem) hr, evalCpPowerSeries_finset_sum p hzn _ _ hmem] at h1
    simp only [fun i => evalCpPowerSeries_mul p hzn (torsionIdealGen_mem p k _ i) (hq i).1, eval_torsionIdealGen_eq_zero p hz,
      zero_mul, Finset.sum_const_zero, zero_add] at h1
    exact h1.symm
  rw [hfeq, hr0, add_zero]

end

end AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision
