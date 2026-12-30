import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.FixedFields

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

theorem kummerClassLemmaOfStable_thm : kummerClassLemmaOfStable.{u} := by
  intro p _ CC _ _ _ _ _ S hSt ε r κ D P f rf κf hK hD hf hP hDf γ hγ
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hε : isCompatibleRootsOfUnity p ε := hK.1
  have hf' : ∀ k, f k ≠ 0 ∧ isCompatiblePowRoots p (f k) (rf k) ∧ isKummerMap S.FF ε (rf k) (κf k) :=
    fun k => ⟨(hf k).2.1, (hf k).2.2.1, (hf k).2.2.2⟩
  have hmul := kummer_limit_map_mul S hε hf' hP
  by_contra hPγ
  have hPγeq : P γ = (PadicInt.unitCoeff hPγ : ℤ_[p]) * (p : ℤ_[p]) ^ (P γ).valuation :=
    PadicInt.unitCoeff_spec hPγ
  generalize (P γ).valuation = a at hPγeq
  generalize PadicInt.unitCoeff hPγ = U at hPγeq
  have hrne : ∀ k n, rf k n ≠ 0 := fun k n => isCompatiblePowRoots_ne_zero (hf k).2.2.1 (hf k).2.1 n
  have hQρ : ∀ n (σ : isometricAutFixing S.FF), σ.1 (rf (a + n) (a + n)) = rf (a + n) (a + n) ↔
      (p : ℤ_[p]) ^ (a + n) ∣ P σ := by
    intro n σ
    rw [fixes_root_iff_pow_dvd_kummer hε (hf (a + n)).2.2.2 (hrne (a + n)) σ (a + n), ← zmod_zero_iff,
      ← zmod_zero_iff, hP]
  have hρE : ∀ n, rf (a + n) (a + n) ∈ fixedFieldOfPowDvd S P a n :=
    fun n => (mem_fixedFieldOfPowDvd S P a n _).2 fun σ hσ => (hQρ n σ).2 hσ
  have hFFE : ∀ n, S.FF ≤ fixedFieldOfPowDvd S P a n := fun n => FF_le_fixedFieldOfPredicate S _
  have hEcl : ∀ n, IsClosed (fixedFieldOfPowDvd S P a n : Set CC) := fun n => fixedFieldOfPredicate_closed S _
  have hmono : ∀ n, fixedFieldOfPowDvd S P a n ≤ fixedFieldOfPowDvd S P a (n + 1) := by
    intro n x hx
    refine (mem_fixedFieldOfPowDvd S P a (n + 1) x).2 fun σ hσ => (mem_fixedFieldOfPowDvd S P a n x).1 hx σ ?_
    exact (pow_dvd_pow (p : ℤ_[p]) (by omega)).trans hσ
  have hmono' : Monotone (fixedFieldOfPowDvd S P a) := monotone_nat_of_le_succ hmono
  have tower : isCyclicPTower p (fixedFieldOfPowDvd S P a) γ.1 := by
    refine ⟨fun x => isometricAutFixing_norm γ x, hmono, ?_, ?_, ?_⟩
    · intro n x hx
      refine (mem_fixedFieldOfPowDvd S P a n _).2 fun σ hσ => ?_
      have h1 : (p : ℤ_[p]) ^ (a + n) ∣ P (γ⁻¹ * σ * γ) := by
        rw [hmul, hmul, map_inv_eq_neg_of_map_mul_eq_add₂ hmul]
        have : -P γ + P σ + P γ = P σ := by ring
        rw [this]
        exact hσ
      have h2 := (mem_fixedFieldOfPowDvd S P a n x).1 hx _ h1
      have h3 : γ⁻¹.1 (γ.1 x) = x := by
        rw [← isometricAutFixing_mul_apply, inv_mul_cancel]
        rfl
      have h4 : σ = γ * (γ⁻¹ * σ * γ) * γ⁻¹ := by group
      calc σ.1 (γ.1 x) = (γ * (γ⁻¹ * σ * γ) * γ⁻¹).1 (γ.1 x) := by rw [← h4]
        _ = γ.1 ((γ⁻¹ * σ * γ).1 (γ⁻¹.1 (γ.1 x))) := rfl
        _ = γ.1 x := by rw [h3, h2]
    · intro n x hx
      have hq : (p : ℤ_[p]) ^ (a + n) ∣ P (γ ^ (p ^ n)) := by
        rw [map_pow_eq_natCast_mul_of_map_mul_eq_add hmul, hPγeq]
        push_cast
        exact ⟨(U : ℤ_[p]), by ring⟩
      have := (mem_fixedFieldOfPowDvd S P a n x).1 hx _ hq
      rw [isometricAutFixing_coe_pow_apply] at this
      exact this
    · intro n x hx hfix
      refine (mem_fixedFieldOfPowDvd S P a n _).2 fun σ hσ => ?_
      obtain ⟨t, ht⟩ := hσ
      have happr := PadicInt.appr_spec 1 (t * ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
      generalize PadicInt.appr (t * ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) 1 = t' at happr
      rw [Ideal.mem_span_singleton] at happr
      obtain ⟨c, hc⟩ := happr
      have hQh : (p : ℤ_[p]) ^ (a + (n + 1)) ∣ P (σ * (γ ^ (p ^ n * t'))⁻¹) := by
        rw [hmul, map_inv_eq_neg_of_map_mul_eq_add₂ hmul, map_pow_eq_natCast_mul_of_map_mul_eq_add hmul, hPγeq, ht]
        refine ⟨c * U, ?_⟩
        have hUU : (U : ℤ_[p]) * ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := U.mul_inv
        have ht' : (t' : ℤ_[p]) = t * ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - (p : ℤ_[p]) ^ 1 * c := by
          rw [← hc]; ring
        push_cast
        rw [ht']
        linear_combination (-(p : ℤ_[p]) ^ (a + n) * t) * hUU
      have hσeq : σ = σ * (γ ^ (p ^ n * t'))⁻¹ * γ ^ (p ^ n * t') := by group
      have hγx : (γ ^ (p ^ n * t')).1 x = x := by
        rw [pow_mul]
        exact isometricAutFixing_pow_apply_of_fixed _ x (by rw [isometricAutFixing_coe_pow_apply]; exact hfix) t'
      rw [hσeq, isometricAutFixing_mul_apply, hγx]
      exact (mem_fixedFieldOfPowDvd S P a (n + 1) x).1 hx _ hQh
  have stable : isStableTower (fixedFieldOfPowDvd S P a) := by
    intro n
    have hFFK : S.FF ≤ (Subfield.closure ((S.FF : Set CC) ∪
        ({rf (a + n) (a + n)} : Set CC))).topologicalClosure :=
      fun x hx => Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx))
    have hρK : rf (a + n) (a + n) ∈ (Subfield.closure ((S.FF : Set CC) ∪
        ({rf (a + n) (a + n)} : Set CC))).topologicalClosure :=
      Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr rfl))
    have hEK : (fixedFieldOfPowDvd S P a n : Set CC) ⊆ closure (Subfield.closure ((S.FF : Set CC) ∪
        (({rf (a + n) (a + n)} : Finset CC) : Set CC)) : Set CC) := by
      intro x hx
      obtain ⟨y, hyK, hy⟩ := ax_lemma_of_dense_algebraic _ (Subfield.isClosed_topologicalClosure _) S.norm_p
        (dense_isAlgebraic_of_gaussField_le S _ hFFK) x 0 (by
          intro σ hσn hσK
          have hq := (hQρ n ⟨σ, hσn, fun c hc => hσK c (hFFK hc)⟩).1 (hσK _ hρK)
          have h2 : σ x = x := (mem_fixedFieldOfPowDvd S P a n x).1 hx _ hq
          rw [h2, sub_self, norm_zero])
      rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hy
      rw [Finset.coe_singleton, hy]
      exact hyK
    obtain ⟨m, b, hb, hx⟩ := hSt (fixedFieldOfPowDvd S P a 0) (fixedFieldOfPowDvd S P a n) {rf (a + n) (a + n)}
      (hFFE 0) (hmono' (Nat.zero_le n)) (by
        intro s hs
        rw [Finset.mem_singleton] at hs
        subst hs
        exact isAlgebraicOverSubfield_compatiblePowRoots (hf (a + n)).1 (hf (a + n)).2.2.1 (a + n)) hEK
    exact ⟨m, b, hb, hx⟩
  have inert : actsTriviallyOnResidueFields (fixedFieldOfPowDvd S P a) γ.1 := fun n x _ hx => hγ x hx
  have key : ∀ n, 2 ≤ n → ∃ x ∈ fixedFieldOfPowDvd S P a n, ∃ w : CC, ‖w‖ ≤ 1 ∧
      γ.1 x - x = (p : CC) ^ a + (p : CC) ^ (a + n - 2) * w := by
    intro n hn
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-((a + n : ℕ) : ℝ)) := Real.rpow_pos_of_pos hp0 _
    have hev : ∀ᶠ k in Filter.atTop,
        (∀ j, ‖D j (f k) / f k‖ ≤ (p : ℝ) ^ (-((a + n : ℕ) : ℝ))) ∧ a + n ≤ k := by
      refine (Filter.eventually_all.2 fun j => ?_).and (Filter.eventually_ge_atTop (a + n))
      have := (hDf j).eventually (Metric.closedBall_mem_nhds (0 : CC) hpos)
      filter_upwards [this] with k hk
      simpa [Metric.mem_closedBall, dist_zero_right] using hk
    obtain ⟨k, hkD, hmk⟩ := hev.exists
    obtain ⟨uu, huu⟩ := kummerLogDerivApprox_thm p CC S ε r κ D (f k) (rf k) (κf k) hK hD (hf k).1
      (hf k).2.1 (hf k).2.2.1 (hf k).2.2.2 k
    have hkm : (p : ℝ) ^ (-(k : ℝ)) ≤ (p : ℝ) ^ (-((a + n : ℕ) : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hp1.le
      have : ((a + n : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      linarith
    have hclose : ∀ σ : isometricAutFixing S.FF,
        ‖S.zp (P σ) - (σ.1 uu - uu)‖ ≤ (p : ℝ) ^ (-((a + n : ℕ) : ℝ)) := by
      intro σ
      have e1 : S.zp (P σ) - (σ.1 uu - uu) = (S.zp (P σ) - S.zp (κf k σ)) +
          ((S.zp (κf k σ) - ∑ i, (D i (f k) / f k) * S.zp (κ i σ) - (σ.1 uu - uu)) +
            ∑ i, (D i (f k) / f k) * S.zp (κ i σ)) := by ring
      rw [e1]
      refine norm_add_le_of_le_of_le_ultrametric ?_ (norm_add_le_of_le_of_le_ultrametric ((huu σ).trans hkm) ?_)
      · obtain ⟨t, ht⟩ := (toZModPow_eq_iff_pow_dvd_sub₃ k _ _).1 (hP k σ)
        rw [← map_sub, ht, map_mul, map_pow, map_natCast]
        exact (norm_prime_pow_mul_le_rpow_neg S k (gaussFieldSetting_norm_zp_le_one S t)).trans hkm
      · refine norm_sum_le_of_forall_le_ultrametric₂ _ _ hpos.le ?_
        intro i _
        exact norm_mul_le_of_le_of_le_one₂ (hkD i) (gaussFieldSetting_norm_zp_le_one S _) hpos.le
    obtain ⟨xn, hxnE, hxn⟩ := ax_lemma_of_dense_algebraic (fixedFieldOfPowDvd S P a n) (hEcl n) S.norm_p
      (dense_isAlgebraic_of_gaussField_le S _ (hFFE n)) uu ((p : ℝ) ^ (-((a + n : ℕ) : ℝ))) (by
        intro σ hσn hσE
        have hq := (hQρ n ⟨σ, hσn, fun c hc => hσE c (hFFE n hc)⟩).1 (hσE _ (hρE n))
        obtain ⟨t, ht⟩ := hq
        have h1 := hclose ⟨σ, hσn, fun c hc => hσE c (hFFE n hc)⟩
        rw [ht, map_mul, map_pow, map_natCast] at h1
        have e2 : σ uu - uu = (p : CC) ^ (a + n) * S.zp t -
            ((p : CC) ^ (a + n) * S.zp t - (σ uu - uu)) := by ring
        rw [e2]
        exact norm_sub_le_of_le_of_le_ultrametric (norm_prime_pow_mul_le_rpow_neg S _ (gaussFieldSetting_norm_zp_le_one S t)) h1)
    have hc1 : ‖S.zp (U : ℤ_[p])‖ = 1 := by
      have h1 : S.zp (U : ℤ_[p]) * S.zp ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
        rw [← map_mul, U.mul_inv, map_one]
      have a1 := gaussFieldSetting_norm_zp_le_one S (U : ℤ_[p])
      have a2 := gaussFieldSetting_norm_zp_le_one S ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
      have h2 := congrArg norm h1
      rw [norm_mul, norm_one] at h2
      refine le_antisymm a1 ?_
      nlinarith [norm_nonneg (S.zp (U : ℤ_[p])), norm_nonneg (S.zp ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))]
    have hc0 : S.zp (U : ℤ_[p]) ≠ 0 := by
      rw [← norm_ne_zero_iff, hc1]
      exact one_ne_zero
    have hcE : S.zp (U : ℤ_[p]) ∈ fixedFieldOfPowDvd S P a n :=
      (mem_fixedFieldOfPowDvd S P a n _).2 fun σ _ => isometricAutFixing_apply_zp S σ _
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have hj : a + (j + 2) - 2 = a + j := by omega
    rw [hj]
    have hpn : (p : CC) ^ (a + j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    have hbound : (p : ℝ) ^ 2 * (p : ℝ) ^ (-((a + (j + 2) : ℕ) : ℝ)) =
        (p : ℝ) ^ (-((a + j : ℕ) : ℝ)) := by
      rw [Real.rpow_neg hp0.le, Real.rpow_neg hp0.le, Real.rpow_natCast, Real.rpow_natCast,
        show a + (j + 2) = (a + j) + 2 by ring, pow_add]
      field_simp
    have hR : ‖γ.1 xn - xn - (p : CC) ^ a * S.zp (U : ℤ_[p])‖ ≤
        (p : ℝ) ^ (-((a + j : ℕ) : ℝ)) := by
      rw [← hbound]
      have e3 : γ.1 xn - xn - (p : CC) ^ a * S.zp (U : ℤ_[p]) =
          -(S.zp (P γ) - (γ.1 uu - uu)) - (γ.1 (uu - xn) - (uu - xn)) := by
        rw [hPγeq, map_mul, map_pow, map_natCast, map_sub]
        ring
      rw [e3]
      refine norm_sub_le_of_le_of_le_ultrametric (norm_neg_le_of_norm_le ((hclose γ).trans ?_)) ?_
      · exact le_mul_of_one_le_left hpos.le (one_le_pow₀ hp1.le)
      · exact norm_sub_le_of_le_of_le_ultrametric (by rw [isometricAutFixing_norm]; exact hxn) hxn
    refine ⟨(S.zp (U : ℤ_[p]))⁻¹ * xn, (fixedFieldOfPowDvd S P a (j + 2)).mul_mem
      ((fixedFieldOfPowDvd S P a (j + 2)).inv_mem hcE) hxnE,
      (S.zp (U : ℤ_[p]))⁻¹ * (γ.1 xn - xn - (p : CC) ^ a * S.zp (U : ℤ_[p])) / (p : CC) ^ (a + j),
      ?_, ?_⟩
    · rw [norm_div, norm_mul, norm_inv, hc1, inv_one, one_mul, gaussFieldSetting_norm_prime_pow S,
        div_le_one (Real.rpow_pos_of_pos hp0 _)]
      exact hR
    · have hγc : γ.1 (S.zp (U : ℤ_[p])) = S.zp (U : ℤ_[p]) := isometricAutFixing_apply_zp S γ _
      rw [map_mul, map_inv₀, hγc]
      field_simp
      ring
  exact stableInertCyclicTowerContradiction_holds CC p hp S.norm_p (fixedFieldOfPowDvd S P a) γ.1 tower stable inert a key

end AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

end
