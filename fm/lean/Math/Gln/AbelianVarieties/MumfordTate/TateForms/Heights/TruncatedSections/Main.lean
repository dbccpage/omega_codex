import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism
import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.Basic
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.RegularFunctionSize
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PolynomialLength
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.TaylorSum
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.TruncatedEvaluation
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
set_option maxHeartbeats 1600000 in
theorem truncatedSections_of_series_properties (a : S.PolynomialPresentation) (b : S.TruncatedSeriesSplitting) (c : S.AlgStmt) (e : S.TruncatedSeriesRecursion) (f : S.SpanStmt) (h : S.TruncatedSeriesHeightBound) : S.TruncatedSeriesAuxProperty := by
  intro K₀ n g l _ Φ K hfam hle hfin he p k _ io Δ d B
  have hs : Std Φ K l := ⟨hfam, hle, hfin⟩
  obtain ⟨Ch, hCh, hcK⟩ := exists_coeff_series_bound_and_mem h hfam hle hfin he Δ
  obtain ⟨c0, bb, hc0, hval⟩ := exists_value_eq_sum_padicClosureField_coeff hs f Δ hcK
  obtain ⟨m₀, C₀, wR, hRec⟩ := e K₀ n g l Φ K hfam hle hfin he k
  choose Qf hQf using hRec
  obtain ⟨hz, hK, ⟨hg, hn, ⟨hxk, -⟩, htr⟩, htx⟩ := Δ.pt
  let ι := Fin (2 * k) → Fin (g + g)
  let Γ := Fin n ⊕ Fin m₀ ⊕ Fin (Module.finrank (Φ.Kx io K Δ.z Δ.x) Δ.U) × ι
  let G : Γ → RegK Φ K := Sum.elim (fun i => ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩) (Sum.elim wR fun it => bb it.1 it.2)
  let gc : Γ → ℂ_[p] := fun γ => Δ.φ (G γ)
  have hgx : ∀ j, gc (.inl j) = Δ.x j := fun j => map_coordinate_eq_padic_point hs Δ j
  have hx0 : Δ.x Δ.i₀ ∈ Φ.Kx io K Δ.z Δ.x :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Or.inr ⟨Δ.i₀, rfl⟩))
  have hAlg := fun γ => c ℂ_[p] (Φ.Kx io K Δ.z Δ.x) (Δ.x Δ.i₀) (gc γ) htr hx0 (map_mem_padicClosureField_and_norm_le_one hs Δ (G γ)).2.2 htx
  choose P hP using hAlg
  have hP0 : ∀ γ, bivariateEval₂ (P γ) (Δ.x Δ.i₀) (gc γ) = 0 := fun γ => (hP γ).1
  have hP1 : ∀ γ, bivariateEval₂ (P γ).derivative (Δ.x Δ.i₀) (gc γ) ≠ 0 := fun γ => (hP γ).2
  let g' : Γ → ℂ_[p] := fun γ => (bivariateEval₂ (P γ).derivative (Δ.x Δ.i₀) (gc γ))⁻¹
  let Dg : Γ → RegK Φ K := fun γ => bivariateEval₂ (P γ).derivative (G (.inl Δ.i₀)) (G γ)
  have hDg : ∀ γ, Δ.φ (Dg γ) = bivariateEval₂ (P γ).derivative (Δ.x Δ.i₀) (gc γ) := fun γ => by
    rw [map_bivariateEval]; exact congrArg (fun t => bivariateEval₂ (P γ).derivative t (gc γ)) (hgx Δ.i₀)
  have hkx : ∀ i, Δ.x i ∈ padicClosureField p io K := hxk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.Prime.one_lt Fact.out)
  choose sG hsG using fun γ => exists_hasUniformTowerSize hs (G γ)
  choose sD hsD using fun γ => exists_hasUniformTowerSize hs (Dg γ)
  choose cg hcg using fun γ => pow_unbounded_of_one_lt ‖g' γ‖ hp1
  have hPolynomialPresentation := a d B Γ (Fin n) Unit P (fun i => .inl i)
  obtain ⟨Csp, hSp⟩ := b d (Fin n ⊕ Ax Γ (Fin n) B) (.inl Δ.i₀)
  obtain ⟨SG, hSG⟩ : ∃ x, x = ∑ γ, sG γ := ⟨_, rfl⟩
  obtain ⟨SD, hSD⟩ : ∃ x, x = ∑ γ, sD γ := ⟨_, rfl⟩
  obtain ⟨CG, hCG⟩ : ∃ x, x = ∑ γ, cg γ := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ x, x = 2 * n + Fintype.card ι + 2 + C₀ * (m₀ + 1) + C₀ + 1 := ⟨_, rfl⟩
  obtain ⟨CR, hCR⟩ : ∃ x, x = 2 + SD + SG + CG := ⟨_, rfl⟩
  have hSGle : ∀ γ, sG γ ≤ SG := fun γ => by rw [hSG]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ γ)
  have hCGle : ∀ γ, cg γ ≤ CG := fun γ => by rw [hCG]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ γ)
  have h2Cf : 2 ≤ Cf := by rw [hCf]; exact le_trans (by omega) (Nat.le_add_right _ _)
  let eax := Fintype.equivFin (Ax Γ (Fin n) B)
  refine ⟨Fintype.card (Ax Γ (Fin n) B), Cf + CR, fun a => c0 a.2 * Δ.x Δ.i₀ ^ (a.1 : ℕ),
    fun a => mul_mem (hc0 a.2) (pow_mem (hkx _) _), ?_⟩
  filter_upwards [hPolynomialPresentation, Filter.eventually_ge_atTop (2 * Csp + 1)] with κ hκP hκ
  intro M hM
  obtain ⟨t, ht⟩ : ∃ x, x = κ ^ B := ⟨_, rfl⟩
  rw [← ht]
  have ht1 : 1 ≤ t := by rw [ht]; exact Nat.one_le_pow _ _ (by omega)
  have hE : (Cf + CR) * ((M + 1) * Nat.log 2 (M + 2)) ≤ t := by rw [← mul_assoc, ht]; exact hM
  have hEf : Cf * ((M + 1) * Nat.log 2 (M + 2)) ≤ t := le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hE
  have hfact : M.factorial ≤ 2 ^ t := (factorial_le_two_pow_succ_mul_log M).trans
    (Nat.pow_le_pow_right (by norm_num) (le_trans (Nat.mul_le_mul_right _ h2Cf) hEf))
  have hB : ∀ x, x ≤ t + SD + SG * t + t + CG * t → x ≤ (Cf + CR) * t := fun x hx => by
    have e1 : (Cf + CR) * t = Cf * t + 2 * t + SD * t + SG * t + CG * t := by rw [hCR]; ring
    have h1 : SD ≤ SD * t := Nat.le_mul_of_pos_right _ ht1
    have h2 : 0 ≤ Cf * t := Nat.zero_le _
    rw [e1]; linarith
  let ui : ℂ_[p] := ((M.factorial : ℕ) : ℂ_[p])⁻¹
  have hM0 : ((M.factorial : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero M)
  have hui1 : ui * (M.factorial : ℂ_[p]) = 1 := inv_mul_cancel₀ hM0
  obtain ⟨u0, hyp497⟩ : ∃ u : RegK Φ K, u = (M.factorial : RegK Φ K) * ∏ γ, Dg γ := ⟨_, rfl⟩
  have hφu0 : Δ.φ u0 = (M.factorial : ℂ_[p]) * ∏ γ, bivariateEval₂ (P γ).derivative (Δ.x Δ.i₀) (gc γ) := by
    rw [hyp497]; simp only [map_mul, map_natCast, map_prod, hDg]
  have hu0 : Δ.φ u0 ≠ 0 := by rw [hφu0]; exact mul_ne_zero hM0 (Finset.prod_ne_zero_iff.2 fun γ _ => hP1 γ)
  have hsu0 : hasUniformTowerSize Φ K (t + SD) u0 := by
    rw [hyp497]; exact hasUniformTowerSize_mul hs (hasUniformTowerSize_natCast hs hfact) (by rw [hSD]; exact hasUniformTowerSize_prod hs _ _ _ fun γ _ => hsD γ)
  let w : Fin (Fintype.card (Ax Γ (Fin n) B)) → MvPolynomial (Fin n) ℂ_[p] :=
    fun a => cen κ (fun γ => C (gc γ)) (fun γ => C (g' γ)) (C ui) X (eax.symm a)
  have hpC : (1 : ℝ) ≤ (p : ℝ) ^ ((Cf + CR) * t) := one_le_pow₀ hp1.le
  have hSAm : ∀ {x : ℕ} {f : RegK Φ K}, hasUniformTowerSize Φ K x f → x ≤ t + SD + SG * t + t + CG * t →
      hasUniformTowerSize Φ K ((Cf + CR) * t) f := fun hf hx => hasUniformTowerSize_mono hs hf (hB _ hx)
  refine ⟨w, ?_, fun s => ?_⟩
  · refine rat_of_coeff_hasUniformTowerSize io Δ.φ _ w u0 hu0 (hSAm hsu0 (by omega)) fun a β => ?_
    have h2n : ‖(2 : ℂ_[p])‖ ≤ 1 := by simpa using IsUltrametricDist.norm_intCast_le_one ℂ_[p] 2
    have hk : ∀ b : Fin B, κ ^ (b.1 + 1) ≤ t := fun b => by rw [ht]; exact Nat.pow_le_pow_right (by omega) b.2
    have hevk : ∀ γ, bivariateEval₂ (P γ).derivative (Δ.x Δ.i₀) (gc γ) ∈ padicClosureField p io K :=
      fun γ => by rw [← hDg]; exact (map_mem_padicClosureField_and_norm_le_one hs Δ (Dg γ)).1
    have hgk' : ∀ γ, g' γ ∈ padicClosureField p io K := fun γ => inv_mem (hevk γ)
    have huk : ui ∈ padicClosureField p io K := inv_mem (natCast_mem _ _)
    have h2k : (2 : ℂ_[p]) ∈ padicClosureField p io K := by simpa using natCast_mem (padicClosureField p io K) 2
    have hφu0' : Δ.φ u0 = (M.factorial : ℂ_[p]) * Δ.φ (∏ γ, Dg γ) := by rw [hyp497, map_mul, map_natCast]
    refine cen_coeff_induction (fun c => c ∈ closure (io '' K) ∧ ‖c‖ ≤ (p : ℝ) ^ ((Cf + CR) * t) ∧
        ∃ f, Δ.φ u0 * c = Δ.φ f ∧ hasUniformTowerSize Φ K ((Cf + CR) * t) f)
      ⟨zero_mem (padicClosureField p io K), by rw [norm_zero]; positivity, 0, by simp, hasUniformTowerSize_zero hs _⟩
      ⟨one_mem (padicClosureField p io K), by rw [norm_one]; exact hpC, u0, mul_one _, hSAm hsu0 (by omega)⟩
      κ gc g' ui (fun γ => ?_) (fun γ => ?_) ?_ (fun b => ?_) (fun γ b => ?_) (eax.symm a) β
    · exact ⟨(map_mem_padicClosureField_and_norm_le_one hs Δ (G γ)).1, (map_mem_padicClosureField_and_norm_le_one hs Δ (G γ)).2.1.trans hpC, u0 * G γ, (map_mul _ _ _).symm,
        hSAm (hasUniformTowerSize_mul hs hsu0 (hsG γ)) (by have := hSGle γ; have := Nat.le_mul_of_pos_right SG ht1; omega)⟩
    · obtain ⟨f1, hf1, hsf1⟩ := exists_hasUniformTowerSize_prod_mul_inv hs Δ.φ Dg sD hsD (fun γ => by rw [hDg]; exact hP1 γ) γ
      refine ⟨hgk' γ, (hcg γ).le.trans (pow_le_pow_right₀ hp1.le
          (hB _ (by have := hCGle γ; have := Nat.le_mul_of_pos_right CG ht1; omega))),
        (M.factorial : RegK Φ K) * f1, ?_,
        hSAm (hasUniformTowerSize_mul hs (hasUniformTowerSize_natCast hs hfact) (show hasUniformTowerSize Φ K SD f1 by rw [hSD]; exact hsf1)) (by omega)⟩
      show Δ.φ u0 * (bivariateEval₂ (P γ).derivative (Δ.x Δ.i₀) (gc γ))⁻¹ = Δ.φ ((M.factorial : RegK Φ K) * f1)
      rw [← hDg γ, hφu0', mul_assoc, hf1, map_mul, map_natCast]
    · refine ⟨huk, (padicComplex_norm_inv_natCast_le (Nat.factorial_ne_zero M)).trans ?_, ∏ γ, Dg γ, ?_,
        hSAm (show hasUniformTowerSize Φ K SD (∏ γ, Dg γ) by rw [hSD]; exact hasUniformTowerSize_prod hs _ _ _ fun γ _ => hsD γ) (by omega)⟩
      · calc ((M.factorial : ℕ) : ℝ) ≤ 2 ^ t := by exact_mod_cast hfact
          _ ≤ (p : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (Nat.Prime.two_le Fact.out)) _
          _ ≤ _ := pow_le_pow_right₀ hp1.le (hB _ (by omega))
      · rw [hφu0', mul_comm, ← mul_assoc, hui1, one_mul]
    · refine ⟨pow_mem h2k _, by rw [norm_pow]; exact (pow_le_one₀ (norm_nonneg _) h2n).trans hpC,
        u0 * ((2 ^ κ ^ (b.1 + 1) : ℕ) : RegK Φ K), by rw [map_mul, map_natCast]; push_cast; try ring,
        hSAm (hasUniformTowerSize_mul hs hsu0 (hasUniformTowerSize_natCast hs le_rfl)) (by have := hk b; omega)⟩
    · exact ⟨pow_mem (map_mem_padicClosureField_and_norm_le_one hs Δ (G γ)).1 _,
        by rw [norm_pow]; exact (pow_le_one₀ (norm_nonneg _) (map_mem_padicClosureField_and_norm_le_one hs Δ (G γ)).2.1).trans hpC,
        u0 * G γ ^ κ ^ (b.1 + 1), by rw [map_mul, map_pow],
        hSAm (hasUniformTowerSize_mul hs hsu0 (hasUniformTowerSize_pow hs (hsG γ) _))
          (by have := Nat.mul_le_mul (hk b) (hSGle γ); rw [Nat.mul_comm t SG] at this; omega)⟩
  · let Q : (Fin n →₀ ℕ) → ι → MvPolynomial (Fin m₀) ℤ := fun β => Qf β s
    have hQlow : ∀ β ∈ exponentsDegreeLt n M, ∀ t', Low (C₀ * ((M + 1) * Nat.log 2 (M + 2))) (Q β t') := fun β hβ t' =>
      low_of_le₂ ((hQf β s).1 t') (by
        have := mem_exponentsDegreeLt.1 hβ
        calc C₀ * (β.degree + 1) * Nat.log 2 (β.degree + 2) = C₀ * ((β.degree + 1) * Nat.log 2 (β.degree + 2)) :=
              mul_assoc _ _ _
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.log_mono_right (by omega))))
    have hFlow : ∀ i : Fin (Module.finrank (Φ.Kx io K Δ.z Δ.x) Δ.U), Low t (sectionPolynomial M Q i) := fun i =>
      low_of_le₂ (low_sectionPolynomial M C₀ Q i hQlow) (by have := hEf; rw [hCf] at this; exact this)
    have hLowerBlockUnipotentMaximalIdeal : Low t (C (M.factorial : ℤ) : MvPolynomial Γ ℤ) := ⟨by rw [totalDegree_C]; exact Nat.zero_le _, fun μ => by
      rw [coeff_C]; split_ifs
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hfact
      · rw [abs_zero]; positivity⟩
    choose Fp hFpl hFp using fun i => hκP (C (M.factorial : ℤ)) (sectionPolynomial M Q i) (by rw [← ht]; exact hLowerBlockUnipotentMaximalIdeal) (by rw [← ht]; exact hFlow i)
    choose Sp hSpl hSpe using fun i => hSp (κ ^ 4) (Fp i) (hFpl i)
    have hκ5 : Csp * (κ ^ 4 + 1) ≤ κ ^ 5 := by
      have h4 : 1 ≤ κ ^ 4 := Nat.one_le_pow _ _ (by omega)
      have h5 : Csp ≤ Csp * κ ^ 4 := Nat.le_mul_of_pos_right _ h4
      have e5 : κ ^ 5 = κ * κ ^ 4 := by ring
      have h6 : (2 * Csp + 1) * κ ^ 4 ≤ κ * κ ^ 4 := Nat.mul_le_mul_right _ hκ
      have e6 : (2 * Csp + 1) * κ ^ 4 = Csp * κ ^ 4 + Csp * κ ^ 4 + κ ^ 4 := by ring
      have e7 : Csp * (κ ^ 4 + 1) = Csp * κ ^ 4 + Csp := by ring
      omega
    refine ⟨fun a => rename (Sum.map id eax) (Sp a.2 a.1), truncatedSectionSeries c0 ui gc M Q,
      fun a => low_rename_equiv (Equiv.sumCongr (Equiv.refl _) eax) (low_of_le₂ (hSpl a.2 a.1) hκ5), ?_,
      fun β hβ => ?_⟩
    · refine sectionPolynomial_truncated_eval eax Δ.x Δ.i₀ c0 ui gc M Q w Fp Sp (fun i A _ _ 𝔪 ξ o ho => ?_)
        (fun i A _ 𝔪 t' xv hx => hSpe i A 𝔪 t' xv hx)
      have := hFp i A 𝔪 (fun _ => algebraMap ℂ_[p] A (Δ.x Δ.i₀)) (fun γ => algebraMap ℂ_[p] A (gc γ))
        (fun γ => algebraMap ℂ_[p] A (g' γ)) (algebraMap ℂ_[p] A ui) ξ o (fun γ => ⟨?_, ?_⟩) ?_ (fun a => ?_)
      · simpa only [hgx] using this
      · change bivariateEval₂ (P γ) _ _ = 0
        rw [← map_bivariateEval, hP0, map_zero]
      · change algebraMap ℂ_[p] A (g' γ) * bivariateEval₂ (P γ).derivative _ _ = 1
        rw [← map_bivariateEval, ← map_mul, inv_mul_cancel₀ (hP1 γ), map_one]
      · rw [aeval_C, eq_intCast, Int.cast_natCast, ← map_natCast (algebraMap ℂ_[p] A), ← map_mul, hui1, map_one]
      · have h1 := ho a
        have e1 : w (eax a) = cen κ (fun γ => C (gc γ)) (fun γ => C (g' γ)) (C ui) X a := by
          simp only [w, Equiv.symm_apply_apply]
        rw [e1, aeval_cen_eq_cen_algebraMap] at h1; exact h1
    · have hdvd : (∏ j, (β j).factorial) ∣ M.factorial :=
        (Nat.prod_factorial_dvd_factorial_sum Finset.univ β).trans
          (Nat.factorial_dvd_factorial (by rw [← Finsupp.degree_eq_sum]; omega))
      have hb0 : ((∏ j, (β j).factorial : ℕ) : ℂ_[p]) ≠ 0 := by
        exact_mod_cast Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _
      have hui' : ui * ((M.factorial / ∏ j, (β j).factorial : ℕ) : ℂ_[p]) = ((∏ j, (β j).factorial : ℕ) : ℂ_[p])⁻¹ := by
        show ((M.factorial : ℂ_[p]))⁻¹ * _ = _
        rw [Nat.cast_div hdvd hb0]; field_simp
      rw [coeff_truncated_eq_sum_factorial_div c0 ui gc M Q hβ, tsum_taylor_eq_inv_factorial_mul_sum hs Δ Ch hCh wR β s (Qf β s) ((hQf β s).2 Δ.v)]
      simp only [gc, G, Q, Sum.elim_inl, Sum.elim_inr, hval, ringHom_aeval_int_comm₂, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← hui']; ring
end MumfordTateTateForms.LU.S
