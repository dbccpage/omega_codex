import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.TateBoundFixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.UnitPartRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.FactorialNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.InvariantComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.GaussNormSpecialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionRingMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem beta_big (S : W4Base p Cp G) (hB : admissibleBase S) {a : padicRationalSpace p S.h} (ha : a ∉ S.T) :
    expConvergenceRadius p < ‖S.vr * S.be a‖ := by
  have h1 : expConvergenceRadius p ≤ S.gnorm a := not_lt.mp ha
  have h2 : S.gnorm a ≠ expConvergenceRadius p := hB.hnorm.ne_expConvergenceRadius a
  have h3 : S.gnorm a ≤ ‖S.vr * S.be a‖ := by
    show (⨆ i, S.rad i * ‖S.lin a i‖) ≤ _
    refine ciSup_le fun i => ?_
    induction i using Fin.cases with
    | zero => show S.rad 0 * ‖S.lin a 0‖ ≤ _; simp [W4Base.rad, W4Base.lin]
    | succ l =>
      show S.rad l.succ * ‖S.lin a l.succ‖ ≤ _
      simp only [W4Base.rad, W4Base.lin, Fin.cons_succ, norm_mul]
      exact hB.s_dominant a l
  exact lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm h2)) h3

theorem expSeriesOneVar_eq (b : Cp) : expOneVarSeries b = expSeriesOneVar b := rfl

theorem exists_coboundaryBound_of_not_mem (S : W4Base p Cp G) (hB : admissibleBase S) (hTBi : tateBoundCyclotomicPow S)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (a : padicRationalSpace p S.h) (ha : a ∉ S.T) :
    ∃ c : ℝ, coboundaryBound S H a c := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨hFc, hF'F, -, -⟩ := fixedFieldClosedFinite_thm S H hH
  set β := S.vr * S.be a with hβdef
  have hβbig := beta_big S hB ha
  obtain ⟨N, hN1, hNbig⟩ := expSeriesOneVar_big S hβbig
  set Lb := max 1 (‖β‖ / expConvergenceRadius p) with hLbdef
  have hLb1 : 1 ≤ Lb := le_max_left _ _
  have hLb : ∀ b : ℕ, ‖β ^ b / (b.factorial : Cp)‖ ≤ Lb ^ b := fun b =>
    (norm_pow_div_factorial_le₂ S β b).trans
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (expConvergenceRadius_pos₂ p).le) (le_max_right _ _) b)
  obtain ⟨M, hM⟩ := T_exists S a
  obtain ⟨kρ, hkρ⟩ := act_sub_self_mem_T S hB.hnorm
  have hex : ∀ j : ℕ, ∃ c : ℝ, tateBoundOnField S (S.fix H) H (j + 1) c := fun j =>
    exists_tateBoundOnField_fix S hB hTBi H hH (j + 1) (by omega)
  choose cj hcj using hex
  set cmax := ∑ j ∈ Finset.range N, |cj j| with hcmax
  have hcle : ∀ j < N, cj j ≤ cmax := fun j hj => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |cj j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hj))
  set K := (p : ℝ) ^ (((M + kρ : ℕ) : ℝ) + cmax) with hK
  have hKpos : 0 < K := Real.rpow_pos_of_pos hp0 _
  have hLbpos : 0 < Lb := lt_of_lt_of_le one_pos hLb1
  set κ := 1 / (K * Lb ^ N * Lb ^ N) with hκ
  have hκpos : 0 < κ := by positivity
  set cR := max 0 (Real.logb p κ⁻¹) with hcR
  have hpcR1 : 1 ≤ (p : ℝ) ^ cR := Real.one_le_rpow hp1.le (le_max_left _ _)
  have hpcRκ : κ⁻¹ ≤ (p : ℝ) ^ cR := by
    calc κ⁻¹ = (p : ℝ) ^ (Real.logb p κ⁻¹) := (Real.rpow_logb hp0 hp1.ne' (inv_pos.mpr hκpos)).symm
      _ ≤ (p : ℝ) ^ cR := Real.rpow_le_rpow_of_exponent_le hp1.le (le_max_right _ _)
  refine ⟨cR, fun g hg k hk hk0 ε hε => ?_⟩
  have hkpos := gauss_pos_of_mem_OP₂ S hk hk0
  have hε0 : 0 ≤ ε := by
    have h0T : S.act 1 a - a ∈ S.T := by
      have h1a : S.act 1 a = a := by rw [map_one]; rfl
      rw [h1a, sub_self]
      show S.gnorm 0 < expConvergenceRadius p
      rw [gnorm_zero]; exact zero_lt_expConvergenceRadius
    have h1 := hε 1 H.one_mem h0T
    simp only [semilinearActPowerSeries_one₂] at h1
    have h2 : 0 ≤ S.gauss (g * S.expLin (S.lin (S.act 1 a - a)) * k - g * k) :=
      MvPowerSeries.gaussNorm_nonneg _ _ _ (fun x => norm_nonneg x)
    by_contra hneg; push Not at hneg
    have : ε * S.gauss k * S.gauss k < 0 := by
      have := mul_pos hkpos hkpos; nlinarith
    linarith
  have hgoal0 : 0 ≤ (p : ℝ) ^ cR * ε * S.gauss k :=
    mul_nonneg (mul_nonneg (by positivity) hε0) hkpos.le
  by_cases hg0 : g = 0
  · rw [hg0]
    have : S.gauss 0 = 0 := MvPowerSeries.gaussNorm_zero _ _ norm_zero
    rw [this]; exact hgoal0
  have hgpos := gauss_pos_of_mem_OP₂ S hg hg0
  by_cases norms_le_uniformBound : 1 ≤ ε * S.gauss k / S.gauss g
  · rw [le_div_iff₀ hgpos, one_mul] at norms_le_uniformBound
    calc S.gauss g ≤ ε * S.gauss k := norms_le_uniformBound
      _ = 1 * ε * S.gauss k := by ring
      _ ≤ (p : ℝ) ^ cR * ε * S.gauss k := by
        have := mul_nonneg hε0 hkpos.le
        nlinarith
  push Not at norms_le_uniformBound
  set ε' := ε * S.gauss k / S.gauss g with hε'
  obtain ⟨u0, hadm, hu⟩ := existsNormPreservingPoint_thm S _ hFc hF'F (g * k) (mul_mem hg hk) (mul_ne_zero hg0 hk0)
  obtain ⟨hbd, hexpOP, hEvF⟩ := specializationProps_thm S
  obtain ⟨hmemT, hmul, hle, hequiv, hexp⟩ := hEvF _ hFc hF'F u0 hadm
  have hg0T := (hmemT g hg).1
  have hk0T := (hmemT k hk).1
  have hleg := hle g hg
  have hlek := hle k hk
  have hprod : unitGaussNormOneVar (specializeSeries S u0 g) * unitGaussNormOneVar (specializeSeries S u0 k) = S.gauss g * S.gauss k := by
    rw [← gauss_mul_of_mem_OP₂ S hg hk, ← hu, (hmul g hg k hk).1]
    exact (polyradiusGaussNorm_mul (fun _ => one_pos) hg0T hk0T).symm
  have hn2 : 0 ≤ unitGaussNormOneVar (specializeSeries S u0 k) := polyradiusGaussNorm_nonneg _ _
  have hgg : unitGaussNormOneVar (specializeSeries S u0 g) = S.gauss g := by
    by_contra hne
    have hlt := lt_of_le_of_ne hleg hne
    have : unitGaussNormOneVar (specializeSeries S u0 g) * unitGaussNormOneVar (specializeSeries S u0 k) < S.gauss g * S.gauss k :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (by
        by_contra h0; push Not at h0
        have h00 : unitGaussNormOneVar (specializeSeries S u0 k) = 0 := le_antisymm h0 hn2
        rw [h00, mul_zero] at hprod; have := mul_pos hgpos hkpos; linarith))
        (mul_le_mul_of_nonneg_left hlek hgpos.le)
    linarith
  have hkk : unitGaussNormOneVar (specializeSeries S u0 k) = S.gauss k := by
    rw [hgg] at hprod
    exact mul_left_cancel₀ hgpos.ne' hprod
  set g0 := specializeSeries S u0 g with hyp405
  set k0 := specializeSeries S u0 k with hyp433
  have hyp408 : g0 ≠ 0 := by
    intro h; rw [h, unitGaussNormOneVar_zero] at hgg; linarith
  have hk0ne : k0 ≠ 0 := by
    intro h; rw [h, unitGaussNormOneVar_zero] at hkk; linarith
  have hβF : β ∈ S.fix H :=
    hF'F (mul_mem (S.C_le_F' (S.K'_le_C S.varrho_mem)) (be_mem_subfield S a))
  have hrel : ∀ σ ∈ H, S.act σ a - a ∈ S.T → ∀ j : ℕ,
      ‖S.ι (S.chi σ : ℤ_[p]) ^ j * σ • unitRatioExpCoeff g0 k0 β j - unitRatioExpCoeff g0 k0 β j‖ ≤ Lb ^ j * ε' := by
    intro σ hσ ht j
    set t := S.act σ a - a with htdef
    set lamσ : Cp := S.ι (S.chi σ : ℤ_[p]) with hlamσ
    set m := MulSemiringAction.toRingHom G Cp σ with hm
    have hlamσn : ‖lamσ‖ = 1 := iota_unit S (S.chi σ)
    have hmn : ∀ x, ‖m x‖ = ‖x‖ := fun x => S.isom σ x
    have hσg := semilinearActPowerSeries_mem_OP_fix S hσ hg
    have hσk := semilinearActPowerSeries_mem_OP_fix S hσ hk
    have hE : S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra (S.fix H) := mem_OP_of_subfield_le S hF'F (hexpOP t ht)
    obtain ⟨c, hc0, hc⟩ := hexp t ht
    set βs := S.vr * S.be t with hβs
    have hevσg : specializeSeries S u0 (S.semilinearActPowerSeries σ g) = twistedSeries lamσ m g0 := hequiv σ g hg
    have hevσk : specializeSeries S u0 (S.semilinearActPowerSeries σ k) = twistedSeries lamσ m k0 := hequiv σ k hk
    have hX : specializeSeries S u0 (S.semilinearActPowerSeries σ g * S.expLin (S.lin t) * k - g * S.semilinearActPowerSeries σ k) =
        twistedSeries lamσ m g0 * (MvPowerSeries.C c * expOneVarSeries βs) * k0 - g0 * twistedSeries lamσ m k0 := by
      rw [(hmul _ (mul_mem (mul_mem hσg hE) hk) _ (mul_mem hg hσk)).2,
        (hmul _ (mul_mem hσg hE) _ hk).1, (hmul _ hσg _ hE).1, (hmul _ hg _ hσk).1, hevσg, hevσk, hc]
    have hXmem : S.semilinearActPowerSeries σ g * S.expLin (S.lin t) * k - g * S.semilinearActPowerSeries σ k ∈ S.PolydiscTateAlgebra (S.fix H) :=
      sub_mem (mul_mem (mul_mem hσg hE) hk) (mul_mem hg hσk)
    have htwk := weierstrass_degree_of_coeff_norm_eq (twF_norm hlamσn hmn k0) hk0T
    have hexT : MvPowerSeries.C c * expOneVarSeries βs ∈ unitTateOneVar Cp := by rw [← hc]; exact (hmemT _ hE).1
    have hg1G1 : unitGaussNormOneVar (g0 * twistedSeries lamσ m k0) = S.gauss g * S.gauss k := by
      show polyradiusGaussNorm _ _ = _
      rw [polyradiusGaussNorm_mul (fun _ => one_pos) hg0T htwk.1, htwk.2.1]
      exact congrArg₂ (· * ·) hgg hkk
    have hclose : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
        (twistedSeries lamσ m g0 * (MvPowerSeries.C c * expOneVarSeries βs) * k0 - g0 * twistedSeries lamσ m k0) ≤
        ε' * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (g0 * twistedSeries lamσ m k0) := by
      have h1 := hle _ hXmem
      rw [hX] at h1
      have h2 := h1.trans (hε σ hσ ht)
      rw [gauss_semilinearActPowerSeries₂] at h2
      show unitGaussNormOneVar _ ≤ ε' * unitGaussNormOneVar _
      rw [hg1G1, hε']
      calc _ ≤ ε * S.gauss k * S.gauss k := h2
        _ = ε * S.gauss k / S.gauss g * (S.gauss g * S.gauss k) := by field_simp
    have hvr : σ • S.vr = S.vr := S.K'_fix σ _ S.varrho_mem
    have hβσ : lamσ * m β = βs + β := by
      have e1 : m β = σ • β := rfl
      rw [e1, hβdef, hβs, htdef, be_sub_eq_sub, be_act_eq, smul_mul', hvr]
      ring
    have hsmall : ∀ n : ℕ, 1 ≤ n → ‖βs ^ n / (n.factorial : Cp)‖ < 1 :=
      fun n hn => hbd βs (norm_vr_mul_be_lt_expConvergenceRadius S ht) n hn
    have := norm_twisted_coeff_sub_le (L := Cp) hg0T hk0T hyp408 hk0ne hlamσn m hmn hc0 hβσ
      (by rw [← expSeriesOneVar_eq]; exact hexT) hsmall norms_le_uniformBound (by rw [← expSeriesOneVar_eq]; exact hclose)
      hLb1 hLb j
    exact this
  have hvF : ∀ j, unitRatioExpCoeff g0 k0 β j ∈ S.fix H := by
    intro j
    show ∀ τ ∈ H ⊓ S.De, τ • unitRatioExpCoeff g0 k0 β j = unitRatioExpCoeff g0 k0 β j
    intro τ hτ
    have hm : ∀ x, ‖(MulSemiringAction.toRingHom G Cp τ) x‖ = ‖x‖ := fun x => S.isom τ x
    have hfixg : twistedSeries 1 (MulSemiringAction.toRingHom G Cp τ) g0 = g0 := by
      refine MvPowerSeries.ext fun t => ?_
      rw [coeff_twF, one_pow, one_mul]; exact (hmemT g hg).2 t τ hτ
    have hfixk : twistedSeries 1 (MulSemiringAction.toRingHom G Cp τ) k0 = k0 := by
      refine MvPowerSeries.ext fun t => ?_
      rw [coeff_twF, one_pow, one_mul]; exact (hmemT k hk).2 t τ hτ
    have hτβ : (MulSemiringAction.toRingHom G Cp τ) β = β := hβF τ hτ
    exact unitRatioExpCoeff_fix (L := Cp) hg0T hk0T hyp408 hk0ne _ hm hfixg hfixk hτβ j
  have hε'0 : 0 ≤ ε' := div_nonneg (mul_nonneg hε0 hkpos.le) hgpos.le
  have hvle : ∀ j, 1 ≤ j → j ≤ N → ‖unitRatioExpCoeff g0 k0 β j‖ ≤ K * (Lb ^ N * ε') := by
    intro j hj1 hjN
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hbd := hcj i (M + kρ) (unitRatioExpCoeff g0 k0 β (i + 1)) (hvF _) (Lb ^ (i + 1) * ε')
      (fun σ hσ hl => hrel σ hσ (hkρ σ M a hl.1 hM) (i + 1))
    have hci := hcle i (by omega)
    calc _ ≤ (p : ℝ) ^ (((M + kρ : ℕ) : ℝ) + cj i) * (Lb ^ (i + 1) * ε') := hbd
      _ ≤ K * (Lb ^ N * ε') :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith))
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hLb1 hjN) hε'0) (by positivity) hKpos.le
  obtain ⟨j, hj1, hjN, hjbig⟩ := exists_large_unitRatioExpCoeff (L := Cp) hg0T hk0T hyp408 hk0ne hLb1 hLb hNbig
  have h1 : 1 < K * (Lb ^ N * ε') * Lb ^ N :=
    lt_of_lt_of_le hjbig (mul_le_mul_of_nonneg_right (hvle j hj1 hjN) (by positivity))
  have hκε : κ ≤ ε' := by
    have e : K * (Lb ^ N * ε') * Lb ^ N = ε' * (K * Lb ^ N * Lb ^ N) := by ring
    rw [hκ, div_le_iff₀ (by positivity)]; linarith
  have hfin : S.gauss g ≤ ε * S.gauss k / κ := by
    rw [hε', le_div_iff₀ hgpos] at hκε
    rw [le_div_iff₀ hκpos]; linarith
  calc S.gauss g ≤ ε * S.gauss k / κ := hfin
    _ = κ⁻¹ * ε * S.gauss k := by ring
    _ ≤ (p : ℝ) ^ cR * ε * S.gauss k := by
      have := mul_nonneg hε0 hkpos.le
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hpcRκ this

end

end AbsoluteGrothendieck.UniformSenBounds.Core
