import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.DeterminantBounds
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder ENNReal
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma fin_E (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)) {Rr : ℝ} (hRr : (Module.finrank ℝ X.H : ℝ) < Rr) (c : ℝ) :
    ∫⁻ z in ConeAsCompactUnion X C ×ˢ ClassesOfFinset X A, ENNReal.ofReal (c * (1 + ‖z.1‖) ^ (-Rr)) ∂X.μ < ∞ := by
  haveI := countable_ga_quotient X
  have hg : Measurable fun x : X.H => ENNReal.ofReal (c * (1 + ‖x‖) ^ (-Rr)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_const.add measurable_norm).pow_const _))
  calc _ ≤ ∫⁻ z in (Set.univ : Set X.H) ×ˢ ClassesOfFinset X A, ENNReal.ofReal (c * (1 + ‖z.1‖) ^ (-Rr)) ∂X.μ :=
        lintegral_mono_set (Set.prod_mono (Set.subset_univ _) le_rfl)
    _ = (∫⁻ x, ENNReal.ofReal (c * (1 + ‖x‖) ^ (-Rr))) * Measure.count (ClassesOfFinset X A) := by
        rw [Setup.μ, ← Measure.prod_restrict, Measure.restrict_univ,
          lintegral_prod (fun z : X.Z => ENNReal.ofReal (c * (1 + ‖z.1‖) ^ (-Rr)))
            (hg.comp measurable_fst).aemeasurable]
        simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        rw [lintegral_mul_const _ hg]
    _ < ∞ := ENNReal.mul_lt_top (((integrable_one_add_norm hRr).const_mul c).lintegral_lt_top)
        (Measure.count_apply_lt_top.2 (finite_Qs X A))

lemma fin_K {C : Set X.H} (hC : IsCompact C) (A : Finset (FiniteAdelicGeneralLinear₂ K N)) : X.μ (C ×ˢ ClassesOfFinset X A) < ∞ := by
  haveI := countable_ga_quotient X
  rw [Setup.μ, Measure.prod_prod]
  exact ENNReal.mul_lt_top hC.measure_lt_top (Measure.count_apply_lt_top.2 (finite_Qs X A))

end ArtinGaloisProofs.ThetaIntegralHolomorphy

namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

set_option maxHeartbeats 800000 in
lemma F_bound (h1 : T1a) (h2 : ThetaDecayAtZero) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
    {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η' : X.ValuedDifferentialForm X.q'} (hη' : X.Closed true η')
    {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (t : ℝ)
    {C1 : Set X.H} (hC1 : IsCompact C1) (hC1c : C1 ⊆ X.cone) (A1 : Finset (FiniteAdelicGeneralLinear₂ K N))
    {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (A : Finset (FiniteAdelicGeneralLinear₂ K N)) :
    ∃ c : ℝ, ∀ z1 ∈ C1 ×ˢ ClassesOfFinset X A1, 1 ≤ X.m z1 → X.m z1 ≤ Real.exp 1 → ∀ z2 ∈ ConeAsCompactUnion X C ×ˢ ClassesOfFinset X A,
      ThetaFinitenessIntegrand X P φ η' η t (z1, z2) ≤ ENNReal.ofReal (c * (1 + ‖z2.1‖) ^ (-((Module.finrank ℝ X.H : ℝ) + 1))) := by
  have hR0 : 0 ≤ (Module.finrank ℝ X.H : ℝ) + 1 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (|(((N * X.Φ.card : ℕ) : ℝ) * t - X.q)| + Fintype.card X.ι +
    ((Module.finrank ℝ X.H : ℝ) + 1))
  obtain ⟨Cst, hCst0, hCst⟩ := thetaValue_bound X h1 h2 hP hPol hφ hη' hη hC1 hC1c hC hCc
    ((finite_Qs X A1).toFinset.image Quotient.out) ((finite_Qs X A).toFinset.image Quotient.out) M
  obtain ⟨d1, d2, hd1, hd⟩ := exists_dete_bounds_of_isCompact X hC hCc
  obtain ⟨a1, a2, ha1, ha⟩ := exists_adet_bounds₂ X A
  obtain ⟨c2, hc2⟩ := hC.exists_bound_of_continuousOn continuous_norm.continuousOn
  have hda : 0 < d1 * a1 := mul_pos hd1 ha1
  have hW0 : 0 ≤ (d1 * a1) ^ t + (max (d2 * a2) (d1 * a1)) ^ t :=
    add_nonneg (Real.rpow_nonneg hda.le _) (Real.rpow_nonneg (hda.le.trans (le_max_right _ _)) _)
  refine ⟨((d1 * a1) ^ t + (max (d2 * a2) (d1 * a1)) ^ t) * Real.exp |t| * Cst *
    (1 + max c2 0) ^ ((Module.finrank ℝ X.H : ℝ) + 1), ?_⟩
  rintro ⟨x, q1⟩ ⟨hx, hq1⟩ hm1 hm2 ⟨x', q2⟩ ⟨hx', hq2⟩
  obtain ⟨r, hr, y, hy, rfl⟩ := Sc_mem X hx'
  have hxc := hC1c hx
  have hyc := smul_cone X hr (hCc hy)
  simp only [ThetaFinitenessIntegrand, thetaValueExtendZero, hxc, hyc, and_self, ite_true]
  refine ENNReal.ofReal_le_ofReal ?_
  have hth := hCst q1.out (Finset.mem_image.2 ⟨q1, (Set.Finite.mem_toFinset _).2 hq1, rfl⟩)
    q2.out (Finset.mem_image.2 ⟨q2, (Set.Finite.mem_toFinset _).2 hq2, rfl⟩) x hx y hy r hr
  have hDpos : 0 < X.detProduct₂ y * Setup.adet q2.out := mul_pos (coneDeterminant_pos_of_mem_cone X (hCc hy)) (zero_lt_adelicDet _)
  have hD1 : d1 * a1 ≤ X.detProduct₂ y * Setup.adet q2.out :=
    mul_le_mul (hd y hy).1 (ha q2 hq2).1 ha1.le (hd1.le.trans (hd y hy).1)
  have hD2 : X.detProduct₂ y * Setup.adet q2.out ≤ max (d2 * a2) (d1 * a1) :=
    (mul_le_mul (hd y hy).2 (ha q2 hq2).2 (zero_lt_adelicDet _).le (hd1.le.trans ((hd y hy).1.trans (hd y hy).2))).trans
      (le_max_left _ _)
  have hDt := rpow_bd (t := t) hda hD1 hD2
  have hsmulScaling : X.m (r • y, q2) = r ^ (N * X.Φ.card) * (X.detProduct₂ y * Setup.adet q2.out) := by
    simp only [Setup.m, coneDeterminant_smul_eq]; ring
  have e1 : X.m (r • y, q2) ^ t = r ^ (((N * X.Φ.card : ℕ) : ℝ) * t) * (X.detProduct₂ y * Setup.adet q2.out) ^ t := by
    rw [hsmulScaling, Real.mul_rpow (by positivity) hDpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  have e2 : r ^ (((N * X.Φ.card : ℕ) : ℝ) * t) * r⁻¹ ^ X.q = r ^ (((N * X.Φ.card : ℕ) : ℝ) * t - X.q) := by
    rw [Real.rpow_sub hr, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  have hm1' := m1_bd (t := t) hm1 hm2
  have hnorm : ‖r • y‖ ≤ max c2 0 * r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    have := hc2 y hy
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)
  have hkey := key_ineq hr (norm_nonneg (r • y)) (le_max_right c2 0) hnorm hR0 (Fintype.card X.ι) M hM
  have hmin : 0 ≤ min r r⁻¹ := le_min hr.le (inv_nonneg.2 hr.le)
  have hrk : 0 ≤ r ^ (((N * X.Φ.card : ℕ) : ℝ) * t) := Real.rpow_nonneg hr.le _
  rw [e1]
  calc r ^ (((N * X.Φ.card : ℕ) : ℝ) * t) * (X.detProduct₂ y * Setup.adet q2.out) ^ t * X.m (x, q1) ^ (-t) *
        ‖thv X P φ q1.out q2.out x (r • y) (η' x q1.out) (η (r • y) q2.out)‖ ≤
      r ^ (((N * X.Φ.card : ℕ) : ℝ) * t) * ((d1 * a1) ^ t + (max (d2 * a2) (d1 * a1)) ^ t) * Real.exp |t| *
        (Cst * ((r⁻¹) ^ X.q * (max 1 r) ^ Fintype.card X.ι * (min r r⁻¹) ^ M)) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hDt hrk) hm1'
          (Real.rpow_nonneg (m_pos X hxc).le _) (by positivity)) hth (norm_nonneg _) (by positivity)
    _ = ((d1 * a1) ^ t + (max (d2 * a2) (d1 * a1)) ^ t) * Real.exp |t| * Cst *
        (r ^ (((N * X.Φ.card : ℕ) : ℝ) * t) * r⁻¹ ^ X.q * (max 1 r) ^ Fintype.card X.ι * (min r r⁻¹) ^ M) := by
        ring
    _ = ((d1 * a1) ^ t + (max (d2 * a2) (d1 * a1)) ^ t) * Real.exp |t| * Cst *
        (r ^ (((N * X.Φ.card : ℕ) : ℝ) * t - X.q) * (max 1 r) ^ Fintype.card X.ι * (min r r⁻¹) ^ M) := by
        rw [e2]
    _ ≤ ((d1 * a1) ^ t + (max (d2 * a2) (d1 * a1)) ^ t) * Real.exp |t| * Cst *
        ((1 + max c2 0) ^ ((Module.finrank ℝ X.H : ℝ) + 1) * (1 + ‖r • y‖) ^ (-((Module.finrank ℝ X.H : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = _ := by ring

end ArtinGaloisProofs.ThetaIntegralHolomorphy
