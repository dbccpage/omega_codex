import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.LimitStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries Filter

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem prod_pow_eq_pow_degree (r : ℝ) (I : Fin g →₀ ℕ) :
    I.prod (fun _ e => r ^ e) = r ^ (Finsupp.degree I) := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree]
  rfl

theorem bernoulli_exists_lt_one_forall_le_pow (N : ℕ) {a : ℝ} (ha : a < 1) : ∃ η : ℝ, η < 1 ∧ ∀ r : ℝ, η < r → a ≤ r ^ N := by
  refine ⟨max 0 (1 - (1 - a) / (N + 1)), max_lt one_pos (by
    have : 0 < (1 - a) / (N + 1) := div_pos (by linarith) (by positivity)
    linarith), fun r hr => ?_⟩
  have hr0 : 0 ≤ r := le_trans (le_max_left _ _) hr.le
  have hr1 : 1 - (1 - a) / (N + 1) < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) N
  rw [add_sub_cancel] at hb
  have hN : (N : ℝ) * (1 - a) / (N + 1) ≤ 1 - a := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have : a ≤ 1 + (N : ℝ) * (r - 1) := by
    have h2 : (N : ℝ) * (1 - r) ≤ (N : ℝ) * ((1 - a) / (N + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
    rw [mul_div_assoc'] at h2
    nlinarith
  linarith

theorem norm_coeff_mul_pow_le_polyradiusGaussNorm {r : ℝ} {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r) (I : Fin g →₀ ℕ) :
    ‖coeff I f‖ * r ^ (Finsupp.degree I) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f := by
  have := norm_coeff_mul_le_polyradiusGaussNorm hf I
  rwa [prod_pow_eq_pow_degree] at this

theorem mem_tateAlgebraEqualRadius_of_norm_coeff_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {Q : MvPowerSeries (Fin g) C'}
    (hQ : ∀ I, ‖coeff I Q‖ ≤ 1) : Q ∈ tateAlgebraEqualRadius C' g r := by
  change Tendsto (fun t : Fin g →₀ ℕ => ‖coeff t Q‖ * t.prod (fun _ e => r ^ e)) cofinite (nhds 0)
  simp only [prod_pow_eq_pow_degree]
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun t =>
    lt_of_lt_of_le ha (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)), fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr1
  rw [eventually_cofinite]
  refine (Finsupp.finite_of_degree_le (σ := Fin g) N).subset fun t ht => ?_
  simp only [Set.mem_setOf_eq, not_lt] at ht ⊢
  by_contra hlt
  push_neg at hlt
  have h1 : ‖coeff t Q‖ * r ^ (Finsupp.degree t) ≤ r ^ N :=
    (mul_le_of_le_one_left (pow_nonneg hr0 _) (hQ t)).trans (pow_le_pow_of_le_one hr0 hr1.le hlt.le)
  linarith

theorem charpolyCoeffLimit_thm : charpolyCoeffLimit := by
  intro C' _ _ g S ε0 e1 hS hS1 hε0 hε1 he1 q hq hqq
  have he0 : 0 < e1 := lt_of_le_of_lt hε0 hε1
  have hsub : ∀ r ∈ S, ∀ r' ∈ S, r' ≤ r → tateAlgebraEqualRadius C' g r ≤ tateAlgebraEqualRadius C' g r' := fun r hr r' hr' hle =>
    (tateRestrictionBound_thm (C' := C') (g := g) (fun _ => r) (fun _ => r') (fun _ => (hS r' hr').1) (fun _ => hle)).1
  have hdiff : ∀ r ∈ S, ∀ r' ∈ S, r' ≤ r → ∀ I,
      ‖coeff I (q r) - coeff I (q r')‖ * r' ^ (Finsupp.degree I) ≤ ε0 := by
    intro r hr r' hr' hle I
    have hm : q r - q r' ∈ tateAlgebraEqualRadius C' g r' :=
      Subring.sub_mem _ (hsub r hr r' hr' hle (hq r hr).1) (hq r' hr').1
    have := norm_coeff_mul_pow_le_polyradiusGaussNorm hm I
    rw [map_sub] at this
    exact this.trans (hqq r hr r' hr' hle)
  have hrI : ∀ I : Fin g →₀ ℕ, ∃ r ∈ S, ε0 ≤ e1 * r ^ (Finsupp.degree I) ∧
      ∀ r'' ∈ S, r ≤ r'' → ε0 ≤ e1 * r'' ^ (Finsupp.degree I) := by
    intro I
    obtain ⟨η, hη1, hη⟩ := bernoulli_exists_lt_one_forall_le_pow (Finsupp.degree I) (a := ε0 / e1) ((div_lt_one he0).mpr hε1)
    obtain ⟨r, hrS, hr⟩ := hS1 η hη1
    refine ⟨r, hrS, ?_, fun r'' _ hr'' => ?_⟩
    · have := hη r hr; rw [div_le_iff₀ he0] at this; linarith
    · have := hη r'' (lt_of_lt_of_le hr hr''); rw [div_le_iff₀ he0] at this; linarith
  choose rI hrIS hrI1 hrI2 using hrI
  let Q : MvPowerSeries (Fin g) C' := fun I => coeff I (q (rI I))
  have hQc : ∀ I, coeff I Q = coeff I (q (rI I)) := fun I => rfl
  have hQ1 : ∀ I, ‖coeff I Q‖ ≤ 1 := by
    intro I
    rw [hQc]
    refine le_of_forall_pos_le_add fun η' hη' => ?_
    obtain ⟨η, hη1, hη⟩ := bernoulli_exists_lt_one_forall_le_pow (Finsupp.degree I) (a := 1 / (1 + η'))
      ((div_lt_one (by linarith)).mpr (by linarith))
    obtain ⟨r'', hr''S, hr''⟩ := hS1 (max η (rI I)) (max_lt hη1 (hS _ (hrIS I)).2)
    have hle : rI I ≤ r'' := le_trans (le_max_right _ _) hr''.le
    have hw : 1 / (1 + η') ≤ r'' ^ (Finsupp.degree I) := hη r'' (lt_of_le_of_lt (le_max_left _ _) hr'')
    have hwpos : 0 < r'' ^ (Finsupp.degree I) := pow_pos (hS r'' hr''S).1 _
    have hrpos : 0 < rI I ^ (Finsupp.degree I) := pow_pos (hS _ (hrIS I)).1 _
    have h1 : ‖coeff I (q r'')‖ * r'' ^ (Finsupp.degree I) ≤ 1 :=
      (norm_coeff_mul_pow_le_polyradiusGaussNorm (hq r'' hr''S).1 I).trans (hq r'' hr''S).2
    have h2 : ‖coeff I (q r'') - coeff I (q (rI I))‖ ≤ e1 := by
      have := hdiff r'' hr''S (rI I) (hrIS I) hle I
      have h3 := hrI1 I
      by_contra hc
      push_neg at hc
      nlinarith
    have h4 : ‖coeff I (q r'')‖ ≤ 1 + η' := by
      have : ‖coeff I (q r'')‖ ≤ 1 / r'' ^ (Finsupp.degree I) := by
        rw [le_div_iff₀ hwpos]; exact h1
      refine le_trans this ?_
      rw [div_le_iff₀ hwpos]
      have : 1 = (1 + η') * (1 / (1 + η')) := by field_simp
      nlinarith
    have h5 : coeff I (q (rI I)) = coeff I (q r'') - (coeff I (q r'') - coeff I (q (rI I))) := by ring
    rw [h5]
    calc ‖coeff I (q r'') - (coeff I (q r'') - coeff I (q (rI I)))‖
        ≤ max ‖coeff I (q r'')‖ ‖coeff I (q r'') - coeff I (q (rI I))‖ := by
          rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
          rw [norm_neg]
      _ ≤ 1 + η' := max_le h4 (by linarith)
  refine ⟨Q, hQ1, fun r hr => ⟨mem_tateAlgebraEqualRadius_of_norm_coeff_le_one (hS r hr).1.le (hS r hr).2 hQ1, ?_⟩⟩
  refine polyradiusGaussNorm_le_of_forall_le he0.le fun I => ?_
  rw [prod_pow_eq_pow_degree, map_sub, hQc]
  rcases le_total r (rI I) with hle | hle
  · have := hdiff (rI I) (hrIS I) r hr hle I
    linarith
  · have h1 := hdiff r hr (rI I) (hrIS I) hle I
    have h2 := hrI1 I
    have hrpos : 0 < rI I ^ (Finsupp.degree I) := pow_pos (hS _ (hrIS I)).1 _
    have h3 : ‖coeff I (q (rI I)) - coeff I (q r)‖ ≤ e1 := by
      rw [norm_sub_rev]
      by_contra hc; push_neg at hc; nlinarith
    have h4 : r ^ (Finsupp.degree I) ≤ 1 := pow_le_one₀ (hS r hr).1.le (hS r hr).2.le
    calc ‖coeff I (q (rI I)) - coeff I (q r)‖ * r ^ (Finsupp.degree I) ≤ e1 * 1 :=
          mul_le_mul h3 h4 (pow_nonneg (hS r hr).1.le _) he0.le
      _ = e1 := mul_one _

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
