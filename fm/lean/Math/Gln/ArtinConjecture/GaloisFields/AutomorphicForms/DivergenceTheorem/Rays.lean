import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z Filter Topology Set
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.z6div
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem contDiff_hermitianMatrix_entry₃ (i j : Fin N) : ContDiff ℝ ∞ (fun y : Fin N → Fin N → ℝ => hm y i j) := by
  unfold hm
  simp only [Matrix.of_apply]
  have hc : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have h1 : ContDiff ℝ ∞ (fun y : Fin N → Fin N → ℝ => y i j) := (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ _ i)
  have h2 : ContDiff ℝ ∞ (fun y : Fin N → Fin N → ℝ => y j i) := (contDiff_apply ℝ ℝ i).comp (contDiff_apply ℝ _ j)
  exact (hc.comp ((h1.add h2).div_const 2)).add (contDiff_const.mul (hc.comp ((h1.sub h2).div_const 2)))

theorem contDiff_dete₂ : ContDiff ℝ ∞ X.detProduct₂ := by
  unfold Setup.detProduct₂
  refine contDiff_prod fun σ _ => ?_
  simp only [Matrix.det_apply]
  have h : ∀ i j : Fin N, ContDiff ℝ ∞ (fun x : X.H => hm (x σ) i j) := fun i j =>
    (contDiff_hermitianMatrix_entry₃ i j).comp (contDiff_apply ℝ _ σ)
  refine Complex.reCLM.contDiff.comp ?_
  refine ContDiff.sum fun p _ => ?_
  refine ContDiff.const_smul _ (contDiff_prod fun i _ => h _ _)

theorem dete_zero_eq_zero (hΦ : Nonempty X.Φ) : X.detProduct₂ 0 = 0 := by
  obtain ⟨σ⟩ := hΦ
  unfold Setup.detProduct₂
  refine Finset.prod_eq_zero (Finset.mem_univ σ) ?_
  have : hm ((0 : X.H) σ) = 0 := by ext a b; simp [hm]
  have h0 := this
  have : Nonempty (Fin N) := ⟨⟨0, X.pos⟩⟩
  rw [h0, Matrix.det_zero]; simp

def RaysOver (C : Set X.H) : Set X.H := {y | ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, y = r • x₀}

theorem zero_not_cone (hΦ : Nonempty X.Φ) : (0 : X.H) ∉ X.cone := by
  intro h
  have := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X h
  rw [dete_zero_eq_zero X hΦ] at this
  exact lt_irrefl _ this

theorem exists_norm_bounds_of_isCompact {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (hΦ : Nonempty X.Φ) :
    ∃ m1 m2 : ℝ, 0 < m1 ∧ 0 < m2 ∧ ∀ x ∈ C, m1 ≤ ‖x‖ ∧ ‖x‖ ≤ m2 := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, one_pos, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨q, hq, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  have hp0 : p ≠ 0 := fun h => zero_not_cone X hΦ (h ▸ hCc hp)
  have h1 : 0 < ‖p‖ := norm_pos_iff.2 hp0
  refine ⟨‖p‖, ‖q‖, h1, h1.trans_le (hmax hp), fun x hx => ⟨hmin hx, hmax hx⟩⟩

theorem closed_Sc {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (hΦ : Nonempty X.Φ) :
    IsClosed (insert 0 (RaysOver X C)) := by
  obtain ⟨m1, m2, hm1, hm2, hb⟩ := exists_norm_bounds_of_isCompact X hC hCc hΦ
  refine isClosed_of_closure_subset fun y hy => ?_
  set ρ := ‖y‖ + 1
  let T : Set X.H := insert 0 ((fun p : ℝ × X.H => p.1 • p.2) '' (Icc 0 (ρ / m1) ×ˢ C))
  have hT : IsClosed T := by
    show IsClosed (insert 0 _)
    rw [Set.insert_eq]
    exact isClosed_singleton.union ((isCompact_Icc.prod hC).image (continuous_fst.smul continuous_snd)).isClosed
  have hsub : insert 0 (RaysOver X C) ∩ Metric.ball 0 ρ ⊆ T := by
    rintro z ⟨hz, hzb⟩
    rcases hz with rfl | ⟨r, hr, x₀, hx₀, rfl⟩
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨(r, x₀), ⟨⟨hr.le, ?_⟩, hx₀⟩, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hzb
      rw [le_div_iff₀ hm1]
      nlinarith [(hb x₀ hx₀).1]
  have hyb : y ∈ Metric.ball (0 : X.H) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have h1 : y ∈ closure (insert 0 (RaysOver X C) ∩ Metric.ball 0 ρ) := by
    have := Metric.isOpen_ball.inter_closure ⟨hyb, hy⟩
    rwa [Set.inter_comm] at this
  have h2 : y ∈ T := hT.closure_subset (closure_mono hsub h1)
  rcases h2 with rfl | ⟨⟨r, x₀⟩, ⟨⟨hr0, _⟩, hx₀⟩, rfl⟩
  · exact Set.mem_insert _ _
  · rcases hr0.lt_or_eq with hr | hr
    · exact Set.mem_insert_of_mem _ ⟨r, hr, x₀, hx₀, rfl⟩
    · show r • x₀ ∈ _
      have hr' : r = 0 := hr.symm
      rw [hr', zero_smul]; exact Set.mem_insert _ _

def G (n : ℕ) (t : ℝ) : ℝ := (t ^ (n + 1))⁻¹ * min t t⁻¹

theorem G_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G n t :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg ht _)) (le_min ht (inv_nonneg.2 ht))

theorem G_int (n : ℕ) (hn : Module.finrank ℝ X.H = n + 1) : Integrable (fun x : X.H => G n ‖x‖) := by
  have : Nontrivial X.H := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [integrable_fun_norm_addHaar volume, hn, Nat.add_sub_cancel]
  have hm : Measurable (fun y : ℝ => y ^ n • G n y) := by
    unfold G; fun_prop
  have e : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [e]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := hy.1
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hy0.le _) (G_nonneg n hy0.le))]
    unfold G
    calc y ^ n * ((y ^ (n + 1))⁻¹ * min y y⁻¹) ≤ y ^ n * ((y ^ (n + 1))⁻¹ * y) := by
          gcongr; exact min_le_left _ _
      _ = 1 := by field_simp; ring
  · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos)
      hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hy0.le _) (G_nonneg n hy0.le))]
    unfold G
    calc y ^ n * ((y ^ (n + 1))⁻¹ * min y y⁻¹) ≤ y ^ n * ((y ^ (n + 1))⁻¹ * y⁻¹) := by
          gcongr; exact min_le_right _ _
      _ = y ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hy0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp; ring

def chi (t : ℝ) : ℝ := Real.smoothTransition (4 - t ^ 2)

theorem contDiff_chi₂ : ContDiff ℝ ∞ chi := by
  unfold chi
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem chi_nonneg (t : ℝ) : 0 ≤ chi t := Real.smoothTransition.nonneg _
theorem chi_le_one (t : ℝ) : chi t ≤ 1 := Real.smoothTransition.le_one _

theorem chi_zero {t : ℝ} (h : 4 ≤ t ^ 2) : chi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem chi_one {t : ℝ} (h : t ^ 2 ≤ 3) : chi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem chi_deriv_bd : ∃ L : ℝ, 0 ≤ L ∧ ∀ t, ‖deriv chi t‖ ≤ L := by
  have hcs : HasCompactSupport chi := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun t ht => chi_zero ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at ht
    rcases ht with h | h <;> nlinarith
  obtain ⟨L, hL⟩ := (contDiff_chi₂.continuous_deriv (by simp)).bounded_above_of_compact_support hcs.deriv
  exact ⟨max L 0, le_max_right _ _, fun t => (hL t).trans (le_max_left _ _)⟩

def ell (x : X.H) : ℝ := Real.log (X.detProduct₂ x)

theorem contDiffOn_ell : ContDiffOn ℝ ∞ (ell X) X.cone :=
  (contDiff_dete₂ X).contDiffOn.log fun x hx => (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx).ne'

def kap (R : ℝ) (x : X.H) : ℝ := if x ∈ X.cone then chi (ell X x / R) else 0

theorem kap_nonneg (R : ℝ) (x : X.H) : 0 ≤ kap X R x := by
  unfold kap; split_ifs
  · exact chi_nonneg _
  · exact le_rfl

theorem kap_le_one (R : ℝ) (x : X.H) : kap X R x ≤ 1 := by
  unfold kap; split_ifs
  · exact chi_le_one _
  · exact zero_le_one

theorem kap_ev {R : ℝ} {x : X.H} (hx : x ∈ X.cone) : kap X R =ᶠ[𝓝 x] fun y => chi (ell X y / R) := by
  filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy
  simp [kap, hy]

theorem kap_hasFDeriv {R : ℝ} {x : X.H} (hx : x ∈ X.cone) :
    HasFDerivAt (kap X R) (deriv chi (ell X x / R) • (R⁻¹ • fderiv ℝ (ell X) x)) x := by
  have hl : DifferentiableAt ℝ (ell X) x :=
    ((contDiffOn_ell X).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun y => ell X y / R) (R⁻¹ • fderiv ℝ (ell X) x) x := by
    refine (hl.hasFDerivAt.const_smul R⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [div_eq_inv_mul, smul_eq_mul]
  have h2 := (contDiff_chi₂.differentiable (by simp) (ell X x / R)).hasDerivAt.comp_hasFDerivAt x h1
  exact h2.congr_of_eventuallyEq (kap_ev X hx)

theorem kap_zero_near (hΦ : Nonempty X.Φ) {R : ℝ} (hR : 0 < R) : kap X R =ᶠ[𝓝 0] 0 := by
  have ho : IsOpen {y : X.H | X.detProduct₂ y < Real.exp (-2 * R)} :=
    isOpen_lt (contDiff_dete₂ X).continuous continuous_const
  have h0 : (0 : X.H) ∈ {y : X.H | X.detProduct₂ y < Real.exp (-2 * R)} := by
    show X.detProduct₂ 0 < _; rw [dete_zero_eq_zero X hΦ]; exact Real.exp_pos _
  filter_upwards [ho.mem_nhds h0] with y hy
  simp only [kap, Pi.zero_apply]
  split_ifs with hc
  · apply chi_zero
    have hp := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hc
    have hl : ell X y < -2 * R := by
      unfold ell; rw [Real.log_lt_iff_lt_exp hp]; exact hy
    have : ell X y / R < -2 := by rw [div_lt_iff₀ hR]; linarith
    nlinarith
  · rfl

theorem kap_tendsto {x : X.H} (hx : x ∈ X.cone) :
    Tendsto (fun k : ℕ => kap X ((k : ℝ) + 1) x) atTop (𝓝 1) := by
  simp only [kap, hx, if_true]
  have h : Tendsto (fun k : ℕ => ell X x / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have := (contDiff_chi₂.continuous.tendsto 0).comp h
  rwa [Function.comp_def, chi_one (by norm_num)] at this

theorem ell_smul {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) :
    ell X (r • x) = (N * X.Φ.card : ℕ) * Real.log r + ell X x := by
  unfold ell
  rw [ArtinGaloisProofs.z6quo.coneDeterminant_smul, Real.log_mul (pow_pos hr _).ne' (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx).ne', Real.log_pow]

theorem fderiv_ell_smul {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) :
    r • fderiv ℝ (ell X) (r • x) = fderiv ℝ (ell X) x := by
  have hrx : r • x ∈ X.cone := ArtinGaloisProofs.z6quo.smul_cone X hr hx
  have hl : DifferentiableAt ℝ (ell X) (r • x) :=
    ((contDiffOn_ell X).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hrx)).differentiableAt (by simp)
  have e : (fun y => ell X (r • y)) =ᶠ[𝓝 x] fun y => (N * X.Φ.card : ℕ) * Real.log r + ell X y := by
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy
    exact ell_smul X hr hy
  have h1 : HasFDerivAt (fun y => ell X (r • y))
      ((fderiv ℝ (ell X) (r • x)).comp (r • (ContinuousLinearMap.id ℝ X.H : X.H →L[ℝ] X.H))) x :=
    hl.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  have h2 := e.fderiv_eq (𝕜 := ℝ)
  rw [h1.fderiv, fderiv_const_add] at h2
  rw [← h2]
  ext v
  simp

theorem fderiv_ell_bd {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ∀ r : ℝ, 0 < r → ‖fderiv ℝ (ell X) (r • x)‖ ≤ M / r := by
  have hcont : ContinuousOn (fderiv ℝ (ell X)) C :=
    ((contDiffOn_ell X).continuousOn_fderiv_of_isOpen (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (by simp)).mono hCc
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun x hx r hr => ?_⟩
  have e := fderiv_ell_smul X hr (hCc hx)
  have : ‖fderiv ℝ (ell X) (r • x)‖ = ‖fderiv ℝ (ell X) x‖ / r := by
    rw [← e, norm_smul, Real.norm_eq_abs, abs_of_pos hr]; field_simp
  rw [this]
  exact div_le_div_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) hr.le

theorem kap_bd {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 0 < R → ∀ x ∈ C, ∀ r : ℝ, 0 < r → ‖fderiv ℝ (kap X R) (r • x)‖ ≤ L / (R * r) := by
  obtain ⟨M, hM0, hM⟩ := fderiv_ell_bd X hC hCc
  obtain ⟨Lc, hLc0, hLc⟩ := chi_deriv_bd
  refine ⟨Lc * M, mul_nonneg hLc0 hM0, fun R hR x hx r hr => ?_⟩
  have hrx : r • x ∈ X.cone := ArtinGaloisProofs.z6quo.smul_cone X hr (hCc hx)
  rw [(kap_hasFDeriv X (R := R) hrx).fderiv, norm_smul, norm_smul, Real.norm_eq_abs (R⁻¹), abs_of_pos (inv_pos.2 hR)]
  calc ‖deriv chi (ell X (r • x) / R)‖ * (R⁻¹ * ‖fderiv ℝ (ell X) (r • x)‖) ≤ Lc * (R⁻¹ * (M / r)) := by
        gcongr
        · exact hLc _
        · exact hM x hx r hr
    _ = Lc * M / (R * r) := by field_simp

theorem sc_sub {C : Set X.H} (hCc : C ⊆ X.cone) : RaysOver X C ⊆ X.cone := by
  rintro _ ⟨r, hr, x₀, hx₀, rfl⟩; exact ArtinGaloisProofs.z6quo.smul_cone X hr (hCc hx₀)

theorem cmp (n : ℕ) {r s m1 m2 : ℝ} (hr : 0 < r) (hm1 : 0 < m1) (h1 : m1 ≤ s) (h2 : s ≤ m2) :
    (r ^ (n + 1))⁻¹ * min r r⁻¹ ≤ (m2 ^ (n + 1) * max m1⁻¹ m2) * G n (r * s) := by
  have hs : 0 < s := hm1.trans_le h1
  have hrs : 0 < r * s := mul_pos hr hs
  set A := max m1⁻¹ m2
  have hA : 0 ≤ A := (inv_nonneg.2 hm1.le).trans (le_max_left _ _)
  have e1 : (r ^ (n + 1))⁻¹ = s ^ (n + 1) * ((r * s) ^ (n + 1))⁻¹ := by
    rw [mul_pow]; field_simp
  have e2 : min r r⁻¹ ≤ A * min (r * s) (r * s)⁻¹ := by
    rw [mul_min_of_nonneg _ _ hA]
    refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_)
    · have : r ≤ m1⁻¹ * (r * s) := by
        have : 1 ≤ m1⁻¹ * s := by rw [← div_eq_inv_mul]; exact (one_le_div hm1).2 h1
        nlinarith
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrs.le)
    · have : r⁻¹ ≤ m2 * (r * s)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_comm m2, mul_assoc]
        have : s⁻¹ * m2 ≥ 1 := by rw [ge_iff_le, ← div_eq_inv_mul, one_le_div hs]; exact h2
        have hr' : 0 < r⁻¹ := inv_pos.2 hr
        nlinarith
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 hrs.le))
  unfold G
  rw [e1]
  have hp : 0 ≤ ((r * s) ^ (n + 1))⁻¹ := inv_nonneg.2 (pow_nonneg hrs.le _)
  have hsp : s ^ (n + 1) ≤ m2 ^ (n + 1) := pow_le_pow_left₀ hs.le h2 _
  calc s ^ (n + 1) * ((r * s) ^ (n + 1))⁻¹ * min r r⁻¹
      ≤ m2 ^ (n + 1) * ((r * s) ^ (n + 1))⁻¹ * (A * min (r * s) (r * s)⁻¹) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hsp hp) e2 (le_min hr.le (inv_nonneg.2 hr.le))
          (mul_nonneg (pow_nonneg (hs.le.trans h2) _) hp)
    _ = _ := by ring

def om' {n : ℕ} (bt : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ) : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ := X.cone.indicator bt

theorem ev_cone {n : ℕ} (bt : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ) {x : X.H} (hx : x ∈ X.cone) :
    om' X bt =ᶠ[𝓝 x] bt := by
  filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy
  simp [om', hy]

theorem om_eventuallyEq_zero_of_notMem_raysOver {n : ℕ} (bt : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ) {C : Set X.H} (hC : IsCompact C)
    (hCc : C ⊆ X.cone) (hΦ : Nonempty X.Φ) (hsupp : ∀ x ∈ X.cone, bt x ≠ 0 → x ∈ RaysOver X C)
    {x : X.H} (hx0 : x ≠ 0) (hx : x ∉ RaysOver X C) : om' X bt =ᶠ[𝓝 x] 0 := by
  have hxS : x ∈ (insert 0 (RaysOver X C))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or]; exact ⟨hx0, hx⟩
  filter_upwards [(closed_Sc X hC hCc hΦ).isOpen_compl.mem_nhds hxS] with y hy
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hy
  simp only [om', Set.indicator, Pi.zero_apply]
  split_ifs with hc
  · by_contra h; exact hy.2 (hsupp y hc h)
  · rfl

theorem differentiableAt_om {n : ℕ} (bt : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ) {C : Set X.H} (hC : IsCompact C)
    (hCc : C ⊆ X.cone) (hΦ : Nonempty X.Φ) (hbt : ContDiffOn ℝ ∞ bt X.cone)
    (hsupp : ∀ x ∈ X.cone, bt x ≠ 0 → x ∈ RaysOver X C) {x : X.H} (hx0 : x ≠ 0) :
    DifferentiableAt ℝ (om' X bt) x := by
  by_cases hx : x ∈ X.cone
  · exact ((hbt.contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)).differentiableAt (by simp)).congr_of_eventuallyEq
      (ev_cone X bt hx)
  · exact (differentiableAt_const (0 : X.H [⋀^Fin n]→L[ℝ] ℂ)).congr_of_eventuallyEq
      (om_eventuallyEq_zero_of_notMem_raysOver X bt hC hCc hΦ hsupp hx0 fun h => hx (sc_sub X hCc h))

section bounds
variable {n : ℕ} (bt : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ) {C : Set X.H} (hC : IsCompact C)
  (hCc : C ⊆ X.cone) (hΦ : Nonempty X.Φ) (hbt : ContDiffOn ℝ ∞ bt X.cone)
  (hsupp : ∀ x ∈ X.cone, bt x ≠ 0 → x ∈ RaysOver X C) (c : ℝ)
  (hdec : ∀ x ∈ C, ∀ r : ℝ, 0 < r → ‖bt (r • x)‖ * r ^ n ≤ c * min r r⁻¹ ∧
    ‖fderiv ℝ bt (r • x)‖ * r ^ (n + 1) ≤ c * min r r⁻¹)
include hC hCc hΦ hsupp hdec

omit hdec in
theorem om_eq_zero_of_notMem_raysOver {y : X.H} (hy0 : y ≠ 0) (hy : y ∉ RaysOver X C) : om' X bt y = 0 :=
  (om_eventuallyEq_zero_of_notMem_raysOver X bt hC hCc hΦ hsupp hy0 hy).self_of_nhds

theorem bdF : ∃ k : ℝ, 0 ≤ k ∧ ∀ y : X.H, y ≠ 0 → ‖fderiv ℝ (om' X bt) y‖ ≤ k * G n ‖y‖ := by
  obtain ⟨m1, m2, hm1, hm2, hb⟩ := exists_norm_bounds_of_isCompact X hC hCc hΦ
  set A := m2 ^ (n + 1) * max m1⁻¹ m2
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg hm2.le _) ((inv_nonneg.2 hm1.le).trans (le_max_left _ _))
  refine ⟨max c 0 * A, mul_nonneg (le_max_right _ _) hA, fun y hy0 => ?_⟩
  by_cases hy : y ∈ RaysOver X C
  · obtain ⟨r, hr, x₀, hx₀, rfl⟩ := hy
    rw [(ev_cone X bt (sc_sub X hCc ⟨r, hr, x₀, hx₀, rfl⟩)).fderiv_eq]
    have h1 := (hdec x₀ hx₀ r hr).2
    have hrn : 0 < r ^ (n + 1) := pow_pos hr _
    have h2 : ‖fderiv ℝ bt (r • x₀)‖ ≤ max c 0 * ((r ^ (n + 1))⁻¹ * min r r⁻¹) := by
      rw [← le_div_iff₀ hrn] at h1
      refine h1.trans ?_
      rw [div_eq_mul_inv, mul_comm (r ^ (n + 1))⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (le_min hr.le (inv_nonneg.2 hr.le)) (inv_nonneg.2 hrn.le))
    refine h2.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cmp n hr hm1 (hb x₀ hx₀).1 (hb x₀ hx₀).2) (le_max_right _ _)
  · have e : fderiv ℝ (om' X bt) y = 0 := by
      rw [(om_eventuallyEq_zero_of_notMem_raysOver X bt hC hCc hΦ hsupp hy0 hy).fderiv_eq]
      exact fderiv_const_apply (0 : X.H [⋀^Fin n]→L[ℝ] ℂ)
    rw [e, ContinuousLinearMap.opNorm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) hA) (G_nonneg n (norm_nonneg _))

theorem bdK : ∃ k : ℝ, 0 ≤ k ∧ ∀ R : ℝ, 0 < R → ∀ y : X.H, y ≠ 0 →
    ‖om' X bt y‖ * ‖fderiv ℝ (kap X R) y‖ ≤ k / R * G n ‖y‖ := by
  obtain ⟨m1, m2, hm1, hm2, hb⟩ := exists_norm_bounds_of_isCompact X hC hCc hΦ
  obtain ⟨L, hL0, hL⟩ := kap_bd X hC hCc
  set A := m2 ^ (n + 1) * max m1⁻¹ m2
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg hm2.le _) ((inv_nonneg.2 hm1.le).trans (le_max_left _ _))
  refine ⟨max c 0 * L * A, mul_nonneg (mul_nonneg (le_max_right _ _) hL0) hA, fun R hR y hy0 => ?_⟩
  by_cases hy : y ∈ RaysOver X C
  · obtain ⟨r, hr, x₀, hx₀, rfl⟩ := hy
    have hyc := sc_sub X hCc ⟨r, hr, x₀, hx₀, rfl⟩
    rw [(ev_cone X bt hyc).self_of_nhds]
    have h1 := (hdec x₀ hx₀ r hr).1
    have hrn : 0 < r ^ n := pow_pos hr _
    have h2 : ‖bt (r • x₀)‖ ≤ max c 0 * ((r ^ n)⁻¹ * min r r⁻¹) := by
      rw [← le_div_iff₀ hrn] at h1
      refine h1.trans ?_
      rw [div_eq_mul_inv, mul_comm (r ^ n)⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (le_min hr.le (inv_nonneg.2 hr.le)) (inv_nonneg.2 hrn.le))
    have h3 := hL R hR x₀ hx₀ r hr
    have hmn : 0 ≤ min r r⁻¹ := le_min hr.le (inv_nonneg.2 hr.le)
    calc ‖bt (r • x₀)‖ * ‖fderiv ℝ (kap X R) (r • x₀)‖ ≤ (max c 0 * ((r ^ n)⁻¹ * min r r⁻¹)) * (L / (R * r)) :=
          mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg (le_max_right _ _) (mul_nonneg (inv_nonneg.2 hrn.le) hmn))
      _ = max c 0 * L / R * ((r ^ (n + 1))⁻¹ * min r r⁻¹) := by rw [pow_succ]; field_simp
      _ ≤ max c 0 * L / R * (A * G n (r * ‖x₀‖)) :=
          mul_le_mul_of_nonneg_left (cmp n hr hm1 (hb x₀ hx₀).1 (hb x₀ hx₀).2)
            (div_nonneg (mul_nonneg (le_max_right _ _) hL0) hR.le)
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]; ring
  · rw [om_eq_zero_of_notMem_raysOver X bt hC hCc hΦ hsupp hy0 hy, norm_zero, zero_mul]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) hL0) hA) hR.le) (G_nonneg n (norm_nonneg _))

end bounds

theorem d_pos (hΦ : Nonempty X.Φ) : (0 : ℝ) < ((N * X.Φ.card : ℕ) : ℝ) := by
  have h1 : 0 < X.Φ.card := by
    obtain ⟨σ⟩ := hΦ; exact Finset.card_pos.2 ⟨σ.1, σ.2⟩
  exact_mod_cast Nat.mul_pos X.pos h1


end ArtinGaloisProofs.z6div
