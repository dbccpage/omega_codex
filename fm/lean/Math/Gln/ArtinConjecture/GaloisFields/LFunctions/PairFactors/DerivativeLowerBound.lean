import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorSameGroup
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

structure Big {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) : Prop where
  ιpos : 0 < W.ι i
  ιy : 8 * W.ι i ≤ c.y
  ypos : 0 < c.y
  y20 : c.y ≤ 1 / 20
  th : c.ϑ = 20 * c.y
  l4 : W.𝓛 i ^ (-4 : ℝ) ≤ W.ι i / 2
  l5 : W.𝓛 i ^ (-5 : ℝ) ≤ W.ι i / 2
  l53 : W.𝓛 i ^ (-5 : ℝ) < W.𝓛 i ^ (-3 : ℝ)
  l4pos : 0 ≤ W.𝓛 i ^ (-4 : ℝ)
  invι : 1 / W.ι i ≤ W.T i
  T1 : 1 ≤ W.T i
  H1 : 1 ≤ W.H c i
  X1 : 1 ≤ W.X i

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem big_ev (hW : W.Ax c) : ∃ T₀ : ℝ, ∀ i, T₀ ≤ W.T i → Big W c i := by
  have hϑ : 0 < c.ϑ ∧ c.ϑ ≤ 1 := by
    unfold Consts.ϑ
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (c.R : ℝ)]
  have hy : 0 < c.y := by unfold Consts.y; linarith [hϑ.1]
  refine ⟨Real.exp (max 2 (8 / c.y)), fun i hi => ?_⟩
  have hT := hW.T1 i
  have hT1 : 1 ≤ W.T i := by linarith
  have hL : max 2 (8 / c.y) ≤ W.𝓛 i := (Real.le_log_iff_exp_le (by linarith)).2 hi
  have h2 : 2 ≤ W.𝓛 i := le_trans (le_max_left _ _) hL
  have h8 : 8 / c.y ≤ W.𝓛 i := le_trans (le_max_right _ _) hL
  have hp : 0 < W.𝓛 i := by linarith
  have hi2 : W.𝓛 i ^ (-2 : ℝ) ≤ W.ι i / 2 := by
    rw [Real.rpow_neg hp.le, Real.rpow_two]
    unfold TowerWithFamilies.ι
    rw [div_div, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  constructor
  · unfold TowerWithFamilies.ι; positivity
  · rw [div_le_iff₀ hy] at h8
    unfold TowerWithFamilies.ι
    rw [mul_one_div, div_le_iff₀ hp]; linarith
  · exact hy
  · unfold Consts.y; linarith [hϑ.2]
  · unfold Consts.y; ring
  · exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hi2
  · exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hi2
  · exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  · exact Real.rpow_nonneg hp.le _
  · unfold TowerWithFamilies.ι
    rw [one_div_one_div]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  · exact hT1
  · exact Real.one_le_rpow hT1 (by linarith [hW.A1.2.1])
  · exact one_le_pow₀ hT1

theorem couple_re (hW : W.Ax c) {π π' : B.Form} {z : ℂ} (h : Couple W c i π π' z) : z.re ≤ 0 := by
  by_contra hz
  obtain ⟨hne, hp, hp', h0, -, -⟩ := h
  have he := hW.a4.eq π π' hp.1 hp'.1 z (not_le.1 hz)
  simp only [TowerWithFamilies.DL, if_neg hne, h0] at he
  exact Complex.exp_ne_zero _ he.symm

theorem mem_pt (hW : W.Ax c) (hB : Big W c i) {M : Set B.Form} {κ : Kind B} (hk : IsAdmissibleKind W c i M κ) (t : ℝ) :
    ∀ a ∈ kindPointMembers (pt W i M κ t), W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ 3 / 2 * W.ι i := by
  have := hB.ιpos; have := hB.l4; have := hB.l5; have := hB.l4pos
  rcases κ with π | ⟨π, π', z⟩
  · intro a ha
    simp only [pt, kindPointMembers, List.mem_singleton] at ha
    generalize W.𝓛 i ^ (-4 : ℝ) = q at *
    subst ha
    refine ⟨hk, ?_⟩
    by_cases hM : π ∈ M <;> simp [hM] <;> (try constructor) <;> linarith
  · intro a ha
    simp only [pt, kindPointMembers, List.mem_cons, List.not_mem_nil, or_false] at ha
    have hz := couple_re hW hk.1
    have hz5 := hk.1.2.2.2.2.1
    rcases ha with rfl | rfl
    · refine ⟨hk.1.2.1, ?_⟩
      simp; linarith
    · refine ⟨hk.1.2.2.1, ?_⟩
      simp; constructor <;> linarith

theorem members_bounds_of_onC (hW : W.Ax c) (hB : Big W c i) {M : Set B.Form} {ξ : KindPoint B} (h : OnC W c i M ξ) :
    ∀ a ∈ kindPointMembers ξ, W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ 3 / 2 * W.ι i ∧ |a.2.im| ≤ 3 * W.H c i := by
  obtain ⟨hk, t, ht, he⟩ := h
  intro a ha
  rw [he] at ha
  obtain ⟨h1, h2, h3⟩ := mem_pt hW hB hk t a ha
  refine ⟨h1, h2, h3, ?_⟩
  generalize ξ.1 = κ at ha ht
  rcases κ with π | ⟨π, π', z⟩
  · simp only [pt, kindPointMembers, List.mem_singleton] at ha
    subst ha
    simp only [rng, Set.mem_Icc] at ht
    simpa [abs_le] using ht
  · simp only [pt, kindPointMembers, List.mem_cons, List.not_mem_nil, or_false] at ha
    obtain ⟨ht1, ht2⟩ := ht
    rcases ha with rfl | rfl
    · simpa using ht1
    · simpa using ht2

theorem mems_add_eq_map (κ : Kind B) (s w : ℂ) : kindPointMembers (κ, s + w) = (kindPointMembers (κ, s)).map fun a => (a.1, a.2 + w) := by
  rcases κ with π | ⟨π, π', z⟩ <;> simp [kindPointMembers, sub_add_eq_add_sub]

theorem members_length_le_two (ξ : KindPoint B) : (kindPointMembers ξ).length ≤ 2 := by
  rcases ξ with ⟨π | ⟨π, π', z⟩, s⟩ <;> simp [kindPointMembers]

theorem differentiableAt_DL_of_ne_zero (hW : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {z : ℂ}
    (hz : -c.ϑ ≤ z.re) (h0 : z ≠ 0) : DifferentiableAt ℂ (W.DL π π') z := by
  have hd := (hW.a4.hol π π' h h' z hz).differentiableAt
  by_cases he : π = π'
  · subst he
    have : W.DL π π = fun z => W.DD π π z * (z + 1) / z := funext fun z => if_pos rfl
    rw [this]
    exact (hd.mul (differentiableAt_id.add_const _)).div differentiableAt_id h0
  · have : W.DL π π' = W.DD π π' := funext fun z => if_neg he
    rw [this]; exact hd

theorem norm_DL_le_mul_pow_in_strip (hW : W.Ax c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, Big W c i → ∀ π π', W.Pool c i π → W.Pool c i π' → ∀ z : ℂ,
    -c.ϑ ≤ z.re → W.ι i ≤ |z.re| → |z.re| ≤ 1 → |z.im| ≤ 40 * W.H c i →
    ‖W.DL π π' z‖ ≤ K * W.T i ^ (3 * c.C₁ * (c.C + 1) + 1) := by
  obtain ⟨K, hK⟩ := hW.a4.b42 1 one_pos
  refine ⟨max K 0 * (42 : ℝ) ^ (c.C + 1) * 2, by positivity, fun i hB π π' hp hp' z hz hι h1 him => ?_⟩
  have hT := hB.T1
  have hH := hB.H1
  have hC := hW.A1.2.2.1
  have hc := (hW.a4.rank π).2
  have hc' := (hW.a4.rank π').2
  have hn : ‖z‖ ≤ 1 + 40 * W.H c i := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have hbase : (B.cond π : ℝ) * B.cond π' * (1 + ‖z‖) ≤ 42 * W.H c i ^ 3 := by
    calc (B.cond π : ℝ) * B.cond π' * (1 + ‖z‖) ≤ W.H c i * W.H c i * (42 * W.H c i) := by
          gcongr
          · exact hp.2
          · exact hp'.2
          · linarith
      _ = _ := by ring
  have hb1 : 1 ≤ B.cond π * B.cond π' * (1 + ‖z‖) := by
    have : 1 ≤ B.cond π * B.cond π' := one_le_mul_of_one_le_of_one_le hc hc'
    exact one_le_mul_of_one_le_of_one_le this (by linarith [norm_nonneg z])
  have hϑ1 : c.ϑ ≤ 1 := by linarith [hB.th, hB.y20]
  have he : c.C * max (-z.re) 0 + 1 ≤ c.C + 1 := by
    have : max (-z.re) 0 ≤ 1 := max_le (by linarith) zero_le_one
    nlinarith
  have hpow : (42 * W.H c i ^ 3) ^ (c.C + 1) = (42 : ℝ) ^ (c.C + 1) * W.T i ^ (3 * c.C₁ * (c.C + 1)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), TowerWithFamilies.H, ← Real.rpow_natCast (W.T i ^ c.C₁) 3,
      ← Real.rpow_mul (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)]
    norm_num; ring_nf; simp
  have hDD : ‖W.DD π π' z‖ ≤ max K 0 * ((42 : ℝ) ^ (c.C + 1) * W.T i ^ (3 * c.C₁ * (c.C + 1))) := by
    refine (hK π π' hp.1 hp'.1 z hz).trans ?_
    rw [← hpow]
    refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
    exact (Real.rpow_le_rpow_of_exponent_le hb1 he).trans (Real.rpow_le_rpow (by linarith) hbase (by linarith))
  have hiz : W.ι i ≤ ‖z‖ := hι.trans (Complex.abs_re_le_norm z)
  have hz0 : 0 < ‖z‖ := hB.ιpos.trans_le hiz
  have hDL : ‖W.DL π π' z‖ ≤ ‖W.DD π π' z‖ * (2 * W.T i) := by
    unfold TowerWithFamilies.DL
    split_ifs
    · rw [norm_div, norm_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h2 : 1 / ‖z‖ ≤ W.T i := (one_div_le_one_div_of_le hB.ιpos hiz).trans hB.invι
      have h3 : ‖z + 1‖ / ‖z‖ ≤ (‖z‖ + 1) / ‖z‖ := by
        gcongr; exact (norm_add_le _ _).trans (by simp)
      rw [add_div, div_self hz0.ne'] at h3
      linarith
    · nlinarith [norm_nonneg (W.DD π π' z)]
  refine hDL.trans ?_
  rw [Real.rpow_add (show 0 < W.T i by linarith), Real.rpow_one]
  refine (mul_le_mul_of_nonneg_right hDD (show 0 ≤ 2 * W.T i by linarith)).trans (le_of_eq ?_)
  ring

theorem res_bd (hW : W.Ax c) : ∃ K : ℝ, 0 < K ∧ ∀ i, Big W c i → ∀ π, W.Pool c i π →
    K * W.T i ^ (-(2 * c.C₁ * c.C)) ≤ W.Res π := by
  obtain ⟨K, hK0, hK⟩ := hW.a4.brumleyBound₂
  refine ⟨K, hK0, fun i hB π hp => ?_⟩
  have h := hK π π hp.1 hp.1 0
  simp only [Complex.ofReal_zero, zero_mul, abs_zero, add_zero, mul_one] at h
  refine le_trans ?_ h
  have hc := (hW.a4.rank π).2
  have hT := hB.T1
  refine mul_le_mul_of_nonneg_left ?_ hK0.le
  have : W.T i ^ (-(2 * c.C₁ * c.C)) = (W.H c i * W.H c i) ^ (-c.C) := by
    rw [TowerWithFamilies.H, ← Real.rpow_add (by linarith), ← Real.rpow_mul (by linarith)]; ring_nf
  rw [this]
  exact Real.rpow_le_rpow_of_nonpos (by nlinarith) (mul_le_mul hp.2 hp.2 (by linarith) (by linarith [hB.H1]))
    (by linarith [hW.A1.2.2.1])

theorem norm_omega_le_mul_rpow_neg_rank (hW : W.Ax c) : W.EventuallyWithUniformConstant fun i K => Big W c i → ∀ π, W.Pool c i π → ∀ (s : ℂ) (u : ℝ), W.ι i / 2 ≤ s.re →
    s.re ≤ 2 * c.y → |s.im| ≤ 3 * W.H c i → 0 ≤ u → u ≤ s.re →
    ‖W.ω i π s‖ ≤ K * W.T i ^ (3 + c.C + 2 * c.C₁ * c.C) * W.X i ^ (-(B.rank π : ℝ) * u) := by
  obtain ⟨K, T₀, hK, h⟩ := hW.a5.ωbd 1 one_pos
  obtain ⟨Kr, hKr, hr⟩ := res_bd hW
  refine ⟨4 * K / Kr, T₀, by positivity, fun i hi hB π hp s u h1 h2 h3 hu hus => ?_⟩
  have hT := hB.T1
  have hT0 : 0 < W.T i := by linarith
  have hs0 : 0 < s.re := by linarith [hB.ιpos]
  have hX0 : 0 < W.X i := by linarith [hB.X1]
  refine (h i hi π hp.1 (by linarith [hp.2, hB.H1]) s hs0 h2 h3).trans ?_
  have hsq : 1 / s.re ^ 2 ≤ 4 * W.T i ^ (2 : ℝ) := by
    have h4 : 1 / s.re ≤ 2 * W.T i := by
      have h5 := one_div_le_one_div_of_le (half_pos hB.ιpos) h1
      have h6 : 1 / (W.ι i / 2) = 2 * (1 / W.ι i) := by field_simp
      linarith [hB.invι]
    rw [Real.rpow_two, ← one_div_pow]
    calc (1 / s.re) ^ 2 ≤ (2 * W.T i) ^ 2 := by gcongr
      _ = _ := by ring
  have hres : 1 / W.Res π ≤ W.T i ^ (2 * c.C₁ * c.C) / Kr := by
    refine (one_div_le_one_div_of_le (by positivity) (hr i hB π hp)).trans (le_of_eq ?_)
    rw [Real.rpow_neg hT0.le]; field_simp
  have hXp : W.X i ^ (-(B.rank π : ℝ) * s.re) ≤ W.X i ^ (-(B.rank π : ℝ) * u) :=
    Real.rpow_le_rpow_of_exponent_le hB.X1 (by nlinarith [(Nat.cast_nonneg (B.rank π) : (0:ℝ) ≤ _)])
  have hTs : W.T i ^ (c.C * s.re) ≤ W.T i ^ c.C :=
    Real.rpow_le_rpow_of_exponent_le hT (by nlinarith [hW.A1.2.2.1, hB.y20])
  have hR0 : 0 ≤ 1 / W.Res π := by unfold TowerWithFamilies.Res; positivity
  calc K * W.T i ^ (1:ℝ) * W.T i ^ (c.C * s.re) * W.X i ^ (-(B.rank π : ℝ) * s.re) / (W.Res π * s.re ^ 2)
      = K * W.T i ^ (1:ℝ) * W.T i ^ (c.C * s.re) * W.X i ^ (-(B.rank π : ℝ) * s.re) * (1 / W.Res π) * (1 / s.re ^ 2) := by
        ring
    _ ≤ K * W.T i ^ (1:ℝ) * W.T i ^ c.C * W.X i ^ (-(B.rank π : ℝ) * u) * (W.T i ^ (2 * c.C₁ * c.C) / Kr) *
        (4 * W.T i ^ (2:ℝ)) := by gcongr
    _ = _ := by
        rw [show (3 : ℝ) + c.C + 2 * c.C₁ * c.C = 1 + c.C + 2 * c.C₁ * c.C + 2 by ring,
          Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_add hT0]
        ring

theorem cst_bd (hW : W.Ax c) : ∃ T₀ : ℝ, ∀ i, T₀ ≤ W.T i → Big W c i → ∀ π π' z, Couple W c i π π' z →
    Couple W c i π' π (conj z) →
    1 / W.T i ≤ ‖deriv (W.DD π π') z‖ ∧ 1 / W.T i * min 1 (2 * -z.re) ≤ ‖W.DL π' π (-z)‖ := by
  obtain ⟨T₀, h⟩ := hW.a4.pairing_lower_bound (c.C₁ + 3) 1 one_pos
  refine ⟨T₀, fun i hi hB π π' z hc hc' => ?_⟩
  obtain ⟨hne, hp, hp', h0, h5, him⟩ := hc
  have hre : z.re ≤ 0 := couple_re hW ⟨hne, hp, hp', h0, h5, him⟩
  have hT2 := hW.T1 i
  have hH := hB.H1
  have hTE : 8 * W.H c i ≤ W.T i ^ (c.C₁ + 3) := by
    rw [Real.rpow_add (by linarith), mul_comm (8:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT2 3)
  have hmem : ∀ ρ ∈ [π, π'], B.rank ρ ≤ c.R ∧ B.cond ρ ≤ W.T i ^ (c.C₁ + 3) := by
    intro ρ hρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · exact ⟨hp.1, by linarith [hp.2]⟩
    · exact ⟨hp'.1, by linarith [hp'.2]⟩
  have hmem' : ∀ ρ ∈ [π', π], B.rank ρ ≤ c.R ∧ B.cond ρ ≤ W.T i ^ (c.C₁ + 3) := fun ρ hρ =>
    hmem ρ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ ⊢; tauto)
  have h3 : W.𝓛 i ^ (-5 : ℝ) < W.𝓛 i ^ (-3 : ℝ) := hB.l53
  have hι5 := hB.l5
  have hL2 : -Real.log (W.T i) ^ (-2 : ℝ) ≤ z.re := by
    have hL : 1 ≤ W.𝓛 i := by
      have hιp := hB.ιpos; have := hB.ιy; have := hB.y20
      unfold TowerWithFamilies.ι at *
      have hp : 0 < W.𝓛 i := one_div_pos.1 hιp
      exact le_of_not_gt fun hlt => by nlinarith [(one_lt_div hp).2 hlt]
    have : W.𝓛 i ^ (-5:ℝ) ≤ W.𝓛 i ^ (-2:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    change -W.𝓛 i ^ (-2:ℝ) ≤ z.re
    linarith
  have hTinv : W.T i ^ (-(1:ℝ)) = 1 / W.T i := by rw [Real.rpow_neg_one, one_div]
  constructor
  · have hϑ : -c.ϑ ≤ z.re := by linarith [hB.th, hB.ιy, hB.ypos]
    have hd := ((hW.a4.hol π π' hp.1 hp'.1 z hϑ).differentiableAt).hasDerivAt
    have ht := (hasDerivAt_iff_tendsto_slope.1 hd).norm
    refine ge_of_tendsto ht ?_
    have hopen : ∀ᶠ u in 𝓝 z, |u.re| < W.𝓛 i ^ (-3 : ℝ) ∧ |u.im| < W.T i ^ (c.C₁ + 3) ∧ ‖u - z‖ < 1 := by
      refine ((Complex.continuous_re.abs.continuousAt.eventually_lt continuousAt_const ?_).and
        ((Complex.continuous_im.abs.continuousAt.eventually_lt continuousAt_const ?_).and
        ((continuous_id.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const ?_)))
      · rw [abs_of_nonpos hre]; linarith
      · linarith
      · simp
    filter_upwards [hopen.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hne'
    have hb := (h (W.T i) hi π π' hmem u hu.1.le hu.2.1.le (min 1 ‖u - z‖)
      (Or.inl ⟨z, by linarith, hL2, h0, rfl⟩)).1
    rw [min_eq_right hu.2.2.le, hTinv] at hb
    have hpos : 0 < ‖u - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
    rw [slope_def_field, h0, sub_zero, norm_div, le_div_iff₀ hpos]
    exact hb
  · obtain ⟨hne', -, -, h0', h5', him'⟩ := hc'
    have e : ‖-z - conj z‖ = 2 * -z.re := by
      rw [show -z - conj z = ((-(2 * z.re) : ℝ) : ℂ) by rw [show -z - conj z = -(z + conj z) by ring, Complex.add_conj]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      ring
    have hb := (h (W.T i) hi π' π hmem' (-z) (by
        change |(-z).re| ≤ W.𝓛 i ^ (-3:ℝ)
        rw [Complex.neg_re, abs_of_nonneg (by linarith)]; linarith)
      (by rw [Complex.neg_im, abs_neg]; linarith) (min 1 ‖-z - conj z‖)
      (Or.inl ⟨conj z, by rw [Complex.conj_im, abs_neg]; linarith, by rw [Complex.conj_re]; exact hL2, h0', rfl⟩)).1
    rw [e, hTinv] at hb
    simpa only [TowerWithFamilies.DL, if_neg hne'] using hb

end ArtinGaloisProofs.FactorSameGroup
