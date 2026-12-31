import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.Sector
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.Compactification

noncomputable section

namespace AbcNumberFields.Torelli.Abel.ChartInfinity

open Complex Set Filter Topology OnePoint
open AbcNumberFields.Torelli.Abel.Sector AbcNumberFields.Torelli.Abel.OddHyperelliptic

def rootAtZero (g : ℕ) (s : ℂ) : ℂ := (1 - s ^ (2 * (2 * g + 1))) ^ (((2 : ℕ) : ℂ)⁻¹)

def rootAtInfinity (g : ℕ) (x : ℂ) : ℂ := (1 - (x ^ (2 * g + 1))⁻¹) ^ (((2 : ℕ) : ℂ)⁻¹)

variable {g : ℕ}

theorem one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  have := re_le_norm w
  simp only [sub_re, one_re]
  linarith

theorem norm_pow_lt_one {s : ℂ} (hs : ‖s‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖s ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs hk

theorem norm_inv_pow_lt_one {x : ℂ} (hx : 1 < ‖x‖) {k : ℕ} (hk : k ≠ 0) : ‖(x ^ k)⁻¹‖ < 1 := by
  rw [norm_inv, norm_pow]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hx hk)

theorem rootAtZero_sq (s : ℂ) : rootAtZero g s ^ 2 = 1 - s ^ (2 * (2 * g + 1)) :=
  pow_root two_ne_zero _

theorem rootAtInfinity_sq (x : ℂ) : rootAtInfinity g x ^ 2 = 1 - (x ^ (2 * g + 1))⁻¹ :=
  pow_root two_ne_zero _

theorem rootAtZero_zero : rootAtZero g 0 = 1 := by
  simp [rootAtZero]

theorem rootAtZero_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : rootAtZero g s ≠ 0 := by
  intro h
  have h2 := rootAtZero_sq (g := g) s
  rw [h, zero_pow two_ne_zero] at h2
  have := norm_pow_lt_one hs (k := 2 * (2 * g + 1)) (by omega)
  have h3 : s ^ (2 * (2 * g + 1)) = 1 := by linear_combination h2
  rw [h3, norm_one] at this
  exact lt_irrefl _ this

theorem rootAtInfinity_ne_zero {x : ℂ} (hx : 1 < ‖x‖) : rootAtInfinity g x ≠ 0 := by
  intro h
  have h2 := rootAtInfinity_sq (g := g) x
  rw [h, zero_pow two_ne_zero] at h2
  have := norm_inv_pow_lt_one hx (k := 2 * g + 1) (by omega)
  have h3 : (x ^ (2 * g + 1))⁻¹ = 1 := by linear_combination h2
  rw [h3, norm_one] at this
  exact lt_irrefl _ this

theorem analyticAt_rootAtZero {s : ℂ} (hs : ‖s‖ < 1) : AnalyticAt ℂ (rootAtZero g) s := by
  unfold rootAtZero
  exact (analyticAt_const.sub (analyticAt_id.pow _)).cpow analyticAt_const
    (one_sub_mem_slitPlane (norm_pow_lt_one hs (by omega)))

theorem analyticAt_rootAtInfinity {x : ℂ} (hx : 1 < ‖x‖) : AnalyticAt ℂ (rootAtInfinity g) x := by
  have hx0 : x ≠ 0 := by
    rintro rfl; norm_num at hx
  unfold rootAtInfinity
  exact (analyticAt_const.sub ((analyticAt_id.pow _).inv (pow_ne_zero _ hx0))).cpow analyticAt_const
    (one_sub_mem_slitPlane (norm_inv_pow_lt_one hx (by omega)))

theorem analyticAt_coordinate {X Y : ℂ → ℂ} {w : ℂ} (hX : AnalyticAt ℂ X w) (hY : AnalyticAt ℂ Y w)
    (hx : 4 < ‖X w‖) (hy : Y w ≠ 0) :
    AnalyticAt ℂ (fun v => X v ^ g * rootAtInfinity g (X v) / Y v) w :=
  ((hX.pow g).mul ((analyticAt_rootAtInfinity (by linarith)).comp hX)).div hY hy

theorem param_mem {s : ℂ} (hs : s ≠ 0) :
    ((s⁻¹) ^ (2 * g + 1) * rootAtZero g s) ^ 2 = ((s⁻¹) ^ 2) ^ (2 * g + 1) - 1 := by
  rw [mul_pow, rootAtZero_sq, ← pow_mul, ← pow_mul, inv_pow, inv_pow]
  field_simp
  ring

def param (s : ℂ) : affine g :=
  if hs : s = 0 then ⟨(1, 0), by simp [affine]⟩
  else ⟨((s⁻¹) ^ 2, (s⁻¹) ^ (2 * g + 1) * rootAtZero g s), param_mem hs⟩

theorem param_of_ne_zero {s : ℂ} (hs : s ≠ 0) :
    (param s : affine g) = ⟨((s⁻¹) ^ 2, (s⁻¹) ^ (2 * g + 1) * rootAtZero g s), param_mem hs⟩ := by
  simp [param, hs]

def coordinate (g : ℕ) : Points g → ℂ :=
  OnePoint.rec 0 fun p => p.1.1 ^ g * rootAtInfinity g p.1.1 / p.1.2

def inverse (g : ℕ) (s : ℂ) : Points g := if s = 0 then ∞ else ((param s : affine g) : Points g)

theorem coordinate_coe (p : affine g) :
    coordinate g (p : Points g) = p.1.1 ^ g * rootAtInfinity g p.1.1 / p.1.2 := rfl

theorem coordinate_infty : coordinate g ∞ = 0 := rfl

theorem inverse_zero : inverse g 0 = ∞ := by simp [inverse]

theorem inverse_of_ne_zero {s : ℂ} (hs : s ≠ 0) :
    inverse g s = point ((s⁻¹) ^ 2) ((s⁻¹) ^ (2 * g + 1) * rootAtZero g s) (param_mem hs) := by
  simp only [inverse, hs, ite_false, param_of_ne_zero hs]; rfl

theorem snd_ne_zero_and_coordinate_sq (p : affine g) (hp : 4 < ‖p.1.1‖) :
    p.1.2 ≠ 0 ∧ coordinate g (p : Points g) ^ 2 = p.1.1⁻¹ ∧
      (coordinate g (p : Points g))⁻¹ ^ 2 = p.1.1 ∧
      (coordinate g (p : Points g))⁻¹ ^ (2 * g + 1) * rootAtZero g (coordinate g (p : Points g)) = p.1.2 := by
  set x := p.1.1
  set y := p.1.2
  have hx1 : 1 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := by rintro h; rw [h, norm_zero] at hx1; linarith
  have hxm : x ^ (2 * g + 1) - 1 ≠ 0 := by
    intro h
    have : ‖x ^ (2 * g + 1)‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    rw [norm_pow] at this
    exact (one_lt_pow₀ hx1 (by omega : 2 * g + 1 ≠ 0)).ne' this
  have hy2 : y ^ 2 = x ^ (2 * g + 1) - 1 := p.2
  have hy : y ≠ 0 := by
    rintro h; rw [h, zero_pow two_ne_zero] at hy2; exact hxm hy2.symm
  have hk := rootAtInfinity_ne_zero (g := g) hx1
  have hk2 := rootAtInfinity_sq (g := g) x
  have hs2 : coordinate g (p : Points g) ^ 2 = x⁻¹ := by
    rw [coordinate_coe, div_pow, mul_pow, hk2, hy2, ← pow_mul]
    have hxm' : x ^ (2 * g + 1) ≠ 0 := pow_ne_zero _ hx0
    field_simp
    ring
  have hs0 : coordinate g (p : Points g) ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at hs2; exact inv_ne_zero hx0 hs2.symm
  refine ⟨hy, hs2, ?_, ?_⟩
  · rw [inv_pow, hs2, inv_inv]
  · have hroot : rootAtZero g (coordinate g (p : Points g)) = rootAtInfinity g x := by
      rw [rootAtZero, rootAtInfinity, pow_mul, hs2, inv_pow]
    rw [hroot, pow_succ, pow_mul, inv_pow, hs2, inv_inv]
    rw [coordinate_coe, inv_div]
    change x ^ g * (y / (x ^ g * rootAtInfinity g x)) * rootAtInfinity g x = y
    have hxg : x ^ g ≠ 0 := pow_ne_zero _ hx0
    field_simp

theorem coordinate_ne_zero (p : affine g) (hp : 4 < ‖p.1.1‖) : coordinate g (p : Points g) ≠ 0 := by
  obtain ⟨-, hs2, -, -⟩ := snd_ne_zero_and_coordinate_sq p hp
  intro h
  rw [h, zero_pow two_ne_zero] at hs2
  have hx0 : p.1.1 ≠ 0 := by rintro h'; rw [h', norm_zero] at hp; linarith
  exact inv_ne_zero hx0 hs2.symm

def chartInfinity (g : ℕ) : OpenPartialHomeomorph (Points g) ℂ where
  toFun := coordinate g
  invFun := inverse g
  source := {P | P = ∞ ∨ 4 < ‖coordX P‖}
  target := Metric.ball 0 (1 / 2)
  map_source' := by
    intro P hP
    induction P using OnePoint.rec with
    | infty => simp [coordinate_infty]
    | coe p =>
      have hp : 4 < ‖p.1.1‖ := hP.resolve_left (OnePoint.coe_ne_infty p)
      obtain ⟨-, hs2, -, -⟩ := snd_ne_zero_and_coordinate_sq p hp
      rw [Metric.mem_ball, dist_zero_right]
      have h : ‖coordinate g (p : Points g)‖ ^ 2 < (1 / 2) ^ 2 := by
        rw [← norm_pow, hs2, norm_inv, show ((1 : ℝ) / 2) ^ 2 = 4⁻¹ by norm_num]
        exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr hp
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h
  map_target' := by
    intro s hs
    show inverse g s = ∞ ∨ 4 < ‖coordX (inverse g s)‖
    by_cases h0 : s = 0
    · left; rw [h0, inverse_zero]
    · right
      rw [inverse_of_ne_zero h0, coordX_point, inv_pow, norm_inv, norm_pow]
      have hs' : ‖s‖ < 1 / 2 := by simpa using hs
      have hpos : 0 < ‖s‖ := norm_pos_iff.mpr h0
      have h : ‖s‖ ^ 2 < 4⁻¹ := by nlinarith
      rwa [lt_inv_comm₀ (by norm_num) (by positivity)]
  left_inv' := by
    intro P hP
    induction P using OnePoint.rec with
    | infty => show inverse g (coordinate g ∞) = ∞; rw [coordinate_infty, inverse_zero]
    | coe p =>
      have hp : 4 < ‖p.1.1‖ := hP.resolve_left (OnePoint.coe_ne_infty p)
      obtain ⟨-, -, hx, hy⟩ := snd_ne_zero_and_coordinate_sq p hp
      show inverse g (coordinate g p) = p
      rw [inverse_of_ne_zero (coordinate_ne_zero p hp)]
      exact ((coe_eq_point p _).mpr ⟨hx.symm, hy.symm⟩).symm
  right_inv' := by
    intro s hs
    show coordinate g (inverse g s) = s
    by_cases h0 : s = 0
    · rw [h0, inverse_zero, coordinate_infty]
    · have hs1 : ‖s‖ < 1 := by
        have : ‖s‖ < 1 / 2 := by simpa using hs
        linarith
      rw [inverse_of_ne_zero h0, point, coordinate_coe]
      have hr : rootAtInfinity g ((s⁻¹) ^ 2) = rootAtZero g s := by
        rw [rootAtInfinity, rootAtZero, ← pow_mul, inv_pow, inv_inv]
      simp only
      rw [hr]
      have hz := rootAtZero_ne_zero (g := g) hs1
      rw [mul_div_mul_right _ _ hz, div_eq_iff (pow_ne_zero _ (inv_ne_zero h0))]
      calc ((s⁻¹) ^ 2) ^ g = (s * s⁻¹) * (s⁻¹) ^ (2 * g) := by rw [mul_inv_cancel₀ h0, one_mul, ← pow_mul]
        _ = s * (s⁻¹) ^ (2 * g + 1) := by ring
  open_source := by
    rw [isOpen_iff_of_mem (Or.inl rfl)]
    have h : ((↑) ⁻¹' {P : Points g | P = ∞ ∨ 4 < ‖coordX P‖} : Set (affine g))ᶜ =
        {p : affine g | ‖p.1.1‖ ≤ 4} := by
      ext p; simp [OnePoint.coe_ne_infty, coordX_coe]
    rw [h]
    exact ⟨isClosed_le (by fun_prop) continuous_const, isCompact_norm_le 4⟩
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    intro P hP
    induction P using OnePoint.rec with
    | infty =>
      refine ContinuousAt.continuousWithinAt ?_
      rw [OnePoint.continuousAt_infty]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      refine ⟨{p : affine g | ‖p.1.1‖ ≤ max 4 (ε ^ 2)⁻¹}, isClosed_le (by fun_prop) continuous_const,
        isCompact_norm_le _, ?_⟩
      intro p hp
      simp only [mem_compl_iff, mem_ofPred_eq, not_le, max_lt_iff] at hp
      apply hball
      obtain ⟨-, hs2, -, -⟩ := snd_ne_zero_and_coordinate_sq p hp.1
      rw [Metric.mem_ball, Function.comp_apply, coordinate_infty, dist_zero_right]
      have hx : 0 < ‖p.1.1‖ := by linarith [hp.1]
      have h : ‖coordinate g (p : Points g)‖ ^ 2 < ε ^ 2 := by
        rw [← norm_pow, hs2, norm_inv]
        exact (inv_lt_comm₀ (by positivity) hx).mp hp.2
      exact lt_of_pow_lt_pow_left₀ 2 hε.le h
    | coe p =>
      have hp : 4 < ‖p.1.1‖ := hP.resolve_left (OnePoint.coe_ne_infty p)
      obtain ⟨hy, -⟩ := snd_ne_zero_and_coordinate_sq p hp
      refine (OnePoint.continuousAt_coe.mpr ?_).continuousWithinAt
      show ContinuousAt (fun q : affine g => q.1.1 ^ g * rootAtInfinity g q.1.1 / q.1.2) p
      have h1 : ContinuousAt (fun q : affine g => q.1.1) p := (OddHyperelliptic.continuous_fst (g := g)).continuousAt
      have h2 : ContinuousAt (fun q : affine g => q.1.2) p := (OddHyperelliptic.continuous_snd (g := g)).continuousAt
      have h3 : ContinuousAt (fun q : affine g => rootAtInfinity g q.1.1) p :=
        ContinuousAt.comp (f := fun q : affine g => q.1.1) (analyticAt_rootAtInfinity (by linarith)).continuousAt h1
      exact ((h1.pow g).mul h3).div h2 hy
  continuousOn_invFun := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      refine ContinuousAt.continuousWithinAt ?_
      show Tendsto (inverse g) (𝓝 0) (𝓝 (inverse g 0))
      rw [inverse_zero]
      refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr ?_
      rintro K ⟨-, hKk⟩
      obtain ⟨R, hR⟩ := hKk.exists_bound_of_continuousOn
        (f := fun p : affine g => p.1.1) (OddHyperelliptic.continuous_fst (g := g)).continuousOn
      have hδ : (0 : ℝ) < 1 / (max R 1 + 1) := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
      by_cases hz0 : z = 0
      · right; rw [hz0, inverse_zero]; rfl
      · left
        rw [inverse_of_ne_zero hz0]
        refine ⟨_, ?_, rfl⟩
        intro hK
        have hb := hR _ hK
        have ha : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hz' : ‖z‖ < (max R 1 + 1)⁻¹ := by simpa using hz
        have hinv : max R 1 + 1 < ‖z‖⁻¹ := (lt_inv_comm₀ (by positivity : (0 : ℝ) < max R 1 + 1) ha).mpr hz'
        have hn : ‖((z⁻¹) ^ 2 : ℂ)‖ = ‖z‖⁻¹ ^ 2 := by rw [norm_pow, norm_inv]
        have hge : ‖z‖⁻¹ ≤ ‖z‖⁻¹ ^ 2 := by nlinarith [le_max_right R 1]
        change ‖((z⁻¹) ^ 2 : ℂ)‖ ≤ R at hb
        linarith [le_max_left R 1]
    · have hs1 : ‖s‖ < 1 := by
        have : ‖s‖ < 1 / 2 := by simpa using hs
        linarith
      have hev : (fun z => ((param z : affine g) : Points g)) =ᶠ[𝓝 s] inverse g := by
        filter_upwards [isOpen_ne.mem_nhds h0] with z hz
        simp [inverse, hz]
      refine (ContinuousAt.congr ?_ hev).continuousWithinAt
      refine OnePoint.continuous_coe.continuousAt.comp (f := fun z => (param z : affine g)) ?_
      have hev2 : (fun z => ((z⁻¹) ^ 2, (z⁻¹) ^ (2 * g + 1) * rootAtZero g z)) =ᶠ[𝓝 s]
          fun z => ((param z : affine g) : ℂ × ℂ) := by
        filter_upwards [isOpen_ne.mem_nhds h0] with z hz
        rw [param_of_ne_zero hz]
      refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (ContinuousAt.congr ?_ hev2)
      exact ((continuousAt_id.inv₀ h0).pow 2).prodMk
        (((continuousAt_id.inv₀ h0).pow _).mul (analyticAt_rootAtZero hs1).continuousAt)

theorem chartInfinity_apply (P : Points g) : chartInfinity g P = coordinate g P := rfl

theorem chartInfinity_symm_apply (s : ℂ) : (chartInfinity g).symm s = inverse g s := rfl

theorem chartInfinity_source : (chartInfinity g).source = {P | P = ∞ ∨ 4 < ‖coordX P‖} := rfl

theorem chartInfinity_target : (chartInfinity g).target = Metric.ball 0 (1 / 2) := rfl

theorem infty_mem_source : (∞ : Points g) ∈ (chartInfinity g).source ∧ chartInfinity g ∞ = 0 :=
  ⟨Or.inl rfl, rfl⟩

theorem coordX_symm {s : ℂ} (hs : s ≠ 0) : coordX ((chartInfinity g).symm s) = (s⁻¹) ^ 2 := by
  rw [chartInfinity_symm_apply, inverse_of_ne_zero hs, coordX_point]

theorem coordY_symm {s : ℂ} (hs : s ≠ 0) :
    coordY ((chartInfinity g).symm s) = (s⁻¹) ^ (2 * g + 1) * rootAtZero g s := by
  rw [chartInfinity_symm_apply, inverse_of_ne_zero hs, coordY_point]

theorem symm_ne_infty {s : ℂ} (hs : s ≠ 0) : (chartInfinity g).symm s ≠ ∞ := by
  rw [chartInfinity_symm_apply, inverse_of_ne_zero hs]
  exact OnePoint.coe_ne_infty _

theorem analyticAt_coordX_symm {s : ℂ} (hs : s ≠ 0) :
    AnalyticAt ℂ (coordX ∘ (chartInfinity g).symm) s := by
  have hev : (fun z : ℂ => (z⁻¹) ^ 2) =ᶠ[𝓝 s] coordX ∘ (chartInfinity g).symm := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    rw [Function.comp_apply, coordX_symm hz]
  exact ((analyticAt_id.inv hs).pow 2).congr hev

theorem analyticAt_coordY_symm {s : ℂ} (hs : s ≠ 0) (hs1 : s ∈ (chartInfinity g).target) :
    AnalyticAt ℂ (coordY ∘ (chartInfinity g).symm) s := by
  have h1 : ‖s‖ < 1 := by
    have : ‖s‖ < 1 / 2 := by simpa [chartInfinity_target] using hs1
    linarith
  have hev : (fun z : ℂ => (z⁻¹) ^ (2 * g + 1) * rootAtZero g z) =ᶠ[𝓝 s]
      coordY ∘ (chartInfinity g).symm := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    rw [Function.comp_apply, coordY_symm hz]
  exact (((analyticAt_id.inv hs).pow _).mul (analyticAt_rootAtZero h1)).congr hev

theorem coordY_ne_zero_of_mem {P : Points g} (hP : P ∈ (chartInfinity g).source) (h : P ≠ ∞) :
    coordY P ≠ 0 ∧ 4 < ‖coordX P‖ := by
  induction P using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe p =>
    have hp : 4 < ‖p.1.1‖ := hP.resolve_left (OnePoint.coe_ne_infty p)
    exact ⟨(snd_ne_zero_and_coordinate_sq p hp).1, hp⟩

theorem chartInfinity_of_ne_infty {P : Points g} (h : P ≠ ∞) :
    chartInfinity g P = coordX P ^ g * rootAtInfinity g (coordX P) / coordY P := by
  induction P using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe p => rfl

end AbcNumberFields.Torelli.Abel.ChartInfinity
