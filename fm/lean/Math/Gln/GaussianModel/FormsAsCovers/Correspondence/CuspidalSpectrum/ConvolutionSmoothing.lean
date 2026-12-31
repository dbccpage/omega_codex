import Gln.GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.AdelicComparison

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Close.Spectrum
open NumberField AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Family MeasureTheory Topology Filter
open RamanujanBound.Cusp (GA)
open Grand.Cusp (IsForm)
open scoped Classical Pointwise

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {K φ : G k n → ℂ}

def conv (K φ : G k n → ℂ) (g : G k n) : ℂ := ∫ h, K h⁻¹ * φ (g * h) ∂.haar

theorem conv_eq : conv K φ = fun g => ∫ h, (φ h • fun g => K (h⁻¹ * g)) g ∂.haar :=
  funext fun g => .trans (by simp [conv, mul_comm]) (integral_mul_left_eq_self _ g)

theorem compact_derivs (c : HasCompactSupport K) (L) : HasCompactSupport (derivs L K) :=
  .of_support_subset_isCompact c (support_derivs_subset isClosed_closure subset_closure L)

theorem integrable_inv (s : IsSmooth K) (c : HasCompactSupport K) : Integrable (fun h => K h⁻¹) .haar :=
  (s.cont.comp continuous_inv).integrable_of_hasCompactSupport (c.comp_homeomorph (.inv _))

theorem smooth_conv (s : IsSmooth K) (c : HasCompactSupport K) (cont : Continuous φ) {B} (bound : ∀ g, ‖φ g‖ ≤ B) :
    IsSmooth (conv K φ) ∧ ∀ L, derivs L (conv K φ) = conv (derivs L K) φ := by
  obtain ⟨e, level⟩ := s.level
  have := isSmooth_integral (μ := .haar) (e := e) (fun h => (s.left h⁻¹).smul (φ h)) fun h a m g => by simp only [Pi.smul_apply, ← mul_assoc, level a m]
  simp only [derivs_smul, derivs_left, ← conv_eq] at this
  refine this (fun L g => (cont.mul ((s.continuous L).comp (continuous_inv.mul_const g))).aestronglyMeasurable) fun L g => ?_
  obtain ⟨U, compact, near⟩ := exists_compact_mem_nhds g
  obtain ⟨A, le⟩ := (compact_derivs c L).exists_bound_of_continuous (s.continuous L)
  have d := compact.mul (IsCompact.inv (compact_derivs c L))
  refine ⟨_, (integrableOn_const (C := B * A) d.measure_ne_top).integrable_indicator d.measurableSet, U, near, .of_forall fun h g m => ?_⟩
  refine Set.le_indicator_apply (fun _ => norm_mul_le_of_le (bound _) (le _)) fun o => ?_
  simp [image_eq_zero_of_notMem_tsupport (f := derivs L K) (x := h⁻¹ * g) fun i => o ⟨g, m, _, Set.inv_mem_inv.2 i, by simp⟩]

open scoped Matrix.Norms.Operator in
theorem isOpenMap_val : IsOpenMap (Units.val : GL (Fin n) ℂ → _) := Units.isOpenMap_val

variable [IsImaginaryQuadratic k]

theorem exists_bump {V : Set (G k n)} (m : V ∈ 𝓝 1) : ∃ K : G k n → ℝ, IsSmooth (fun g => (K g : ℂ)) ∧ 0 ≤ K ∧ K 1 = 1 ∧ ∀ g, K g ≠ 0 → g ∈ V := by
  obtain ⟨W, m, mul⟩ := exists_nhds_one_split m
  obtain ⟨q, ne, small⟩ := exists_principalCongruenceAdelic m
  obtain ⟨Φ, sub, -, smooth, range, one⟩ := exists_contDiff_tsupport_subset (E := Fin n → Fin n → ℂ) (n := ⊤)
    (isOpenMap_val.image_mem_nhds (continuous_atInfinity.tendsto' 1 1 (map_one _) m))
  let χ (g : G k n) : ℝ := if part {none}ᶜ g ∈ PrincipalCongruenceAdelic k n q then 1 else 0
  refine ⟨fun g => Φ (infPart g).1 * χ g, ?_, fun g => mul_nonneg (range ⟨_, rfl⟩).1 (by positivity), by simpa [χ] using one, fun g z => ?_⟩
  · obtain ⟨e, level⟩ := (exists_hasLevel_iff (φ := fun g => χ g)).2 ⟨q, ne, fun a m g => by
      simp only [χ, map_mul, mul_mem_cancel_right (part_mem_principalCongruenceAdelic _ m)]⟩
    simp only [Complex.ofReal_mul]
    refine (isSmooth_of_contDiffOn (Complex.ofRealCLM.contDiff.comp smooth).contDiffOn).mul (isSmooth_of_fixed level fun g a => ?_)
    have : part {none}ᶜ (atInfinity a : G k n) = 1 := by rw [← mem_At_iff_part.1 (atInfinity_mem_At a), part_part]; simp
    simp only [χ, map_mul, this, mul_one]
  · obtain ⟨a, m, e⟩ := sub (subset_closure (left_ne_zero_of_mul z))
    rw [← part_mul_part_compl {none} g, part_none, ← Units.ext e]
    exact mul _ m _ (small _ (ite_ne_right_iff.1 (right_ne_zero_of_mul z)).1)

theorem exists_smooth {S α} {f : GA n k → ℂ} (c : IsForm S α f) (ne : f ≠ 0) (central : ∀ f, IsForm S α f → ∀ t g, f (Grand.Cusp.scale t * g) = f g) :
    ∃ φ ∈ cusp k n, φ ≠ 0 ∧ IsForm S α fun g => φ (toG g) := by
  obtain ⟨g, ne⟩ : ∃ g, f g ≠ 0 := Function.ne_iff.1 ne
  obtain ⟨U, compact, near⟩ := exists_compact_mem_nhds (1 : G k n)
  have cont : Continuous fun h => (f (g * ofG h) / f g).re := Complex.continuous_re.comp ((c.1.1.comp (continuous_ofG.const_mul g)).div_const _)
  have units : ∀ᶠ h : G k n in 𝓝 1, ofG h ∈ Grand.Cusp.unitsOff n S :=
    continuous_ofG.tendsto' 1 1 (map_one _) (Grand.Cusp.isOpen_unitsOff.mem_nhds (one_mem _))
  obtain ⟨K, s, pos, one, sub⟩ := exists_bump (inter_mem near ((continuous_inv.tendsto' 1 1 inv_one).eventually
    (units.and ((cont.tendsto' 1 1 (by simp [ne])).eventually (lt_mem_nhds one_pos)))))
  have real : HasCompactSupport K := .of_support_subset_isCompact compact fun g z => (sub g z).1
  have d : HasCompactSupport fun g => (K g : ℂ) := real.comp_left Complex.ofReal_zero
  have form := c.integral (integrable_inv s d) continuous_ofG.measurable (.of_forall fun h z => by simpa using (sub h⁻¹ (by simpa using z)).2.1)
  obtain ⟨B, bound⟩ := c.bounded
  obtain ⟨smooth, der⟩ := smooth_conv (φ := fun g => f (ofG g)) s d (c.1.1.comp continuous_ofG) fun _ => bound _
  have value (g) : ∫ h, K h⁻¹ * f (g * ofG h) ∂.haar = conv (K ·) (f <| ofG ·) (toG g) := by simp [conv]
  simp only [value] at form
  refine ⟨_, ⟨⟨smooth, fun γ m g => ?_, fun L => ⟨∫ h, ‖derivs L (K ·) h⁻¹‖ * B ∂.haar, fun g => ?_⟩,
    fun r m g => by simpa only [toG_ofG] using constant_term form.1 m g⟩, fun a m g => ?_⟩, fun z => ?_, form⟩
  · obtain ⟨γ, rfl⟩ := exists_global m
    simpa only [map_mul, toG_ofG] using form.left γ (ofG g)
  · rw [der]
    exact norm_integral_le_of_norm_le ((integrable_inv (s.derivs L) (compact_derivs d L)).norm.mul_const B)
      (.of_forall fun _ => norm_mul_le_of_le le_rfl (bound _))
  · obtain ⟨t, rfl⟩ := exists_scale m
    simpa only [(Grand.Cusp.commute_scale t _).eq, map_mul, toG_ofG] using central _ form t (ofG g)
  · have := integral_re ((c.1.1.comp (continuous_ofG.const_mul g)).aestronglyMeasurable |> ((integrable_inv s d).mul_bdd · (.of_forall fun _ => bound _))
      |>.div_const (f g))
    rw [integral_div, value, z] at this
    have k : Continuous K := Complex.continuous_re.comp s.cont
    refine (((k.comp continuous_inv).mul cont).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := .haar) (x := 1)
      (real.comp_homeomorph (.inv _)).mul_right (fun h => ?_) (by simp [one, ne])).ne' (by simpa [mul_div_assoc] using this)
    obtain z | z := eq_or_ne (K h⁻¹) 0
    exacts [by simp [z], mul_nonneg (pos _) (by simpa using (sub _ z).2.2.le)]

end FormsAsCovers.Close.Spectrum
