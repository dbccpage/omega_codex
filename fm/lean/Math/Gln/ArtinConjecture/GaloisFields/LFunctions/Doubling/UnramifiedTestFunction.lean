import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SphericalBoundStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTwistZeta

section analytic
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {h : α → ℂ} {u : α → ℝ}

theorem meas_term (hu : Measurable u) (hi : Integrable h μ) (s : ℂ) :
    AEStronglyMeasurable (fun g => h g * (u g : ℂ) ^ s) μ :=
  hi.1.mul ((Complex.measurable_ofReal.comp hu).pow_const s).aestronglyMeasurable

theorem bd_term (h0 : ∀ g, 0 < u g) (h1 : ∀ g, h g ≠ 0 → u g ≤ 1) {s : ℂ} (hs : 0 ≤ s.re) (g : α) :
    ‖h g * (u g : ℂ) ^ s‖ ≤ ‖h g‖ := by
  by_cases hg : h g = 0
  · simp [hg]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (h0 g)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one (h0 g).le (h1 g hg) hs)

theorem at_zero (hu : Measurable u) (h0 : ∀ g, 0 < u g) (h1 : ∀ g, h g ≠ 0 → u g ≤ 1) (hi : Integrable h μ)
    {P : ℂ → ℂ} (hP : Differentiable ℂ P) (v : ℂ) (c : ℝ)
    (he : ∀ s : ℂ, c < s.re → (∫ g, h g * (u g : ℂ) ^ s ∂μ) * P s = v) :
    (∫ g, h g ∂μ) * P 0 = v := by
  set F : ℂ → ℂ := fun s => ∫ g, h g * (u g : ℂ) ^ s ∂μ with hF
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (fun s => F s * P s) U := by
    intro s₀ hs₀
    refine (DifferentiableAt.mul ?_ (hP s₀)).differentiableWithinAt
    have hs₀' : 0 < s₀.re := hs₀
    have hδ : 0 < s₀.re / 2 := by positivity
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s₀)
      (F := fun s g => h g * (u g : ℂ) ^ s) (F' := fun s g => h g * ((u g : ℂ) ^ s * Complex.log (u g)))
      (bound := fun g => ‖h g‖ * (1 / (s₀.re / 2))) (s := {s | s₀.re / 2 < s.re})
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show s₀.re / 2 < s₀.re by linarith))
      (Eventually.of_forall fun s => meas_term hu hi s) ?_ ?_ ?_ ?_ ?_).2.differentiableAt
    · exact hi.norm.mono' (meas_term hu hi s₀) (Eventually.of_forall fun g => bd_term h0 h1 hs₀'.le g)
    · exact hi.1.mul (((Complex.measurable_ofReal.comp hu).pow_const s₀).mul
        (Complex.measurable_log.comp (Complex.measurable_ofReal.comp hu))).aestronglyMeasurable
    · refine Eventually.of_forall fun g s hs => ?_
      by_cases hg : h g = 0
      · simp [hg]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (h0 g), ← Complex.ofReal_log (h0 g).le,
        Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hb := Real.abs_log_mul_self_rpow_lt (u g) (s₀.re / 2) (h0 g) (h1 g hg) hδ
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (h0 g) _)] at hb
      refine le_trans ?_ hb.le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (h0 g) (h1 g hg) (le_of_lt hs)) (abs_nonneg _)
    · exact hi.norm.mul_const _
    · refine Eventually.of_forall fun g s _ => ?_
      have := (hasDerivAt_id s).const_cpow (c := (u g : ℂ)) (Or.inl (Complex.ofReal_ne_zero.2 (h0 g).ne'))
      simpa using this.const_mul (h g)
  have heq : ∀ s ∈ U, F s * P s = v := by
    have z₀ : ((max c 0 + 1 : ℝ) : ℂ) ∈ U := by
      show 0 < ((max c 0 + 1 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; linarith [le_max_right c 0]
    refine (hd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_re_gt 0).isPreconnected z₀ ?_
    refine Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show c < ((max c 0 + 1 : ℝ) : ℂ).re by rw [Complex.ofReal_re]; linarith [le_max_left c 0])) ?_
    exact fun s hs => he s hs
  set t : ℕ → ℂ := fun k => ((1 / (k + 1 : ℝ) : ℝ) : ℂ) with ht
  have htp : ∀ k, 0 < (t k).re := fun k => by rw [ht]; simp only [Complex.ofReal_re]; positivity
  have t0 : Tendsto t atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [ht, Function.comp_def] using this
  have hlim : Tendsto (fun k => F (t k)) atTop (𝓝 (∫ g, h g ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun g => ‖h g‖) (fun k => meas_term hu hi _) hi.norm
      (fun k => Eventually.of_forall fun g => bd_term h0 h1 (htp k).le g) (Eventually.of_forall fun g => ?_)
    have := ((continuous_id.const_cpow (b := (u g : ℂ)) (Or.inl (Complex.ofReal_ne_zero.2 (h0 g).ne'))).tendsto (0 : ℂ)).comp t0
    simpa [Function.comp_def] using this.const_mul (h g)
  have l1 := hlim.mul ((hP.continuous.tendsto 0).comp t0)
  have l2 : Tendsto (fun k => F (t k) * P (t k)) atTop (𝓝 v) := by
    simp only [heq _ (htp _)]; exact tendsto_const_nhds
  exact tendsto_nhds_unique l1 l2

end analytic

open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

theorem det_ne (g : x.G n) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem det_le (l : Fin n → Fin n → x.K) (hl : ∀ i j, ‖l i j‖ ≤ 1) : ‖(Matrix.of l).det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp | hp <;>
    simp only [hp, one_smul, Units.neg_smul, norm_neg, norm_prod] <;>
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hl _ _

theorem norm_det_of_mem_maximalCompact₆ {k : x.G n} (hk : k ∈ RamanujanSelberg.KO x.v n) : ‖k.val.det‖ = 1 := by
  rw [ArtinGaloisProofs.GodementJacquetCases.integralGL_eq] at hk
  exact SymplecticTransfer.norm_det_integralGLSubgroup hk

theorem continuous_norm_det : Continuous fun g : x.G n => ‖g.val.det‖ :=
  continuous_norm.comp Units.continuous_val.matrix_det

theorem measurable_norm_det : Measurable fun g : x.G n => ‖g.val.det‖ := by
  have : BorelSpace (x.G n) := ⟨rfl⟩
  exact continuous_norm_det.measurable

theorem schwartz_unramifiedTestFunction : ArtinGalois.TDbl.IsMatrixSchwartz (ArtinGalois.TDbl.integralMatricesIndicator : (Fin n → Fin n → x.K) → ℂ) := by
  set S : Set (Fin n → Fin n → x.K) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => {a : x.K | ‖a‖ ≤ 1} with hS
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => SymplecticTransfer.isCompact_int x.v
  have e : {a : x.K | ‖a‖ ≤ 1} = Metric.closedBall 0 1 := by ext a; simp
  have ho : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ => by
    rw [e]; exact IsUltrametricDist.isOpen_closedBall 0 one_ne_zero
  have hm : ∀ l, l ∈ S ↔ ∀ i j, ‖l i j‖ ≤ 1 := fun l => by simp [hS]
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun l => ?_, HasCompactSupport.intro hc fun l hl => ?_⟩
  · by_cases hl : l ∈ S
    · refine ⟨S, ho, hl, fun y hy => ?_⟩
      simp only [ArtinGalois.TDbl.integralMatricesIndicator, if_pos ((hm _).1 hl), if_pos ((hm _).1 hy)]
    · refine ⟨Sᶜ, hc.isClosed.isOpen_compl, hl, fun y hy => ?_⟩
      simp only [ArtinGalois.TDbl.integralMatricesIndicator, if_neg fun h => hl ((hm _).2 h), if_neg fun h => hy ((hm _).2 h)]
  · simp only [ArtinGalois.TDbl.integralMatricesIndicator, if_neg fun h => hl ((hm _).2 h)]

def twR (τ : Irr x n) (c : x.G n →* ℂˣ) : Representation ℂ (x.G n) τ.V where
  toFun g := (c g : ℂ) • τ.π g
  map_one' := by simp
  map_mul' g g' := by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

def twI (τ : Irr x n) (c : x.G n →* ℂˣ) (hc : ∀ g : x.G n, ‖g.val.det‖ = 1 → c g = 1) : Irr x n where
  V := τ.V
  π := twR τ c
  smooth a := by
    let H : Subgroup (x.G n) :=
      { carrier := {g | (c g : ℂ) • τ.π g a = a}
        one_mem' := by simp
        mul_mem' := fun {g g'} h h' => by
          simp only [Set.mem_setOf_eq] at h h' ⊢
          rw [map_mul, map_mul, Units.val_mul, Module.End.mul_apply, mul_smul, ← map_smul, h', h]
        inv_mem' := fun {g} h => by
          simp only [Set.mem_setOf_eq] at h ⊢
          conv_lhs => rw [← h]
          rw [map_smul, smul_smul, ← Units.val_mul, ← map_mul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel]
          simp }
    have ho : IsOpen ({g : x.G n | τ.π g a = a} ∩ {g | ‖g.val.det‖ = 1}) := by
      refine (τ.smooth a).inter ?_
      have e : {g : x.G n | ‖g.val.det‖ = 1} = (fun g : x.G n => g.val.det) ⁻¹' Metric.sphere 0 1 := by ext g; simp
      rw [e]
      exact (IsUltrametricDist.isOpen_sphere (0 : x.K) one_ne_zero).preimage Units.continuous_val.matrix_det
    exact H.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (ho.mem_nhds ⟨by simp, by simp⟩)
      fun g hg => by
        show (c g : ℂ) • τ.π g a = a
        rw [hc g hg.2, hg.1]; simp)
  irr := by
    let e : Subrepresentation τ.π ≃o Subrepresentation (twR τ c) :=
      { toFun := fun W => ⟨W.toSubmodule, fun g v hv => W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule g hv)⟩
        invFun := fun W => ⟨W.toSubmodule, fun g v hv => by
          have h1 := W.toSubmodule.smul_mem (((c g)⁻¹ : ℂˣ) : ℂ) (W.apply_mem_toSubmodule g hv)
          simpa [twR, smul_smul] using h1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have := τ.irr
    exact (e.isSimpleOrder_iff).1 this

end ArtinGaloisProofs.UnramifiedTwistZeta
