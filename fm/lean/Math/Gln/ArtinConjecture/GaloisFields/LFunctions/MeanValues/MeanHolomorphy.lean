import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Mean
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

theorem entire {α ι : Type} [MeasurableSpace α] [Fintype ι] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℂ) (hf : Measurable f) (Mf : ℝ) (hMf : ∀ g, ‖f g‖ ≤ Mf)
    (x : ι → α → ℂ) (hx : ∀ p, Measurable (x p)) (Mx : ℝ) (hMx : ∀ p g, ‖x p g‖ ≤ Mx) :
    Differentiable ℂ fun c : ι → ℂ => ∫ g, f g * exp (∑ p, c p * x p g) ∂μ := by
  intro c₀
  let L : α → ((ι → ℂ) →L[ℂ] ℂ) := fun g =>
    ∑ p, x p g • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p
  have hL : ∀ g c, L g c = ∑ p, c p * x p g := fun g c => by simp [L, mul_comm]
  have hm : ∀ c : ι → ℂ, Measurable fun g => f g * exp (∑ p, c p * x p g) := fun c =>
    hf.mul (Complex.measurable_exp.comp (Finset.measurable_sum _ fun p _ => (hx p).const_mul _))
  have hb : ∀ (c : ι → ℂ) g,
      ‖f g * exp (∑ p, c p * x p g)‖ ≤ Mf * Real.exp ((Fintype.card ι : ℝ) * (‖c‖ * Mx)) := by
    intro c g
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul (hMf g) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      ((norm_nonneg _).trans (hMf g))
    calc (∑ p, c p * x p g).re ≤ ‖∑ p, c p * x p g‖ := Complex.re_le_norm _
      _ ≤ ∑ p, ‖c p * x p g‖ := norm_sum_le _ _
      _ ≤ ∑ _p : ι, ‖c‖ * Mx := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm c p) (hMx p g) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp
  let F' : (ι → ℂ) → α → ((ι → ℂ) →L[ℂ] ℂ) := fun c g => (f g * exp (∑ p, c p * x p g)) • L g
  have hF'm : AEStronglyMeasurable (F' c₀) μ := by
    have : F' c₀ = fun g => ∑ p, ((f g * exp (∑ q, c₀ q * x q g)) * x p g) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p := by
      funext g; simp [F', L, Finset.smul_sum, smul_smul]
    rw [this]
    exact Finset.aestronglyMeasurable_fun_sum _ fun p _ =>
      (((hm c₀).mul (hx p)).aestronglyMeasurable).smul_const _
  let Cp : ℝ := ∑ p : ι, Mx * ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p‖
  have hLb : ∀ g, ‖L g‖ ≤ Cp := fun g => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun p _ => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMx p g) (norm_nonneg _))
  let R₀ : ℝ := ‖c₀‖ + 1
  have hbd : ∀ g, ∀ c ∈ Metric.ball c₀ 1,
      ‖F' c g‖ ≤ Mf * Real.exp ((Fintype.card ι : ℝ) * (R₀ * |Mx|)) * Cp := by
    intro g c hc
    have hn : ‖c‖ ≤ R₀ := by
      have h1 : ‖c - c₀‖ < 1 := by simpa [dist_eq_norm] using hc
      have h2 := norm_le_norm_add_norm_sub' c c₀
      simp only [R₀]; linarith
    have h0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf g)
    simp only [F', norm_smul]
    refine mul_le_mul ((hb c g).trans ?_) (hLb g) (norm_nonneg _) (by positivity)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left (le_abs_self Mx) (norm_nonneg c)).trans
      (mul_le_mul_of_nonneg_right hn (abs_nonneg Mx))
  have hd : ∀ g, ∀ c ∈ Metric.ball c₀ 1,
      HasFDerivAt (fun c : ι → ℂ => f g * exp (∑ p, c p * x p g)) (F' c g) c := by
    intro g c _
    have h := (((L g).hasFDerivAt (x := c)).cexp).const_mul (f g)
    simpa [F', hL, smul_smul] using h
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds c₀ one_pos)
    (Eventually.of_forall fun c => (hm c).aestronglyMeasurable)
    (Integrable.of_bound (hm c₀).aestronglyMeasurable _ (Eventually.of_forall (hb c₀)))
    hF'm (Eventually.of_forall hbd) (integrable_const _) (Eventually.of_forall hd)).differentiableAt

variable {B : Base} (W : TowerWithFamilies B)

theorem borel_grp (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

theorem x_meas (i : W.Fam) (p : B.P) : Measurable fun g => W.x i p g := by
  have := borel_grp W.n (B.split (pl p))
  have hv : Continuous fun h : grp W.n (B.split (pl p)) => h.val.val :=
    continuous_subtype_val.comp continuous_subtype_val
  unfold TowerWithFamilies.x TowerWithFamilies.tracePowerAtPrime
  refine ((?_ : Measurable _).sub_const _).div_const _
  have e : Measurable fun g : W.K => g (pl p) := measurable_pi_apply (pl p)
  have h1 : Continuous fun h : grp W.n (B.split (pl p)) =>
      ((W.ζ i (pl p) : ℂ) • h.val.val) ^ deg p :=
    (hv.const_smul (W.ζ i (pl p) : ℂ)).pow (deg p)
  have h2 : Continuous fun h : grp W.n (B.split (pl p)) => h.val.val ^ deg p := hv.pow (deg p)
  have t1 : Measurable fun h : grp W.n (B.split (pl p)) =>
      (((W.ζ i (pl p) : ℂ) • h.val.val) ^ deg p).trace :=
    Continuous.measurable (Continuous.matrix_trace h1)
  have t2 : Measurable fun h : grp W.n (B.split (pl p)) => (h.val.val ^ deg p).trace :=
    Continuous.measurable (Continuous.matrix_trace h2)
  split_ifs
  · exact (Complex.continuous_conj.measurable.comp t1).comp e
  · exact t1.comp e
  · exact t2.comp e

theorem tr_eq (i : W.Fam) (f : W.K → ℂ) (t : ℕ) (F : Finset B.P)
    (hF : ∀ p : B.P, p ∈ F ↔ (nm p : ℝ) ≤ t)
    (hp : ∀ p : B.P, nm (bar p) = nm p ∧ 2 ≤ nm p) (a : B.P → ℂ) :
    W.meanTr i f t a = (∫ g, f g * exp (∑ p : F, a p * W.x i p g) ∂W.μK) *
      exp (-(∑ p ∈ F, a p * a (bar p)) / 2) := by
  have hin : ∀ p ∈ F, part 0 (t : ℝ) a p = a p := by
    intro p h
    simp only [part]
    rw [if_pos]
    exact ⟨by exact_mod_cast (show 0 < nm p by have := (hp p).2; omega), (hF p).1 h⟩
  have hout : ∀ p ∉ F, part 0 (t : ℝ) a p = 0 := by
    intro p h
    simp only [part]
    rw [if_neg]
    exact fun hh => h ((hF p).2 hh.2)
  have hbar : ∀ p ∈ F, bar p ∈ F := fun p h => (hF _).2 (by rw [(hp p).1]; exact (hF p).1 h)
  have hpr : pr (part 0 (t : ℝ) a) (part 0 (t : ℝ) a) = ∑ p ∈ F, a p * a (bar p) := by
    rw [pr, tsum_eq_sum (s := F) fun p h => by simp [hout p h]]
    exact Finset.sum_congr rfl fun p h => by rw [hin p h, hin _ (hbar p h)]
  have hs : ∀ g, ∑' p, part 0 (t : ℝ) a p * W.x i p g = ∑ p : F, a p * W.x i p g := by
    intro g
    rw [tsum_eq_sum (s := F) fun p h => by simp [hout p h],
      Finset.sum_coe_sort F fun p => a p * W.x i p g]
    exact Finset.sum_congr rfl fun p h => by rw [hin p h]
  unfold TowerWithFamilies.meanTr
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [TowerWithFamilies.NormalizedExponentialFunction, hs, hpr]
  rw [mul_assoc, ← exp_add, neg_div, sub_eq_add_neg]

end ArtinGaloisProofs.A6Mean

namespace ArtinGalois.MeanValueTheory
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.A6Mean

theorem mean_holds : Mean := by
  intro hMono hPoly B c W hB hA
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  refine ⟨hϑ, fun i l hl f hf => ?_⟩
  obtain ⟨hprob, hP⟩ := hPoly B c W hB hA
  have := hprob
  obtain ⟨-, -, hx, hK, -⟩ := hP i
  obtain ⟨hbar, hfin, -⟩ := hMono B.toPlaces hB
  have hp : ∀ p : B.P, nm (bar p) = nm p ∧ 2 ≤ nm p := fun p => ⟨(hbar p).2.1, (hbar p).2.2.2⟩
  let F : ℕ → Finset B.P := fun t => (hfin t).1.toFinset
  have hF : ∀ (t : ℕ) (p : B.P), p ∈ F t ↔ (nm p : ℝ) ≤ t := fun t p => Set.Finite.mem_toFinset _
  let G : (W.K → ℂ) → (t : ℕ) → ((F t) → ℂ) → ℂ := fun h t b =>
    ∫ g, h g * exp (∑ p : F t, b p * W.x i p g) ∂W.μK
  have hG : ∀ (h : W.K → ℂ), h ∈ W.LenK i l → ∀ t, Differentiable ℂ (G h t) := by
    intro h hh t
    obtain ⟨hm, ⟨Mh, hMh⟩, -⟩ := hK l h hh
    exact entire W.μK h hm Mh hMh _ (fun p => x_meas W i p) (W.N + 1) fun p g => (hx p g).2
  have heq : ∀ (h : W.K → ℂ) t a, W.meanTr i h t a =
      G h t (fun p => a p.1) * exp (-(∑ p ∈ F t, a p * a (bar p)) / 2) :=
    fun h t a => tr_eq W i h t (F t) (hF t) hp a
  have hU : ∀ M : ℝ, ∀ h ∈ W.LenK i l, TendstoUniformlyOn (fun t a => W.meanTr i h t a)
      (W.placewiseMean i h) atTop {a : B.P → ℂ | ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)} := by
    intro M h hh
    obtain ⟨K, hK'⟩ := hA.l32 M
    exact ((hK' i).2 l hl h hh).1
  have hfs : ∀ a, (Function.support a).Finite →
      W.placewiseMean i f a = ∫ g, f g * W.NormalizedExponentialFunction i a g ∂W.μK := by
    intro a ha
    apply Tendsto.limUnder_eq
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ, ∀ p ∈ Function.support a, nm p ≤ Y :=
      ⟨ha.toFinset.sup nm, fun p h => Finset.le_sup (ha.mem_toFinset.2 h)⟩
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop Y] with t ht
    have : part 0 (t : ℝ) a = a := by
      funext p
      simp only [part]
      split_ifs with h
      · rfl
      · by_contra h'
        refine h ⟨by exact_mod_cast (show 0 < nm p by have := (hp p).2; omega), ?_⟩
        exact_mod_cast (hY p (Ne.symm h')).trans ht
    simp only [TowerWithFamilies.meanTr, this]
  refine ⟨hfs, ?_, ?_, ?_, ?_⟩
  · rw [hfs 0 (by simp)]
    simp [TowerWithFamilies.NormalizedExponentialFunction, pr]
  · intro f' hf' s M a ha
    have h1 := (hU M f hf).tendsto_at ha
    have h2 := (hU M f' hf').tendsto_at ha
    have h3 := (hU M (s • f + f') (add_mem (Submodule.smul_mem _ s hf) hf')).tendsto_at ha
    refine tendsto_nhds_unique h3 (((h1.const_mul s).add h2).congr fun t => ?_)
    have hi : ∀ h ∈ W.LenK i l,
        Integrable (fun g => h g * exp (∑ p : F t, a p * W.x i p g)) W.μK := by
      intro h hh
      obtain ⟨hm, ⟨Mh, hMh⟩, -⟩ := hK l h hh
      have hs : Measurable fun g => ∑ p : F t, a p * W.x i p g :=
        Finset.measurable_sum (f := fun (p : F t) g => a p * W.x i p g) Finset.univ
          fun p _ => (x_meas W i p.1).const_mul (a p.1)
      have he : Measurable fun g => exp (∑ p : F t, a p * W.x i p g) :=
        Complex.measurable_exp.comp hs
      have hm' : Measurable fun g => h g * exp (∑ p : F t, a p * W.x i p g) := hm.mul he
      refine Integrable.of_bound hm'.aestronglyMeasurable
        (Mh * Real.exp (∑ p : F t, ‖a p‖ * (W.N + 1))) (Eventually.of_forall fun g => ?_)
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul (hMh g) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        ((norm_nonneg _).trans (hMh g))
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hx p g).2 (norm_nonneg _)
    simp only [heq, G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
    rw [integral_add ((hi f hf).const_mul s) (hi f' hf'), integral_const_mul]
    ring
  · intro Z _ U a M ha hb
    refine (((hU M f hf).comp a).mono hb).continuousOn (Frequently.of_forall fun t => ?_)
    simp only [Function.comp_def, heq]
    refine ((hG f hf t).continuous.comp_continuousOn (continuousOn_pi.2 fun p => ha p)).mul ?_
    exact (((continuousOn_finsetSum _ fun p _ => (ha p).mul (ha (bar p))).neg).div_const 2).cexp
  · intro U a M hUo ha hb
    refine (((hU M f hf).comp a).mono hb).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun t => ?_) hUo
    simp only [Function.comp_def, heq]
    refine ((hG f hf t).comp_differentiableOn (differentiableOn_pi.2 fun p => ha p)).mul ?_
    exact ((DifferentiableOn.fun_sum fun p _ => (ha p).mul (ha (bar p))).neg.div_const 2).cexp

end ArtinGalois.MeanValueTheory
