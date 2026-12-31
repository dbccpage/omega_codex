import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.LevelSubspaces

noncomputable section
namespace GeneralLinearForms.Steinberg.Total
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (power)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
open GeneralLinearForms.Arcs Spectral EigenvectorTotality
variable {E : Type} [Field E] [NumberField E] {r m : ℕ}
open scoped FourierTransform
open CuspThetaTotality (norm_le_of_rep mix thetas_total)
variable {Q : (Place E → Fin r → ℂ) → (GA r E → ℂ) → Prop}

theorem smooth_dense (hQ : ∀ α f, Q α f → InClass α f) : prodsQ Continuous Q ⊆ closure (prodsQ (ContDiff ℝ ∞) Q) := by
  rintro w ⟨η, α, f, hη, hs, hα, hw⟩
  have hf := hQ α f hα
  obtain ⟨T, hT0, hT⟩ := hs.isCompact.isBounded.subset_closedBall_lt 0 0
  let b : ContDiffBump (0 : ℝ) := ⟨T, T + 1, hT0, by linarith⟩
  have hb : ContDiff ℝ ∞ fun t => (b t : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hbs : HasCompactSupport fun t => (b t : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨y, hy⟩ := exists_prod hb.continuous hbs hf
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hδ : 0 < ε / (‖y‖ + 1) := by positivity
  obtain ⟨u, hu, hd⟩ := (hs.uniformContinuous_of_continuous hη).exists_contDiff_dist_le hδ
  obtain ⟨z, hz⟩ := exists_prod (η := fun t => b t * u t) (hb.mul hu).continuous hbs.mul_right hf
  refine ⟨z, ⟨_, α, f, hb.mul hu, hbs.mul_right, hα, hz⟩, ?_⟩
  have h1 := norm_le_of_rep (hw.add (hz.smul (-1))) hy hδ.le fun g => by
    have : η (detPos g) = b (detPos g) * η (detPos g) := by
      by_cases h : η (detPos g) = 0
      · rw [h, mul_zero]
      · rw [b.one_of_mem_closedBall (hT (subset_tsupport _ h))]; simp
    have e : η (detPos g) * f g + -1 * (b (detPos g) * u (detPos g) * f g) = (η (detPos g) - u (detPos g)) * (b (detPos g) * f g) := by
      conv_lhs => rw [this]
      ring
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← dist_eq_norm, dist_comm]; exact (hd _).le
  rw [dist_eq_norm, sub_eq_add_neg, ← neg_one_smul ℂ z]
  refine h1.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

variable {K : Set (GA r E)} {o : GA r E →* GA r E} {R : Set (GA r E →₀ ℂ)} {α : Place E → Fin r → ℂ} {φ : GA r E → ℂ}

theorem total [NeZero r] (H : Setup m K o R) : sp K R ≤ (Submodule.span ℂ (prodsQ (ContDiff ℝ ∞) (LevelRelationCondition K R))).topologicalClosure :=
  (total_cont H).trans (Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 ((smooth_dense fun _ _ h => h.1).trans (closure_mono Submodule.subset_span))) (Submodule.isClosed_topologicalClosure _))

theorem hf_mul (H : Setup m K o R) (h : LevelRelationCondition K R α φ) {u : ℝ → ℂ} {β : Place E → Fin r → ℂ} (h' : InClass β fun g => u (detPos g) * φ g) :
    LevelRelationCondition K R β fun g => u (detPos g) * φ g := by
  refine ⟨h', fun y hy g => by simp only [detPos_mul, detPos_principal (H.sup y hy), add_zero, h.2.1 y hy], fun μ hμ => funext fun g => ?_⟩
  have := congrArg (u (detPos g) * ·) (congrFun (h.2.2 μ hμ) g)
  simp only [ac, Finsupp.sum, Finset.mul_sum, Pi.zero_apply, mul_zero] at this
  refine Eq.trans (Finset.sum_congr rfl fun y hy => ?_) this
  simp only [detPos_mul, (H.rel μ hμ y hy).1, add_zero]; ring

def Fam (K : Set (GA r E)) (R : Set (GA r E →₀ ℂ)) (A : ℝ) (F : ℝ → GA r E → ℂ) : Prop :=
  Continuous (Function.uncurry F) ∧ ∀ t, IsUniformlyBoundedBy (F t) A ∧ ∃ α, LevelRelationCondition K R α (F t)

theorem Fam.old {A : ℝ} {F : ℝ → GA r E → ℂ} (h : Fam K R A F) : CuspThetaTotality.Fam .univ A F :=
  ⟨h.1, fun t => ⟨(h.2 t).1, _, trivial, (h.2 t).2.choose_spec.1⟩⟩

theorem exists_mix (H : Setup m K o R) {w : L2 r E} (hw : w ∈ prodsQ (ContDiff ℝ ∞) (LevelRelationCondition K R)) :
    ∃ A > (0 : ℝ), ∃ F a, Fam K R A F ∧ Integrable a ∧ Rep w (mix a F) := by
  obtain ⟨η, α, f, hη, hs, hf, hw⟩ := hw
  obtain ⟨hfc, A, hA⟩ := InClass.bc hf.1
  have hi : Integrable (𝓕 η) := by
    have := (𝓕 (hs.toSchwartzMap hη)).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at this
  have hinv := hη.continuous.fourierInv_fourier_eq (hη.continuous.integrable_of_hasCompactSupport hs) hi
  have hre : ∀ t : ℝ, (-((2 * Real.pi * t : ℝ) * Complex.I) : ℂ).re = 0 := fun t => by simp
  refine ⟨|A| + 1, by positivity, fun t g => power (-((2 * Real.pi * t : ℝ) * Complex.I)) g * f g, 𝓕 η, ⟨?_, fun t => ⟨fun g => ?_, _,
    hf_mul H hf (u := fun x => Complex.exp (-(-((2 * Real.pi * t : ℝ) * Complex.I)) * x)) (CuspClassStability.twist (hre t) hf.1)⟩⟩, hi, hw.congr fun g => ?_⟩
  · have := continuous_detPos (n := r) (E := E)
    unfold Function.uncurry power
    fun_prop
  · rw [norm_mul, power, Complex.norm_exp]
    simp only [neg_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      Real.exp_zero, one_mul]
    linarith [hA g, le_abs_self A]
  · conv_lhs => rw [← hinv, Real.fourierInv_eq', ← integral_mul_const]
    unfold mix power
    congr 1; ext t
    rw [smul_eq_mul, mul_comm _ (𝓕 η t), mul_assoc]
    congr 3
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring

theorem step (H : Setup m K o R) {k : GA r E → ℂ} {j : GA r E → GA r E} (hk : Integrable k .haar) (hj : Continuous j) {ε : ℝ}
    (h1 : ∀ α f, LevelRelationCondition K R α f → LevelRelationCondition K R α (cvF .haar k j f)) (h2 : ∀ α f, LevelRelationCondition K R α f → IsUniformlyBoundedBy f 1 → IsUniformlyBoundedBy (cvF .haar k j f) ε)
    {A : ℝ} (hA : 0 < A) {F : ℝ → GA r E → ℂ} (hF : Fam K R A F) {a : ℝ → ℂ} (ha : Integrable a) {w : L2 r E} (hw : Rep w (mix a F)) :
    ∃ F, Fam K R (ε * A) F ∧ Rep (cvL hk hj.measurable w) (mix a F) := by
  refine ⟨fun t => cvF .haar k j (F t), ⟨?_, fun t => ?_⟩, (represents_convolutionL2_convolution hk _ (CuspThetaTotality.isBoundedContinuous_mix hF.old ha) hw).congr fun g => ?_⟩
  · refine continuous_of_dominated (F := fun (p : ℝ × GA r E) x => k x * F p.1 (p.2 * j x)) (bound := fun x => ‖k x‖ * A)
      (fun g => hk.1.mul (hF.1.comp (continuous_const.prodMk (continuous_const.mul hj))).aestronglyMeasurable)
      (fun g => .of_forall fun x => ?_) (hk.norm.mul_const A)
      (.of_forall fun x => continuous_const.mul (hF.1.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hF.2 _).1 _) (norm_nonneg _)
  · obtain ⟨hle, α, hf⟩ := hF.2 t
    refine ⟨fun g => ?_, α, h1 α _ hf⟩
    have h3 := CuspClassStability.lin ((A : ℂ)⁻¹) hf.1 (s_class.zero r α ∅).1
    rw [add_zero] at h3
    have h4 := h2 α _ (hf_mul H hf (u := fun _ => (A : ℂ)⁻¹) h3) (fun g => by
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA.le]
      rw [inv_mul_le_iff₀ hA, mul_one]; exact hle g) g
    have e : cvF .haar k j (fun g => (A : ℂ)⁻¹ * F t g) g = (A : ℂ)⁻¹ * cvF .haar k j (F t) g := by
      simp only [cvF, ← integral_const_mul]
      congr 1; ext x; ring
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA.le, inv_mul_le_iff₀ hA] at h4
    linarith
  · have hi : Integrable (fun p : GA r E × ℝ => k p.1 * a p.2 * F p.2 (g * j p.1)) (Measure.haar.prod volume) :=
      (hk.mul_prod ha).mul_bdd (c := A) (hF.1.comp (continuous_snd.prodMk (continuous_const.mul (hj.comp continuous_fst)))).aestronglyMeasurable
        (.of_forall fun p => (hF.2 _).1 _)
    have := integral_integral_swap (f := fun x t => k x * a t * F t (g * j x)) hi
    simp only [cvF, mix, ← integral_const_mul, ← mul_assoc]
    rw [this]
    congr 1; ext t; congr 1; ext x; ring

theorem norm_convolutionL2_le_on_levelSubspace [NeZero r] (H : Setup m K o R) {k : GA r E → ℂ} (h1 : Continuous k) (h2 : HasCompactSupport k)
    (h3 : ∀ y ∈ K, ∀ x, k (y * x) = k x ∧ k (x * y) = k x) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ α f, LevelRelationCondition K R α f → IsUniformlyBoundedBy f 1 → IsUniformlyBoundedBy (cvF .haar (fun y => conj (k y)) o f) A ∧ IsUniformlyBoundedBy (cvF .haar k (fun y => (o y)⁻¹) f) B) :
    ∀ w ∈ sp K R, ‖cvL (j := fun y => (o y)⁻¹) (h1.integrable_of_hasCompactSupport (μ := .haar) h2) H.cont.inv.measurable w‖ ≤ √(A * B) * ‖w‖ := by
  have hk : Integrable k .haar := h1.integrable_of_hasCompactSupport h2
  have hk' : Integrable (fun y => conj (k y)) .haar := (Complex.conjCLE.integrable_comp_iff (φ := k)).2 hk
  have hi : Continuous fun y => (o y)⁻¹ := H.cont.inv
  have c : ∀ α f, LevelRelationCondition K R α f → LevelRelationCondition (core K o) R α f := fun α f hf => ⟨hf.1, fun y hy => hf.2.1 y hy.1, hf.2.2⟩
  have s1 := @step _ _ _ _ _ _ _ _ H _ _ hk hi B (fun α f hf => levelRelationCondition_convolution H hk hi.measurable (i := fun x => x⁻¹) (fun x => (map_inv o x).symm)
    (h2.isCompact.image hi) (fun x hx => ⟨x, subset_tsupport _ hx, rfl⟩) (fun y hy F => by
      rw [← integral_inv_eq_self fun x => k x * F (y * x⁻¹), ← integral_inv_eq_self fun x => k x * F x⁻¹,
        ← integral_mul_left_eq_self (fun x => k x⁻¹ * F x⁻¹⁻¹) y]
      congr 1; ext x
      rw [← (h3 y hy (y * x)⁻¹).2]; simp) (c α f hf)) fun α f hf hl => (h α f hf hl).2
  have s2 := @step _ _ _ _ _ _ _ _ H _ _ hk' H.cont A (fun α f hf => levelRelationCondition_convolution H hk' H.cont.measurable (i := fun x => x) (fun x => rfl)
    (h2.isCompact.image H.cont) (fun x hx => ⟨x, subset_tsupport _ (by simpa using hx), rfl⟩) (fun y hy F => by
      rw [← integral_mul_left_eq_self (fun x => conj (k x) * F x) y]
      simp only [(h3 y hy _).1]) (c α f hf)) fun α f hf hl => (h α f hf hl).1
  intro w hw
  refine momentBound_holds _ _ (A * B) _ _ (mul_pos hA hB) thetas_total ?_ w (total H hw)
  rintro y hy - ⟨κ, hκ, rfl⟩
  rw [star_convolutionL2 hk H.cont.measurable hk']
  obtain ⟨C, hC, F, a, hF, ha, hy⟩ := exists_mix H hy
  have key : ∀ i : ℕ, ∃ F, Fam K R ((A * B) ^ i * C) F ∧ Rep (((cvL hk' H.cont.measurable * cvL hk hi.measurable) ^ i) y) (mix a F) := by
    intro i
    induction i with
    | zero => exact ⟨F, by simpa using hF, by simpa using hy⟩
    | succ i ih =>
      obtain ⟨F, hF, hy⟩ := ih
      obtain ⟨F, hF, hy⟩ := s1 (by positivity) hF ha hy
      obtain ⟨F, hF, hy⟩ := s2 (by positivity) hF ha hy
      rw [pow_succ', pow_succ']
      exact ⟨F, by simpa only [mul_assoc] using hF, hy⟩
  have hκi : Integrable κ .haar := hκ.1.integrable_of_hasCompactSupport hκ.2
  refine ⟨(∫ g, ‖κ g‖ ∂.haar) * ((∫ t, ‖a t‖) * C), fun i => ?_⟩
  obtain ⟨F, hF, hy⟩ := key i
  rw [(nice hκ).inner hy]
  refine (norm_integral_le_of_norm_le (hκi.norm.mul_const ((∫ t, ‖a t‖) * ((A * B) ^ i * C))) (.of_forall fun g => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_conj, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (CuspThetaTotality.le_mix hF.old ha g) (norm_nonneg _)
  · rw [integral_mul_const]; ring

end GeneralLinearForms.Steinberg.Total
