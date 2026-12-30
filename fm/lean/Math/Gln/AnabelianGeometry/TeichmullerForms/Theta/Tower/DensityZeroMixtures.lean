import Gln.AnabelianGeometry.TeichmullerForms.Theta.Tower.Measures
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Theorems

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Tower
open Filter MeasureTheory Module Nil Set Siegel Topology

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section general
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] {ω : Curvature p V} {ϑ : V → ℂ}

variable (n) in
def powerCurvature (ω : Curvature p V) : Curvature p (Fin n → V) := ∑ i, pull (LinearMap.proj i) ω

theorem isNilsequence_power (h : IsNilsequence ω ϑ) : IsNilsequence (powerCurvature n ω) (tensorPower n ϑ) :=
  (IsNilsequence.prod (s := .univ) fun i _ => h.comp (LinearMap.proj i : (Fin n → V) →ₗ[ℚ_[p]] V) :)

theorem isNilsequence_of_power (hn : 0 < n) (h : IsNilsequence (powerCurvature n ω) (tensorPower n ϑ)) :
    IsNilsequence ω ϑ := by
  by_cases! h0 : ∀ v, ϑ v = 0
  · exact funext h0 ▸ isNilsequence_zero ω
  obtain ⟨v, hv⟩ := h0
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
  convert ((h.translate (Fin.cons 0 fun _ => v)).comp (LinearMap.single ℚ_[p] (fun _ => V) 0)).const_mul
    (ϑ v ^ n)⁻¹ using 1
  · simp [powerCurvature, Fin.sum_univ_succ, Nil.cross_cross, LinearMap.proj_comp_single_same,
      LinearMap.proj_comp_single_ne, cross_id, cross_zero_left]
  · ext y
    simp [tensorPower, Fin.prod_univ_succ, field]

theorem norm_prod_le_pow {ι : Type} (s : Finset ι) {f : ι → ℂ} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) :
    ‖∏ i ∈ s, f i‖ ≤ C ^ s.card := by
  rw [norm_prod, ← Finset.prod_const]
  gcongr
  exact h _

theorem exists_base_power (hn : 0 < n) (ω : Curvature p V) : ∃ Λ : Submodule ℚ (Dual ℚ_[p] (Fin n → V)),
    (Λ : Set (Dual ℚ_[p] (Fin n → V))).Countable ∧ ∀ ϑ, IsNilsequence ω ϑ → HasBase (support ω) ω ϑ →
      HasBase Λ (powerCurvature n ω) (tensorPower n ϑ) := by
  have := (countable_support ω).to_subtype
  let Λ := Submodule.span ℚ (range fun x : Fin n × (support ω : Set (Dual ℚ_[p] V)) =>
    (x.2.1 ∘ₗ LinearMap.proj x.1 : Dual ℚ_[p] (Fin n → V)))
  refine ⟨Λ, countable_coe_iff.1 (inferInstanceAs (Countable Λ)), fun ϑ hϑ h => ?_⟩
  have h1 (i : Fin n) : HasBase Λ (pull (LinearMap.proj i) ω) fun y => ϑ (y i) :=
    (h.comp (LinearMap.proj i : (Fin n → V) →ₗ[ℚ_[p]] V)).mono (Submodule.map_le_iff_le_comap.2 fun ξ hξ =>
      Submodule.subset_span ⟨(i, ⟨ξ, hξ⟩), rfl⟩)
  suffices ∀ s : Finset (Fin n), s.Nonempty →
    HasBase Λ (∑ i ∈ s, pull (LinearMap.proj i) ω) fun y => ∏ i ∈ s, ϑ (y i) from this _ ⟨⟨0, hn⟩, by simp⟩
  obtain ⟨C, hC⟩ := hϑ.bounded
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h1 i
  | cons i s hi _ ih =>
    simpa only [Finset.sum_cons, Finset.prod_cons] using
      (h1 i).mul ih ⟨C, fun _ => hC _⟩ ⟨_, fun _ => norm_prod_le_pow s fun _ => hC _⟩

theorem isNilFamily_power {G : X → V → ℂ} (h : IsNilFamily p G) : IsNilFamily p fun x => tensorPower n (G x) where
  nil x := let ⟨_, h⟩ := h.nil x; ⟨_, isNilsequence_power h⟩
  bounded := let ⟨_, h⟩ := h.bounded; ⟨_, fun _ _ => norm_prod_le_pow _ fun _ => h _ _⟩
  periodic := by
    filter_upwards [eventually_all.2 fun i : Fin n =>
      ((continuous_apply i).tendsto (0 : Fin n → V)).eventually h.periodic] with a ha x y
    exact Finset.prod_congr rfl fun i _ => ha i x _

theorem exists_nonatomic [FiniteDimensional ℚ_[p] V] [MeasurableSpace X] {G : X → V → ℂ} (hn : 0 < n)
    (hG : IsNilFamily p G) (hm : ∀ v, Measurable (G · v)) (μ : Measure X) [IsFiniteMeasure μ]
    (hb : ∀ x (ω : Curvature p V), IsNilsequence ω (G x) → HasBase (support ω) ω (G x))
    (hz : MeasurableSet {x | G x = 0})
    (h0 : Tendsto (fun y => ∫ x, tensorPower n (G x) y ∂μ) (conull _) (𝓝 0)) :
    ∃ S : Set X, (∀ ω : Curvature p V, ∀ᵐ x ∂μ.restrict S, IsNilsequence ω (G x) → G x = 0) ∧
      ∀ y, ∫ x, tensorPower n (G x) y ∂μ = ∫ x in S, tensorPower n (G x) y ∂μ := by
  have hP := isNilFamily_power (n := n) hG
  have hPm (y) : Measurable fun x => tensorPower n (G x) y := Finset.measurable_prod _ fun i _ => hm _
  have hi (y) : Integrable (fun x => tensorPower n (G x) y) μ :=
    let ⟨C, h⟩ := hP.bounded; .of_bound (hPm y).aestronglyMeasurable C (.of_forall fun x => h x y)
  let S (ω : Curvature p V) : Set X := {x | IsNilsequence ω (G x)} \ {x | G x = 0}
  have hS (ω) : MeasurableSet (S ω) := (hG.measurableSet hm ω).diff hz
  have hd : Pairwise (Function.onFun Disjoint S) := fun ω η h =>
    disjoint_left.2 fun x hx hx' => h (hx.1.unique hx'.1 hx.2)
  have key (ω y) : ∫ x in S ω, tensorPower n (G x) y ∂μ = 0 := by
    obtain ⟨Λ, hΛ, h⟩ := exists_base_power hn ω
    have e (x) : IsNilsequence (powerCurvature n ω) (tensorPower n (G x)) ↔ IsNilsequence ω (G x) :=
      ⟨isNilsequence_of_power hn, isNilsequence_power⟩
    have := hP.component_integral hPm μ hΛ fun x hx => h _ ((e x).1 hx) (hb x ω ((e x).1 hx))
    have z := isNilsequence_zero (powerCurvature n ω)
    rw [← component_nilPart (hP.isAlmostNil hPm μ), z.isNil.nilPart_eq (by simpa using h0),
      z.component_self] at this
    simp only [e] at this
    refine ((congrFun this y).trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (hG.measurableSet hm ω) sdiff_subset fun x hx => ?_)).symm
    simp [show G x = 0 from not_not.1 fun h => hx.2 ⟨hx.1, h⟩, tensorPower, hn.ne']
  have := (Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hS hd).to_subtype
  have hU : MeasurableSet (⋃ ω : {ω | 0 < μ (S ω)}, S ω) := .iUnion fun ω => hS ω
  refine ⟨(⋃ ω : {ω | 0 < μ (S ω)}, S ω)ᶜ, fun ω => (ae_restrict_iff' hU.compl).2 ?_, fun y => ?_⟩
  · obtain h | h := eq_zero_or_pos (μ (S ω))
    · exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun x hx _ h => not_not.1 fun h' => hx ⟨h, h'⟩
    · exact .of_forall fun x hx h1 => not_not.1 fun h2 => hx (mem_iUnion.2 ⟨⟨ω, h⟩, h1, h2⟩)
  · rw [← integral_add_compl hU (hi y), integral_iUnion (fun ω : {ω | 0 < μ (S ω)} => hS ω)
      (fun _ _ h => hd (Subtype.val_injective.ne h)) (hi y).integrableOn]
    simp [key]

end general

variable {d : Type} [Fintype d] {δ : ℚ_[p]} {K : Set ((d → ℚ_[p]) → ℂ)}

theorem areMixtures_of_isHalfFamily (h : IsHalfFamily δ K) : AreMixtures p fun ϑ : K => ϑ.1 := by
  obtain ⟨C, hC, hc, B, h⟩ := h
  choose τ hτ ι κ hι hκ e using fun ϑ : K => h ϑ ϑ.2
  simpa only [← e] using (areMixtures_const ⟨B, hκ⟩).mul
    (areMixtures_theta hc hC hτ (ι := ι) ⟨1, fun x y => by simp [(hι x).norm_eq]⟩ fun x => (hι x).pairing_eq)

theorem areMixtures_power (h : IsHalfFamily δ K) : AreMixtures p fun ϑ : K => tensorPower n ϑ.1 :=
  (AreMixtures.prod (s := .univ) fun i _ => (areMixtures_of_isHalfFamily h).comp
    (LinearMap.proj i : (Fin n → d → ℚ_[p]) →ₗ[ℚ_[p]] d → ℚ_[p]) :)

theorem exists_curvature (h : IsHalfFamily δ K) (ϑ : K) :
    ∃ ω : Curvature p _, IsNilsequence ω ϑ.1 ∧ HasBase (support ω) ω ϑ.1 := by
  obtain ⟨C, hC, -, B, h⟩ := h
  obtain ⟨τ, hτ, ι, κ, hι, -, e⟩ := h ϑ ϑ.2
  refine ⟨thetaCurvature ι, ?_⟩
  rw [funext e, support_thetaCurvature hι.independent]
  exact ⟨(isNilsequence_theta (hC hτ) hι.pairing_eq).const_mul κ, (hasBase_theta (hC hτ) hι.pairing_eq).const_mul κ⟩

theorem tendsto_avg_copy {F : (Fin n → d → ℚ_[p]) → ℂ} (hF : F ∈ powerMixtures d δ n)
    (h0 : Tendsto F (conull _) (𝓝 0)) (o : Fin n) (y : ℕ → Fin n → d → ℚ_[p]) :
    Tendsto (fun k => (folner (d → ℚ_[p]) k).avg fun a => ‖F (y k + Pi.single o a)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨K, hK, μ, _, e⟩ : ∃ K : Set ((d → ℚ_[p]) → ℂ), IsHalfFamily δ K ∧
      ∃ μ : Measure K, IsFiniteMeasure μ ∧ ∀ y, F y = ∫ ϑ, tensorPower n ϑ.1 y ∂μ :=
    let ⟨K, C, hc, hK, h⟩ := hF; ⟨_, isHalfFamily_circled hK, h.exists_measure hc o.pos⟩
  have hM := areMixtures_of_isHalfFamily hK
  choose ω hω hb using exists_curvature hK
  have hG : IsNilFamily p fun ϑ : K => ϑ.1 := ⟨fun ϑ => ⟨_, hω ϑ⟩, hM.bounded, hM.periodic⟩
  have hm (v) : Measurable fun ϑ : K => ϑ.1 v := measurable_subtype_coe.eval
  obtain ⟨S, hS, e'⟩ := exists_nonatomic o.pos hG hm μ (fun ϑ η h => by
    by_cases h0 : ϑ.1 = 0
    · simp +contextual [h0, HasBase, Metric.tendstoUniformly_iff, weyl]
    · exact (hω ϑ).unique h h0 ▸ hb ϑ) (by
    obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq (d → ℚ_[p])
    convert MeasurableSet.iInter fun k => hm (v k) (measurableSet_singleton 0)
    ext ϑ
    rw [mem_iInter]
    exact ⟨fun h k => congrFun h _, fun h =>
      hv.equalizer (hω ϑ).uniformContinuous.continuous continuous_const (funext h)⟩) (h0.congr e)
  obtain ⟨C, hC⟩ := hG.bounded
  convert hG.tendsto_avg_sq hm (μ.restrict S) hS (y · o) (w := fun k ϑ => ∏ i ∈ .erase .univ o, ϑ.1 (y k i))
    (fun k => Finset.measurable_prod _ fun i _ => hm _) ⟨_, fun _ _ => norm_prod_le_pow _ fun _ => hC _ _⟩
    using 6 with k a
  rw [e, e']
  congr 1 with ϑ
  rw [tensorPower, ← Finset.prod_erase_mul _ _ (Finset.mem_univ o)]
  exact congrArg₂ _ (Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]) (by simp)

theorem tendsto_conull_of_avg_sq {Γ : Type} [AddCommGroup Γ] {F : Γ → ℂ}
    (h : ∀ ε > 0, ∃ A : Sample Γ, ∀ y, A.avg (fun a => ‖F (y + a)‖ ^ 2) < ε) : Tendsto F (conull Γ) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => mem_conull.2 fun ε hε => ?_
  refine (h (η ^ 2 * ε) (by positivity)).imp fun A hA y => ?_
  rw [sub_zero]
  refine (A.norm_avg _).trans (le_of_mul_le_mul_left (le_trans ?_ (hA y).le) (pow_pos hη 2))
  rw [← A.avg_const_mul]
  refine A.avg_mono fun i => ?_
  rw [indicator]
  split_ifs with h
  · simpa using pow_le_pow_left₀ hη.le (by simpa using h) 2
  · simp

theorem tendsto_slice {m : ℕ} {F : (Fin (m + n) → d → ℚ_[p]) → ℂ} (hF : F ∈ powerMixtures d δ (m + n))
    (h0 : Tendsto F (conull _) (𝓝 0)) (hn : 0 < n) (x : Fin m → d → ℚ_[p]) :
    Tendsto (fun y => F (Fin.append x y)) (conull _) (𝓝 0) := by
  obtain ⟨o⟩ := Fin.pos_iff_nonempty.1 hn
  have e (y : Fin n → d → ℚ_[p]) (a : d → ℚ_[p]) :
      Fin.append x (y + Pi.single o a) = Fin.append x y + Pi.single (Fin.natAdd m o) a := by
    refine funext (Fin.addCases (fun i => ?_) fun i => by simp [Pi.single_apply])
    have : Fin.castAdd n i ≠ Fin.natAdd m o := by simp [Fin.ext_iff]; omega
    simp [this]
  refine tendsto_conull_of_avg_sq fun ε hε => ?_
  by_contra! h
  choose y hy using fun k => h ((folner (d → ℚ_[p]) k).map fun a => Pi.single o a)
  simp only [Sample.avg_map, e] at hy
  have := tendsto_avg_copy hF h0 (Fin.natAdd m o) fun k => Fin.append x (y k)
  exact (ge_of_tendsto' this hy).not_gt hε

theorem not_ae_tendsto_avg {X Γ : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : ℕ → Sample Γ) (f : ℕ → X → Γ → ℝ) (hm : ∀ k a, Measurable (f k · a)) (h0 : ∀ k x a, 0 ≤ f k x a)
    {η : ℝ} (hη : 0 < η) (h : ∀ k i, 1 / 2 ≤ μ.real {x | η ≤ f k x ((A k).pt i)}) :
    ¬ ∀ᵐ x ∂μ, Tendsto (fun k => (A k).avg (f k x)) atTop (𝓝 0) := fun H => by
  let g (k x a) : ℝ := min η (f k x a)
  have g0 (k x a) : 0 ≤ g k x a := le_min hη.le (h0 k x a)
  have gb (k x a) : ‖g k x a‖ ≤ η := (Real.norm_of_nonneg (g0 k x a)).trans_le (min_le_left _ _)
  have gi (k a) : Integrable (g k · a) μ :=
    .of_bound (measurable_const.min (hm k a)).aestronglyMeasurable η (.of_forall (gb k · a))
  have lim : Tendsto (fun k => ∫ x, (A k).avg (g k x) ∂μ) atTop (𝓝 (∫ _, 0 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => η) (fun k => ((A k).integrable_avg (gi k)).1)
      (integrable_const _) (fun k => .of_forall fun x => (A k).norm_avg_le fun _ => gb _ _ _)
      (H.mono fun x => squeeze_zero (fun k => (A k).le_avg fun _ => g0 _ _ _)
        fun k => (A k).avg_mono fun _ => min_le_right _ _)
  refine (ge_of_tendsto' (b := η * (1 / 2)) lim fun k => ?_).not_gt (by simpa using hη)
  rw [← (A k).avg_integral (gi k)]
  refine (A k).le_avg fun i => le_trans ?_
    (mul_meas_ge_le_integral_of_nonneg (.of_forall (g0 k · _)) (gi k _) η)
  simpa [g, hη] using h k i

theorem half_le_measure {a : Qbar} {H : ℝ} (ha : a ≠ 0) (hH : height a ≤ H) :
    1 / 2 ≤ volume.real {σ : Embedding | Real.exp (-(2 * H + 1)) ^ 2 ≤ ‖σ a‖ ^ 2} := by
  trans volume.real {σ : Embedding | ‖σ a‖ ≤ Real.exp (-(2 * H + 1))}ᶜ
  · rw [probReal_compl_eq_one_sub (measurableSet_le (Embedding.measurable_apply _).norm measurable_const)]
    nlinarith only [(mul_measure_le_height ha (2 * H + 1)).trans hH, (height_nonneg _).trans hH]
  · exact measureReal_mono fun σ h => mem_ofPred.2 (pow_le_pow_left₀ (Real.exp_nonneg _) (le_of_not_ge h) 2)

theorem exists_eq_zero_of_avg {Γ : Type} {A : ℕ → Sample Γ} {a : ℕ → Γ → Qbar} {H : ℝ}
    (h : ∀ᵐ σ : Embedding, Tendsto (fun k => (A k).avg fun y => ‖σ (a k y)‖ ^ 2) atTop (𝓝 0))
    (hH : ∀ k y, height (a k y) ≤ H) : ∃ k i, a k ((A k).pt i) = 0 := by
  by_contra! ha
  refine not_ae_tendsto_avg volume A (fun k (σ : Embedding) y => ‖σ (a k y)‖ ^ 2) (fun k y => ?_)
    (fun _ _ _ => sq_nonneg _) (pow_pos (Real.exp_pos (-(2 * H + 1))) 2) (fun k i => ?_) h
  · exact (Embedding.measurable_apply (a k y)).norm.pow_const 2
  · exact half_le_measure (ha k i) (hH k _)

theorem exists_single_notMem {φ : (Fin n → d → ℚ_[p]) → Qbar} (hφ : FiniteJointHeight φ)
    (hF : ∀ᵐ σ : Embedding, (fun y => σ (φ y)) ∈ powerMixtures d δ n ∧
      Tendsto (fun y => σ (φ y)) (conull _) (𝓝 0)) (o : Fin n) {Z : Set (Fin n → d → ℚ_[p])}
    (hZ : IsLimitOfTranslates Z {y | φ y ≠ 0}) : ∃ v, Pi.single o v ∉ Z := by
  by_contra! hv
  obtain ⟨t, ht⟩ := hZ
  choose j hj using fun k => (eventually_all.2 fun i => ht (Pi.single o ((folner (d → ℚ_[p]) k).pt i))).exists
  obtain ⟨H, hH⟩ := hφ.exists_height_le
  replace hF := hF.mono fun σ h => tendsto_avg_copy h.1 h.2 o fun k => t (j k)
  obtain ⟨k, i, h⟩ := exists_eq_zero_of_avg hF fun _ _ => hH _
  exact (hj k i).2 (hv _) h

end MainClauses.AnabelianReciprocity.Forms.Theta.Tower
