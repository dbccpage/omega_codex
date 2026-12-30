import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Integrals
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Coordinates
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Transformation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
open Filter Holomorphic MeasureTheory Nil Siegel Submodule Topology

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] {δ : ℚ_[p]} {c n : ℕ} {τ : Matrix d d ℂ}
  {ι : (d → ℚ_[p]) →ₗ[ℚ_[p]] d ⊕ d → ℚ_[p]} {ϑ : (d → ℚ_[p]) → ℂ}

theorem ratAct_one_comp : ratAct 1⁻¹ ∘ₗ ι = ι := LinearMap.ext (by simp)

theorem exists_normal_form (hι : IsHalf δ ι) (h : IsHalfTheta δ ϑ) (hω : IsNilsequence (thetaCurvature ι) ϑ) :
    ∃ β, ∃ τ ∈ upperHalfSpace d, ∃ κ, (ϑ = fun y => κ * theta τ ((ratAct β⁻¹ ∘ₗ ι) y)) ∧ IsHalf δ (ratAct β⁻¹ ∘ₗ ι) ∧
      thetaCurvature (ratAct β⁻¹ ∘ₗ ι) = thetaCurvature ι ∧ (β ∈ thetaGroup d → β = 1) := by
  by_cases H : ∃ τ ∈ upperHalfSpace d, ∃ κ, ϑ = fun y => κ * theta τ (ι y)
  · exact ⟨1, by simpa only [ratAct_one_comp, hι, implies_true, and_true] using H⟩
  obtain ⟨τ, hτ, ι', κ, hι', e⟩ := h
  obtain rfl := funext e
  have hc := ((isNilsequence_theta hτ hι'.pairing_eq).const_mul κ).unique hω
    fun h => H ⟨τ, hτ, 0, h.trans (by ext; simp)⟩
  obtain ⟨β, rfl⟩ := exists_eq_ratAct hι.independent hι'.independent hc
  refine ⟨β, τ, hτ, κ, rfl, hι', hc, fun ⟨u, hu, e⟩ => H.elim ?_⟩
  obtain ⟨hτ', κ', h0, -, -, h⟩ := transformation p d u hu τ hτ
  have (y : d ⊕ d → ℚ_[p]) : (u.map (↑)).mulVec y = ratAct β y := by
    ext k
    simp [ratAct_apply, e, Matrix.mulVec, dotProduct]
  refine ⟨_, hτ', κ / κ', funext fun y => ?_⟩
  specialize h (ratAct β⁻¹ (ι y))
  rw [this, ratAct_ratAct, mul_inv_cancel, ratAct_one] at h
  simp [h, field]

variable (ι n) in
theorem hasRealForm_tensorPower (β : Matrix.symplecticGroup d ℚ) (hτ : τ ∈ upperHalfSpace d) (κ : ℂ) :
    HasRealForm (powerMap ι n) (tensorPower n fun y => κ * theta τ ((ratAct β⁻¹ ∘ₗ ι) y)) (κ ^ n • powerTheta n β τ) := by
  rw [tensorPower_theta hτ, powerMap_ratAct]
  exact hasRealForm_smul (hasRealForm_of_ratAct (hasRealForm_theta _ (Half.kronecker_one_mem _ hτ))) _

omit [DecidableEq d] in
theorem isSection_powerMap {ι' : (d → ℚ_[p]) →ₗ[ℚ_[p]] d ⊕ d → ℚ_[p]} {F} (h : IsSection (powerMap ι n) F)
    (hι : IsHalf δ ι') (e : thetaCurvature ι' = thetaCurvature ι) : IsSection (powerMap ι' n) F :=
  isSection_of_curvature h (isLagrangian_powerMap hι n).pairing_eq (isLagrangian_powerMap hι n).independent
    (by rw [thetaCurvature_powerMap, e, thetaCurvature_powerMap])

omit [DecidableEq d] in
theorem exists_isSection (h : IsHalfTheta δ ϑ) (n : ℕ) :
    ∃ ι : (d → ℚ_[p]) →ₗ[ℚ_[p]] _, IsHalf δ ι ∧ IsSection (powerMap ι n) (tensorPower n ϑ) :=
  let ⟨_, hτ, ι, κ, hι, e⟩ := h
  ⟨ι, hι, funext e ▸ isSection_tensorPower hι hτ κ⟩

theorem sum_component_eq_zero {U I : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [Fintype I] {F : I → U → ℂ}
    {a : I → ℂ} (hF : ∀ i, IsNil p (F i)) (h : Tendsto (fun y => ∑ i, a i * F i y) (conull U) (𝓝 0))
    (ω : Curvature p U) : ∑ i, a i • component ω (F i) = 0 := by
  have z := isNilsequence_zero ω
  have (s : Finset I) : IsAlmostNil p (fun y => ∑ i ∈ s, a i * F i y) ∧
      component ω (fun y => ∑ i ∈ s, a i * F i y) = ∑ i ∈ s, a i • component ω (F i) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨z.isNil.isAlmostNil, z.component_self⟩
    | cons i s _ ih =>
      have := ((isNilsequence_const (a i)).isNil.mul (hF i)).isAlmostNil
      simp only [Finset.sum_cons]
      rw [component_add this ih.1, ih.2, component_mul (isNilsequence_const _) (hF i).isAlmostNil, sub_zero]
      exact ⟨this.add ih.1, rfl⟩
  rw [← (this _).2, ← component_nilPart (this _).1, z.isNil.nilPart_eq (by simpa using h)]
  exact z.component_self

theorem independentPowers [Nonempty d] (hn : threshold d < n) : IndependentPowers d δ (n + 1) := by
  classical
  refine fun I _ ϑ a hϑ hne h => funext fun o => by_contra fun ha : a o ≠ 0 => ?_
  obtain ⟨⟨τ₀, h₀, ι, κ₀, hι, e⟩, h0⟩ := hϑ o
  have hκ : κ₀ ≠ 0 := fun h => h0 (funext fun y => by simp [e, h])
  choose ι' _ hs using fun i => exists_isSection (hϑ i).1 (n + 1)
  have h := sum_component_eq_zero (fun i => (hs i).3.isNil) h (thetaCurvature (powerMap ι (n + 1)))
  have so := isSection_tensorPower (n := n + 1) hι h₀ κ₀
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), funext e, so.3.component_self] at h
  have hS := powerTheta_notMem_span hn h₀
  generalize eS : span ℂ (_ : Set (Copies d (n + 1) → ℂ)) = S at hS
  obtain ⟨f, hf, hr⟩ : ∃ f ∈ S, HasRealForm (powerMap ι (n + 1))
      (∑ i ∈ Finset.univ.erase o, a i • component (thetaCurvature (powerMap ι (n + 1))) (tensorPower _ (ϑ i))) f := by
    refine Finset.sum_induction _ (fun F => ∃ f ∈ S, HasRealForm (powerMap ι (n + 1)) F f)
      (fun _ _ ⟨f, hf, h⟩ ⟨g, hg, h'⟩ => ⟨_, add_mem hf hg, hasRealForm_add h h'⟩) ⟨0, zero_mem _, hasRealForm_zero⟩
      fun i hi => ?_
    obtain hc | hc := ne_or_eq (thetaCurvature (powerMap ι (n + 1))) (thetaCurvature (powerMap (ι' i) _))
    · exact ⟨0, zero_mem _, by simpa only [(hs i).3.component_of_ne hc, smul_zero] using hasRealForm_zero⟩
    obtain ⟨β, τ, hτ, κ, e', -, -, hβ⟩ := exists_normal_form hι (hϑ i).1
      (Tower.isNilsequence_of_power n.succ_pos (by rw [← thetaCurvature_powerMap, hc]; exact (hs i).3))
    rw [hc, (hs i).3.component_self, e', ← eS]
    refine ⟨_, smul_mem _ _ (smul_mem _ _ (subset_span ⟨β, τ, hτ, fun h => ⟨hβ h, fun h' => ?_⟩, rfl⟩)),
      hasRealForm_smul (hasRealForm_tensorPower _ ι β hτ κ) _⟩
    exact Finset.ne_of_mem_erase hi (hne i o (κ / κ₀) (funext fun y => by simp [e, e', hβ h, h', field]))
  have := hasRealForm_add (hasRealForm_smul (hasRealForm_tensorPower (n + 1) ι 1 h₀ κ₀) (a o)) hr
  rw [ratAct_one_comp, h] at this
  rw [eq_neg_of_add_eq_zero_right (realForm_unique so.2 this hasRealForm_zero)] at hf
  exact hS (by simpa [smul_mem_iff, ha, hκ] using hf)

structure IsClassIntegral (δ : ℚ_[p]) (c : ℕ) (ι : (d → ℚ_[p]) →ₗ[ℚ_[p]] d ⊕ d → ℚ_[p])
    (F : (Fin n → d → ℚ_[p]) → ℂ) : Prop where
  isHalf : IsHalf δ ι
  isSection : IsSection (powerMap ι n) F
  integral : ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (_ : IsFiniteMeasure μ) (ϑ : Y → (d → ℚ_[p]) → ℂ),
    (∀ y, Measurable fun t => tensorPower n (ϑ t) y) ∧ (∃ C, ∀ t y, ‖tensorPower n (ϑ t) y‖ ≤ C) ∧
    (∀ t, IsHalfTheta δ (ϑ t) ∧ IsHomogeneous δ c (ϑ t) ∧ IsNilsequence (thetaCurvature ι) (ϑ t)) ∧
    F = fun y => ∫ t, tensorPower n (ϑ t) y ∂μ

theorem exists_isClassIntegral (hn : 0 < n) {F : (Fin n → d → ℚ_[p]) → ℂ} (h : IsThetaIntegral δ c F) {ω : Curvature p _}
    (h0 : component ω F ≠ 0) : ∃ ι, IsClassIntegral δ c ι (component ω F) := by
  obtain ⟨K, -, hK, hh, μ, _, e⟩ := h
  obtain rfl := funext e
  have hϑ (ϑ : K) : IsHalfTheta δ ϑ.1 :=
    let ⟨_, hC, _, _, h⟩ := hK; let ⟨τ, hτ, ι, κ, hι, _, e⟩ := h _ ϑ.2; ⟨τ, hC hτ, ι, κ, hι, e⟩
  choose ι hι hs using fun ϑ => exists_isSection (hϑ ϑ) n
  have hM := Tower.areMixtures_power (n := n) hK
  have hN : IsNilFamily p fun ϑ : K => tensorPower n ϑ.1 := ⟨fun ϑ => ⟨_, (hs ϑ).3⟩, hM.bounded, hM.periodic⟩
  have hm (y) : Measurable fun ϑ : K => tensorPower n ϑ.1 y :=
    Finset.measurable_prod _ fun i _ => (measurable_pi_apply _).comp measurable_subtype_coe
  have hb (ϑ : K) (h : IsNilsequence ω (tensorPower n ϑ.1)) : HasBase (support ω) ω (tensorPower n ϑ.1) := by
    by_cases h0 : tensorPower n ϑ.1 = 0
    · exact h0 ▸ hasBase_zero _ _
    rw [h.unique (hs ϑ).3 h0, support_thetaCurvature (hs ϑ).2]
    exact (hs ϑ).4
  have e := hN.component_integral hm μ (countable_support ω) hb
  obtain ⟨y, hy⟩ := Function.ne_iff.1 (e ▸ h0)
  obtain ⟨ϑ, h, hy⟩ := exists_ne_zero_of_setIntegral_ne_zero hy
  have hω := IsNilsequence.unique h (hs ϑ).3 (Function.ne_iff.2 ⟨y, hy⟩)
  refine ⟨ι ϑ, hι ϑ, ⟨(hs ϑ).1, (hs ϑ).2, hω ▸ isNilsequence_component _ _, ?_⟩,
    {ϑ : K | IsNilsequence ω (tensorPower n ϑ.1)}, inferInstance, μ.comap (↑), inferInstance, (·.1.1),
    fun y => (hm y).comp measurable_subtype_coe, hM.bounded.imp fun _ h t => h t.1,
    fun t => ⟨hϑ _, hh _ t.1.2, Tower.isNilsequence_of_power hn ?_⟩,
    e.trans (funext fun y => (integral_subtype_comap (hN.measurableSet hm ω) _).symm)⟩
  · rw [← support_thetaCurvature (hs ϑ).2, ← hω]
    exact hN.hasBase_component hm μ (countable_support ω) hb
  · rw [← thetaCurvature_powerMap, ← hω]
    exact t.2

namespace IsClassIntegral

theorem even {F : (Fin n → d → ℚ_[p]) → ℂ} (h : IsClassIntegral δ c ι F) (y) : F (-y) = F y := by
  obtain ⟨Y, _, μ, _, ϑ, -, -, hϑ, rfl⟩ := h.integral
  refine congrArg _ (funext fun t => ?_)
  obtain ⟨τ, -, ι, κ, -, e⟩ := (hϑ t).1
  simp [tensorPower, e, theta_neg]

theorem apply_smul {F : (Fin n → d → ℚ_[p]) → ℂ} (h : IsClassIntegral δ c ι F) (y) : F (δ • y) =
    ∑ a : Fin n → d → Fin (p ^ δ.valuation.toNat), ((c : ℂ) ^ n)⁻¹ * F (y + fun l i => (a l i : ℕ) / δ) := by
  obtain ⟨Y, _, μ, _, ϑ, hm, ⟨C, hC⟩, hϑ, rfl⟩ := h.integral
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun _ _ => .of_bound (hm _).aestronglyMeasurable C (.of_forall (hC · _)),
    ← integral_const_mul]
  refine congrArg _ (funext fun t => ?_)
  have := Finset.univ.prod_congr rfl fun l _ => (hϑ t).2.1.sum_eq (y l)
  rw [Fintype.prod_sum] at this
  simp [tensorPower, this, Finset.prod_mul_distrib, (hϑ t).2.1.pos.ne']

theorem mem_span [Nonempty d] (hn : threshold d < n) {F : (Fin (n + 1) → d → ℚ_[p]) → ℂ} (h : IsClassIntegral δ c ι F)
    (hθ : ∀ ι : (d → ℚ_[p]) →ₗ[ℚ_[p]] d ⊕ d → ℚ_[p], IsHalf δ ι → IsSection (powerMap ι (n + 1)) F →
      IsThetaFunction (powerMap ι (n + 1)) F) :
    F ∈ span ℂ (tensorPower (n + 1) '' {ϑ | IsHalfTheta δ ϑ}) := by
  obtain ⟨hι, hs, Y, _, μ, _, ϑ, hm, ⟨C, hC⟩, hϑ, eF⟩ := h
  choose β τ hτ κ e hβ hω _ using fun t => exists_normal_form hι (hϑ t).1 (hϑ t).2.2
  obtain rfl := funext e
  obtain ⟨hm, hC, hr⟩ := hasRealForm_integral hs.2 μ (fun t => hasRealForm_tensorPower _ ι (β t) (hτ t) (κ t)) hm hC
  obtain ⟨-, -, f, -, hf, N, hN, hl, -⟩ := hθ ι hι hs
  have := integral_mem_span μ hn (κ := (κ · ^ (n + 1))) hτ hm hC (realForm_unique hs.2 hf (eF ▸ hr)) hN hl fun t => by
    obtain ⟨τ, hτ, G, hG, h, -⟩ := hθ _ (hβ t) (isSection_powerMap hs (hβ t) (hω t))
    rw [powerMap_ratAct] at h
    exact ⟨τ, hτ, G, hG, realForm_unique hs.2 hf (hasRealForm_of_ratAct h)⟩
  suffices ∃ G ∈ span ℂ (tensorPower (n + 1) '' {ϑ | IsHalfTheta δ ϑ}),
      IsSection (powerMap ι _) G ∧ HasRealForm (powerMap ι _) G f from
    let ⟨G, hG, h, h'⟩ := this; eq_of_hasRealForm h hs h' hf ▸ hG
  clear hf hl
  induction this using span_induction with
  | zero => exact ⟨0, zero_mem _, by simpa using isSection_smul hs 0, hasRealForm_zero⟩
  | add _ _ _ _ h h' =>
    obtain ⟨G, hG, h1, h2⟩ := h
    obtain ⟨G', hG', h1', h2'⟩ := h'
    exact ⟨_, add_mem hG hG', isSection_add h1 h1', hasRealForm_add h2 h2'⟩
  | smul c _ _ h =>
    obtain ⟨G, hG, h1, h2⟩ := h
    exact ⟨_, smul_mem _ c hG, isSection_smul h1 c, hasRealForm_smul h2 c⟩
  | mem g h =>
    obtain ⟨t, τ, hτ, rfl⟩ := h
    exact ⟨_, subset_span ⟨_, ⟨τ, hτ, _, 1, hβ t, fun _ => rfl⟩, rfl⟩,
      isSection_powerMap (isSection_tensorPower (hβ t) hτ 1) hι (hω t).symm,
      by simpa only [one_pow, one_smul] using hasRealForm_tensorPower (n + 1) ι (β t) hτ 1⟩

end IsClassIntegral

end MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
