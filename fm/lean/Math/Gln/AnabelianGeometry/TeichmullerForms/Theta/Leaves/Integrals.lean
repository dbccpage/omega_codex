import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.BesselInequality
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Series

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
open Filter Holomorphic MeasureTheory Siegel Siegel.Theta Submodule
open scoped BoundedContinuousFunction Kronecker

variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

theorem exists_hasSum_integral {X L : Type} [MetricSpace X] [Countable L] [Nonempty L] (leaf : Y → L) {ρ : Y → X → ℂ}
    (hc : ∀ t, Continuous (ρ t)) (hm : ∀ x, Measurable (ρ · x)) {C : ℝ} (hC : ∀ t x, ‖ρ t x‖ ≤ C) :
    ∃ (f : L → X →ᵇ ℂ) (F : X →ᵇ ℂ), HasSum f F ∧ (fun x => ∫ t, ρ t x ∂μ) = F ∧
      ∀ l a b x y, (∀ t, leaf t = l → a * ρ t x = b * ρ t y) → a * f l x = b * f l y := by
  classical
  obtain ⟨s, hs⟩ := exists_surjective_nat L
  have H (t) : ∃ k, t ∈ toMeasurable μ {t | leaf t = s k} :=
    (hs (leaf t)).imp fun k h => subset_toMeasurable _ _ h.symm
  let S (l : L) := (fun t => s (Nat.find (H t))) ⁻¹' {l}
  have hS (l) : MeasurableSet (S l) :=
    measurable_find H (fun _ => measurableSet_toMeasurable _ _) (.of_discrete (s := s ⁻¹' {l}))
  have hd : Pairwise (Function.onFun Disjoint S) := pairwise_disjoint_fiber _
  let f (l) : X →ᵇ ℂ := .ofNormedAddCommGroup (fun x => ∫ t in S l, ρ t x ∂μ)
    (continuous_of_dominated (fun x => (hm x).aestronglyMeasurable) (fun x => .of_forall (hC · x))
      (integrable_const C) (.of_forall hc)) (|C| * μ.real (S l))
    fun x => norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun t _ => (hC t x).trans (le_abs_self C)
  have : Summable fun l => μ.real (S l) :=
    ENNReal.summable_toReal (measure_iUnion (μ := μ) hd hS ▸ measure_ne_top _ _)
  obtain ⟨F, hF⟩ : Summable f := (this.mul_left |C|).of_norm_bounded fun l =>
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
  refine ⟨f, F, hF, funext fun x => .trans ?_ ((hasSum_integral_iUnion (μ := μ) hS hd
    (Integrable.of_bound (hm x).aestronglyMeasurable C (.of_forall (hC · x)))).unique
      (hF.mapL (BoundedContinuousFunction.evalCLM ℂ x))), fun l a b x y h => ?_⟩
  · rw [show ⋃ l, S l = .univ from Set.iUnion_eq_univ_iff.2 fun t => ⟨_, rfl⟩, setIntegral_univ]
  simp only [f, BoundedContinuousFunction.coe_ofNormedAddCommGroup, ← integral_const_mul]
  refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (t := toMeasurable μ {t | leaf t = l}) ?_ ?_)
  · rintro t rfl
    exact Nat.find_spec (H t)
  rw [Measure.restrict_toMeasurable (measure_ne_top _ _)]
  exact (ae_restrict_iff (measurableSet_eq_fun ((hm x).const_mul a) ((hm y).const_mul b))).2 (.of_forall h)

variable {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}

variable (n) in
def powerTheta (β : Matrix.symplecticGroup d ℚ) (τ : Matrix d d ℂ) : Copies d n → ℂ :=
  realTheta (τ ⊗ₖ 1) ∘ ratAct (diagonalHom _ β)⁻¹

theorem powerTheta_one (τ : Matrix d d ℂ) : powerTheta n 1 τ = realTheta (τ ⊗ₖ 1) := by
  ext x
  simp [powerTheta]

variable [Nonempty d] (hn : threshold d < n)
include hn

theorem integral_mem_span {β : Y → Matrix.symplecticGroup d ℚ} {τ : Y → Matrix d d ℂ} {κ : Y → ℂ}
    (hτ : ∀ t, τ t ∈ upperHalfSpace d) (hm : ∀ x, Measurable fun t => κ t * powerTheta (n + 1) (β t) (τ t) x) {C : ℝ}
    (hC : ∀ t x, ‖κ t * powerTheta (n + 1) (β t) (τ t) x‖ ≤ C) {F : Copies d (n + 1) → ℂ}
    (hF : F = fun x => ∫ t, κ t * powerTheta (n + 1) (β t) (τ t) x ∂μ) {N : ℕ} (hN : 0 < N) (hl : HasLevel N F)
    (hθ : ∀ t, ∃ τ ∈ upperHalfSpace _, ∃ G ∈ thetaSpan τ, F = G ∘ ratAct (diagonalHom _ (β t))⁻¹) :
    F ∈ span ℂ {g | ∃ t, ∃ τ ∈ upperHalfSpace d, g = powerTheta (n + 1) (β t) τ} := by
  obtain ⟨f, F', h, e, hrel⟩ := exists_hasSum_integral μ (fun t => (β t : Leaf d)) (hm := hm) (hC := hC)
    (ρ := fun t x => κ t * powerTheta (n + 1) (β t) (τ t) x) fun t =>
    continuous_const.mul ((continuous_realTheta (Half.kronecker_one_mem _ (hτ t))).comp (LinearMap.continuous_on_pi _))
  obtain rfl := hF.trans e
  have hf (l : Leaf d) : InLeaf (diagonalHom _ l.out) (f l) := fun v x => hrel l _ _ _ _ <| by
    rintro t rfl
    simp only [mul_left_comm _ (κ t)]
    exact congrArg _ ((inLeaf_realTheta _ _).out v x)
  rw [← h.tsum_eq, tsum_eq_sum' (finite_support_of_hasLevel hn hf h hN hl).coe_toFinset.ge,
    BoundedContinuousFunction.coe_sum]
  refine sum_mem fun l hl => ?_
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 ((Set.Finite.mem_toFinset _).1 hl)
  obtain ⟨t, rfl⟩ : ∃ t, (β t : Leaf d) = l := by
    by_contra! H
    exact hx (by simpa using hrel l 1 0 x x fun t ht => (H t ht).elim)
  obtain ⟨τ', hτ', G, hG, e⟩ := hθ t
  obtain ⟨c, hc⟩ := exists_eq_mul_realTheta hn hf h hτ' hG e
  have h0 : c ≠ 0 := left_ne_zero_of_mul (hc x ▸ hx)
  have : IsSymmetric (f (β t)) := fun σ ε x => mul_left_cancel₀ one_ne_zero <| hrel _ _ _ _ _ fun t _ => by
    rw [powerTheta, ← map_inv, (isSymmetric_realTheta _).comp _ σ ε x]
  have : IsSymmetric (realTheta τ') := fun σ ε x => by simpa [hc, h0] using this.comp (β t) σ ε x
  obtain ⟨τ₀, hτ₀, rfl⟩ := this.exists_eq_kronecker hτ' 0
  rw [show ⇑(f (β t)) = c • powerTheta _ (β t) τ₀ from funext hc]
  exact smul_mem _ c (subset_span ⟨t, τ₀, hτ₀, rfl⟩)

theorem powerTheta_notMem_span {τ₀ : Matrix d d ℂ} (h₀ : τ₀ ∈ upperHalfSpace d) : powerTheta (n + 1) 1 τ₀ ∉
    span ℂ {g | ∃ β, ∃ τ ∈ upperHalfSpace d, (β ∈ thetaGroup d → β = 1 ∧ τ ≠ τ₀) ∧ g = powerTheta (n + 1) β τ} := by
  classical
  let o : Leaf d := (1 : Matrix.symplecticGroup d ℚ)
  let P (g : Copies d (n + 1) → ℂ) (f : Leaf d → Copies d (n + 1) →ᵇ ℂ) : Prop :=
    (∀ l, f l ∈ leafSpace (diagonalHom _ l.out)) ∧ ∃ F, HasSum f F ∧ F = g
  have hP (β : Matrix.symplecticGroup d ℚ) {τ} (hτ : τ ∈ upperHalfSpace d) :
      ∃ θ, P (powerTheta _ β τ) (Pi.single (β : Leaf d) θ) ∧ ⇑θ = powerTheta _ β τ := by
    obtain ⟨θ, hθ, e⟩ := exists_coe_eq_realTheta (diagonalHom (Fin (n + 1)) β) (Half.kronecker_one_mem _ hτ)
    refine ⟨θ, ⟨fun l => ?_, θ, hasSum_pi_single _ _, e⟩, e⟩
    obtain rfl | h := eq_or_ne l β
    · rw [Pi.single_eq_same]
      exact InLeaf.out hθ
    · simp [h]
  intro h
  obtain ⟨f, ⟨hf, F, hF, e⟩, ho⟩ : ∃ f, P (powerTheta _ 1 τ₀) f ∧
      ⇑(f o) ∈ span ℂ (realTheta '' (upperHalfSpace _ \ {τ₀ ⊗ₖ 1})) := by
    generalize powerTheta (n + 1) 1 τ₀ = g at h
    induction h using span_induction with
    | zero => exact ⟨0, ⟨fun _ => zero_mem _, 0, hasSum_zero, rfl⟩, zero_mem _⟩
    | add _ _ _ _ h h' =>
      obtain ⟨f, ⟨hf, F, hF, rfl⟩, ho⟩ := h
      obtain ⟨f', ⟨hf', F', hF', rfl⟩, ho'⟩ := h'
      exact ⟨f + f', ⟨fun l => add_mem (hf l) (hf' l), _, hF.add hF', rfl⟩, add_mem ho ho'⟩
    | smul c _ _ h =>
      obtain ⟨f, ⟨hf, F, hF, rfl⟩, ho⟩ := h
      exact ⟨c • f, ⟨fun l => smul_mem _ c (hf l), _, hF.const_smul c, rfl⟩, smul_mem _ c ho⟩
    | mem g h =>
      obtain ⟨β, τ, hτ, hβ, rfl⟩ := h
      obtain ⟨θ, hθ, e⟩ := hP β hτ
      refine ⟨_, hθ, ?_⟩
      obtain h | h := eq_or_ne o β
      · obtain ⟨rfl, hne⟩ := hβ (by simpa using QuotientGroup.eq.1 h)
        rw [Pi.single_eq_same, e, powerTheta_one]
        exact subset_span ⟨_, ⟨Half.kronecker_one_mem _ hτ, fun h => hne (Matrix.ext fun i j => by
          simpa using congrFun₂ (Set.mem_singleton_iff.1 h) (i, 0) (j, 0))⟩, rfl⟩
      · simp [h]
  obtain ⟨θ, ⟨hf', F', hF', e'⟩, hθ⟩ := hP 1 h₀
  obtain rfl := DFunLike.coe_injective (e.trans e'.symm)
  have H (l) := sub_mem (hf l) (hf' l)
  have := InLeaf.eq_zero (H o) (map_eq_zero_of_hasSum (fun _ _ => isUnitary_toHilbert _) hn H (hF.sub hF') (by simp) o)
  rw [sub_eq_zero.1 this, Pi.single_eq_same, hθ, powerTheta_one] at ho
  exact linearIndepOn_realTheta.notMem_span (Half.kronecker_one_mem _ h₀) ho

end MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
