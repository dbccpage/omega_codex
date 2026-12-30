import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section abs
variable {E : Type} [NormedAddCommGroup E] {Z : Type} [Zero Z]

def IsUniformlyLocallyConstantBounded (Ψ : E → Z) : Prop := (∃ δ > 0, ∀ x x', dist x x' < δ → Ψ x = Ψ x') ∧ ∃ R, 0 ≤ R ∧ ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ R

theorem uniformlyLocallyConstant_of_aux {Ψ : E → Z} (h1 : IsLocallyConstant Ψ) (h2 : HasCompactSupport Ψ) : IsUniformlyLocallyConstantBounded Ψ := by
  constructor
  · obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := fun z : Z => Ψ ⁻¹' {z}) h2
      (fun z => h1.isOpen_fiber z) (fun x _ => Set.mem_iUnion.2 ⟨Ψ x, rfl⟩)
    have key : ∀ x ∈ tsupport Ψ, ∀ x', dist x' x < δ → Ψ x' = Ψ x := by
      intro x hx x' hd
      obtain ⟨z, hz⟩ := h x hx
      have a : Ψ x = z := hz (Metric.mem_ball_self hδ)
      have b : Ψ x' = z := hz hd
      rw [a, b]
    refine ⟨δ, hδ, fun x x' hd => ?_⟩
    by_cases hx : x ∈ tsupport Ψ
    · exact (key x hx x' (by rwa [dist_comm])).symm
    · by_cases hx' : x' ∈ tsupport Ψ
      · exact key x' hx' x hd
      · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx']
  · obtain ⟨R, hR⟩ := h2.isBounded.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _, fun x hx => le_max_of_le_left (by simpa using hR (subset_tsupport _ hx))⟩

theorem isLocallyConstant_and_hasCompactSupport_of_ul [ProperSpace E] {Ψ : E → Z} (h : IsUniformlyLocallyConstantBounded Ψ) : IsLocallyConstant Ψ ∧ HasCompactSupport Ψ := by
  obtain ⟨⟨δ, hδ, h1⟩, R, -, h2⟩ := h
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx => by simpa using h2 x hx⟩
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy using h1 y x hy

theorem fin_img {X : Type} [TopologicalSpace X] {Y : Type} {f : X → Y} (h1 : IsLocallyConstant f) {s : Set X} (hs : IsCompact s) :
    (f '' s).Finite := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  have := (h1.comp_continuous (continuous_subtype_val : Continuous (Subtype.val : s → X))).range_finite
  refine this.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem fin_range {Ψ : E → Z} (h1 : IsLocallyConstant Ψ) (h2 : HasCompactSupport Ψ) : (Set.range Ψ).Finite := by
  refine ((fin_img h1 h2).union (Set.finite_singleton 0)).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ tsupport Ψ
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr (image_eq_zero_of_notMem_tsupport hx)

theorem split [ProperSpace E] {Y : Type} (G : E → Y → ℂ) (h : IsUniformlyLocallyConstantBounded G) : ∃ (N : ℕ) (A : Fin N → E → ℂ) (x : Fin N → E),
    (∀ r, IsUniformlyLocallyConstantBounded (A r)) ∧ ∀ a d, G a d = ∑ r, A r a * G (x r) d := by
  have hf := fin_range (isLocallyConstant_and_hasCompactSupport_of_ul h).1 (isLocallyConstant_and_hasCompactSupport_of_ul h).2
  set s : Finset (Y → ℂ) := hf.toFinset.erase 0 with hs
  have hm : ∀ φ : s, ∃ x, G x = φ.1 := fun φ => hf.mem_toFinset.1 (Finset.mem_of_mem_erase φ.2)
  choose x hx using hm
  refine ⟨s.card, fun r a => if G a = (s.equivFin.symm r).1 then 1 else 0, fun r => x (s.equivFin.symm r), fun r => ?_, fun a d => ?_⟩
  · obtain ⟨⟨δ, hδ, h1⟩, R, hR, h2⟩ := h
    refine ⟨⟨δ, hδ, fun y y' hd => by simp only [h1 y y' hd]⟩, R, hR, fun y hy => h2 y ?_⟩
    by_cases e : G y = (s.equivFin.symm r).1
    · rw [e]; exact Finset.ne_of_mem_erase (s.equivFin.symm r).2
    · simp [e] at hy
  · rw [Equiv.sum_comp s.equivFin.symm (fun φ : s => (if G a = φ.1 then (1 : ℂ) else 0) * G (x φ) d)]
    simp only [hx]
    rw [Finset.sum_coe_sort s (fun φ => (if G a = φ then (1 : ℂ) else 0) * φ d)]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    split_ifs with hh
    · rfl
    · have : G a = 0 := by
        by_contra h0
        exact hh (Finset.mem_erase.2 ⟨h0, hf.mem_toFinset.2 ⟨a, rfl⟩⟩)
      rw [this]; rfl
end abs

section mat
variable {K : Type} [NormedField K] {n i l : ℕ}

theorem ent_le (x : Mx n K) (a b : Fin n) : ‖x a b‖ ≤ ‖x‖ := (norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)

theorem mul_le (g : Matrix (Fin n) (Fin n) K) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ a b, ‖g a b‖ ≤ C) (x : Mx n K) :
    ‖of.symm (g * of x)‖ ≤ (n + 1) * C * ‖x‖ := by
  have h0 : 0 ≤ (n + 1) * C * ‖x‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun a => (pi_norm_le_iff_of_nonneg h0).2 fun b => ?_
  show ‖(g * of x) a b‖ ≤ _
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c, ‖g a c * of x c b‖ ≤ ∑ _c : Fin n, C * ‖x‖ := Finset.sum_le_sum fun c _ => by
        rw [norm_mul]; exact mul_le_mul (hg a c) (ent_le x c b) (norm_nonneg _) hC
    _ = n * (C * ‖x‖) := by simp
    _ ≤ (n + 1) * C * ‖x‖ := by nlinarith [mul_nonneg hC (norm_nonneg x)]

theorem mul_sub' (g : Matrix (Fin n) (Fin n) K) (x x' : Mx n K) :
    of.symm (g * of x) - of.symm (g * of x') = of.symm (g * of (x - x')) := by
  have : (of (x - x') : Matrix (Fin n) (Fin n) K) = of x - of x' := rfl
  rw [this, Matrix.mul_sub]; rfl

theorem lt_mul (g κ : GL (Fin n) K) (Ψ : Mx n K → ℂ) : lt (g * κ) Ψ = lt κ (lt g Ψ) := by
  funext x
  show Ψ ((g * κ).val * of x) = Ψ (g.val * (κ.val * of x))
  rw [Units.val_mul, Matrix.mul_assoc]

theorem inv_mul' (g : GL (Fin n) K) (x : Mx n K) : of.symm (g.inv * of (of.symm (g.val * of x))) = x := by
  show g.inv * (g.val * of x) = of x
  rw [← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]

theorem ul_lt_of_bn_one {Ψ : Mx n K → ℂ} (h : IsUniformlyLocallyConstantBounded Ψ) (κ : GL (Fin n) K) (hκ : HasEntriesBoundedBy 1 κ) : IsUniformlyLocallyConstantBounded (lt κ Ψ) := by
  obtain ⟨⟨δ, hδ, h1⟩, R, hR, h2⟩ := h
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨⟨δ / (n + 1), by positivity, fun x x' hd => h1 _ _ ?_⟩, (n + 1) * 1 * R, by positivity, fun x hx => ?_⟩
  · show dist (of.symm (κ.val * of x)) (of.symm (κ.val * of x')) < δ
    rw [dist_eq_norm, mul_sub']
    refine (mul_le κ.val 1 zero_le_one (fun a b => (hκ a b).1) _).trans_lt ?_
    rw [dist_eq_norm, lt_div_iff₀ hn] at hd
    linarith
  · have := mul_le κ.inv 1 zero_le_one (fun a b => (hκ a b).2) (of.symm (κ.val * of x))
    rw [inv_mul'] at this
    exact this.trans (mul_le_mul_of_nonneg_left (h2 _ hx) (by positivity))

theorem ul_comp_transpose {Ψ : Mx n K → ℂ} (h : IsUniformlyLocallyConstantBounded Ψ) : IsUniformlyLocallyConstantBounded (fun x : Mx n K => Ψ fun a b => x b a) := by
  obtain ⟨⟨δ, hδ, h1⟩, R, hR, h2⟩ := h
  refine ⟨⟨δ, hδ, fun x x' hd => h1 _ _ ?_⟩, R, hR, fun x hx => ?_⟩
  · refine (dist_pi_lt_iff hδ).2 fun a => (dist_pi_lt_iff hδ).2 fun b => ?_
    exact ((dist_le_pi_dist (x b) (x' b) a).trans (dist_le_pi_dist x x' b)).trans_lt hd
  · have := h2 _ hx
    refine (pi_norm_le_iff_of_nonneg hR).2 fun a => (pi_norm_le_iff_of_nonneg hR).2 fun b => ?_
    exact (ent_le (fun a b => x b a) b a).trans this

theorem exists_lt_eq_self_near_one_of_ul {Ψ : Mx n K → ℂ} (h : IsUniformlyLocallyConstantBounded Ψ) : ∃ ε, 0 < ε ∧ ε < 1 ∧ ∀ g : GL (Fin n) K, HasEntriesBoundedBy 1 g → (∀ a b, ‖(g.val - 1) a b‖ ≤ ε) →
    lt g Ψ = Ψ := by
  obtain ⟨⟨δ, hδ, h1⟩, R, hR, h2⟩ := h
  have hn : (0 : ℝ) < n + 1 := by positivity
  set D : ℝ := (n + 1) * ((n + 1) * R) + 1 with hD
  have hDp : 0 < D := by positivity
  refine ⟨min (δ / (2 * D)) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun g hg hε => ?_⟩
  funext x
  have hx := mul_le g.inv 1 zero_le_one (fun a b => (hg a b).2) (of.symm (g.val * of x))
  rw [inv_mul'] at hx
  by_cases hc : ‖x‖ ≤ (n + 1) * R
  · refine h1 _ _ ?_
    show dist (of.symm (g.val * of x)) x < δ
    have e : of.symm (g.val * of x) - x = of.symm ((g.val - 1) * of x) := by
      rw [Matrix.sub_mul, Matrix.one_mul]; rfl
    rw [dist_eq_norm, e]
    have hε' : ∀ a b, ‖(g.val - 1) a b‖ ≤ δ / (2 * D) := fun a b => (hε a b).trans (min_le_left _ _)
    refine (mul_le _ _ (by positivity) hε' x).trans_lt ?_
    have h3 : (n + 1) * (δ / (2 * D)) * ‖x‖ ≤ (δ / (2 * D)) * D := by
      have : (n + 1) * ‖x‖ ≤ D := by rw [hD]; nlinarith
      calc (n + 1) * (δ / (2 * D)) * ‖x‖ = (δ / (2 * D)) * ((n + 1) * ‖x‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have h4 : (δ / (2 * D)) * D = δ / 2 := by field_simp
    linarith
  · have a1 : Ψ x = 0 := by
      by_contra h0
      exact hc ((h2 x h0).trans (by nlinarith))
    have a2 : lt g Ψ x = 0 := by
      by_contra h0
      have := h2 _ h0
      refine hc (hx.trans ?_)
      rw [mul_one]; exact mul_le_mul_of_nonneg_left this hn.le
    rw [a1, a2]
end mat
end GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds
