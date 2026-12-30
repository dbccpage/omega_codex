import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem norm_sub_le_or_norm_sub_le (x y z : K) : ‖x - z‖ ≤ ‖x - y‖ ∨ ‖x - z‖ ≤ ‖y - z‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel, le_max_iff] at this
theorem ultrametric_triangle_cases (x y z : K) : (‖x - z‖ ≤ ‖x - y‖ ∨ ‖x - z‖ ≤ ‖y - z‖) ∧ (‖x - y‖ ≤ ‖x - z‖ ∨ ‖x - y‖ ≤ ‖y - z‖) ∧ (‖y - z‖ ≤ ‖x - y‖ ∨ ‖y - z‖ ≤ ‖x - z‖) ∧
    ‖y - x‖ = ‖x - y‖ ∧ ‖z - x‖ = ‖x - z‖ ∧ ‖z - y‖ = ‖y - z‖ :=
  ⟨norm_sub_le_or_norm_sub_le x y z, norm_sub_rev z y ▸ norm_sub_le_or_norm_sub_le x z y, norm_sub_rev y x ▸ norm_sub_le_or_norm_sub_le y x z, norm_sub_rev _ _, norm_sub_rev _ _, norm_sub_rev _ _⟩
theorem ultrametric_norm_add_le_of_le₁₀ {x y : K} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖x + y‖ ≤ M := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem ultrametric_norm_sub_le_of_le₇ {x y : K} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖x - y‖ ≤ M := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_of_le₁₀ hx (by rwa [norm_neg])
variable [IsAlgClosed K]
theorem exists_norm_sub_eq_max (a c : K) (hc : c ≠ 0) (F : Finset K) : ∃ z, ∀ α ∈ F, ‖z - α‖ = max ‖c‖ ‖α - a‖ := by
  classical
  have hp : 0 < ‖c‖ := norm_pos_iff.2 hc
  set G := (insert a F).filter fun α => ‖α - a‖ ≤ ‖c‖ with hG
  have aG : a ∈ G := by simp [hG]
  have hd : (∏ α ∈ G, (X - C α) - C (c ^ G.card) : K[X]).degree ≠ 0 := by
    have h0 : 0 < (∏ α ∈ G, (X - C α) : K[X]).degree := by
      rw [degree_prod]; simpa using Finset.card_pos.2 ⟨a, aG⟩
    rw [degree_sub_C h0]; exact h0.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd
  have e : ∏ α ∈ G, ‖z - α‖ = ∏ α ∈ G, ‖c‖ := by
    simp only [IsRoot.def, eval_sub, eval_prod, eval_X, eval_C, sub_eq_zero] at hz
    rw [← norm_prod, hz, norm_pow, Finset.prod_const]
  have h1 : ‖z - a‖ ≤ ‖c‖ := by
    by_contra h
    refine (Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => hp) (fun α hα => ?_) ⟨a, aG⟩).ne' e
    have := (Finset.mem_filter.1 hα).2
    have := ultrametric_triangle_cases z α a
    grind
  have h2 : ∀ α ∈ G, ‖z - α‖ ≤ ‖c‖ := fun α hα => by
    have := (Finset.mem_filter.1 hα).2
    have := ultrametric_triangle_cases z α a
    grind
  have h3 : ∀ α ∈ G, 0 < ‖z - α‖ := fun α hα => (norm_nonneg _).lt_of_ne fun h => by
    rw [Finset.prod_eq_zero hα h.symm] at e
    exact (Finset.prod_pos fun _ _ => hp).ne e
  have h4 : ∀ α ∈ G, ‖z - α‖ = ‖c‖ := fun α hα => (h2 α hα).antisymm <| not_lt.1 fun h => (Finset.prod_lt_prod₀ h3 h2 ⟨α, hα, h⟩).ne e
  refine ⟨z, fun α hα => ?_⟩
  by_cases h : ‖α - a‖ ≤ ‖c‖
  · rw [max_eq_left h]; exact h4 α (by simp [hG, hα, h])
  · rw [max_eq_right (not_le.1 h).le]
    have := ultrametric_triangle_cases z α a
    grind
theorem exists_circle_generic_filter (a c : K) (hc : c ≠ 0) : ∃ 𝒢 : Filter K, 𝒢.NeBot ∧ 𝒢 ≤ cofinite ∧ ∀ α, ∀ᶠ z in 𝒢, ‖z - α‖ = max ‖c‖ ‖α - a‖ := by
  choose z hz using exists_norm_sub_eq_max a c hc
  have h : ∀ α, ∀ᶠ w in map z atTop, ‖w - α‖ = max ‖c‖ ‖α - a‖ := fun α => by
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop ({α} : Finset K)] with F hF using hz F α (by simpa using hF)
  refine ⟨map z atTop, inferInstance, le_cofinite_iff_eventually_ne.2 fun α => ?_, h⟩
  filter_upwards [h α] with w hw e
  have := norm_pos_iff.2 hc
  rw [e, sub_self, norm_zero] at hw
  grind
omit [IsUltrametricDist K] in
theorem polynomial_induction_linear_factors₂ {P : K[X] → Prop} (h0 : ∀ a, P (C a)) (h1 : ∀ α g, P g → P ((X - C α) * g)) (f : K[X]) : P f := by
  induction h : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hd : f.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hd]; exact h0 _
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root f (fun e => hd (natDegree_eq_of_degree_eq_some e))
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hα
    have g0 : g ≠ 0 := by rintro rfl; simp at hd
    refine h1 α g (ih _ ?_ g rfl)
    rw [← h, natDegree_mul (X_sub_C_ne_zero α) g0, natDegree_X_sub_C]; omega
section
variable {a : K} {ρ : ℝ} {𝒢 : Filter K} (hG : ∀ α, ∀ᶠ z in 𝒢, ‖z - α‖ = max ρ ‖α - a‖)
include hG
theorem eventually_norm_eval_le_generic {w : K} (hw : ‖w - a‖ < ρ) (B : K[X]) : ∀ᶠ z in 𝒢, ‖B.eval w‖ ≤ ‖B.eval z‖ := by
  induction B using polynomial_induction_linear_factors₂ with
  | h0 b => simp
  | h1 α g ih =>
    filter_upwards [ih, hG α] with z h1 h2
    simp only [eval_mul, eval_sub, eval_X, eval_C, norm_mul]
    have := ultrametric_triangle_cases w α a
    gcongr; grind
theorem eventually_generic_norm_eval_le {w : K} (hw : ‖w - a‖ < ρ) (B : K[X]) (hB : ∀ α, ‖α - a‖ < ρ → B.eval α ≠ 0) : ∀ᶠ z in 𝒢, ‖B.eval z‖ ≤ ‖B.eval w‖ := by
  induction B using polynomial_induction_linear_factors₂ with
  | h0 b => simp
  | h1 α g ih =>
    have : ¬ ‖α - a‖ < ρ := fun h => hB α h (by simp)
    filter_upwards [ih fun β h e => hB β h (by simp [e]), hG α] with z h1 h2
    simp only [eval_mul, eval_sub, eval_X, eval_C, norm_mul]
    have := ultrametric_triangle_cases w α a
    gcongr; grind
theorem norm_eval_div_le_of_eventually_generic [𝒢.NeBot] {w : K} (hw : ‖w - a‖ < ρ) (B Q : K[X]) (hQ : ∀ α, ‖α - a‖ < ρ → Q.eval α ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ᶠ z in 𝒢, ‖B.eval z‖ ≤ δ * ‖Q.eval z‖) : ‖B.eval w / Q.eval w‖ ≤ δ := by
  obtain ⟨z, h1, h2, h3⟩ := ((eventually_norm_eval_le_generic hG hw B).and ((eventually_generic_norm_eval_le hG hw Q hQ).and h)).exists
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hQ w hw))]
  exact h1.trans (h3.trans (by gcongr))
theorem exists_polarPart_ball [𝒢.NeBot] (hρ : 0 < ρ) (Q : K[X]) (hQ : Q ≠ 0) : ∀ (P : K[X]) (δ : ℝ), 0 ≤ δ → (∀ᶠ z in 𝒢, ‖P.eval z‖ ≤ δ * ‖Q.eval z‖) →
    ∃ A B Q₁ Q₂ : K[X], Q = Q₁ * Q₂ ∧ P = A * Q₂ + B * Q₁ ∧ (∀ α, ‖α - a‖ < ρ → Q₂.eval α ≠ 0) ∧
      (∀ z, ρ ≤ ‖z - a‖ → ‖A.eval z‖ ≤ δ * ‖Q₁.eval z‖) ∧ ∀ᶠ z in 𝒢, ‖B.eval z‖ ≤ δ * ‖Q₂.eval z‖ := by
  induction h : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    intro P δ hδ hP
    by_cases hr : ∀ α, ‖α - a‖ < ρ → Q.eval α ≠ 0
    · exact ⟨0, P, 1, Q, by simp, by simp, hr, fun z _ => by simpa using hδ, hP⟩
    push Not at hr
    obtain ⟨α, hα, hr⟩ := hr
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hr
    have g0 : g ≠ 0 := by rintro rfl; simp at hQ
    have e1 : ∀ᶠ z in 𝒢, ‖z - α‖ = ρ := by filter_upwards [hG α] with z hz using hz.trans (max_eq_left hα.le)
    obtain ⟨A, B, Q₁, Q₂, rfl, rfl, h2, hA, hB⟩ := ih _ (by rw [← h, natDegree_mul (X_sub_C_ne_zero α) g0, natDegree_X_sub_C]; omega) g g0 rfl P (δ * ρ) (by positivity) (by
      filter_upwards [hP, e1] with z h1 h2
      simpa [h2, mul_assoc] using h1)
    set β := B.eval α / Q₂.eval α with hβ
    have nb : ‖β‖ ≤ δ * ρ := norm_eval_div_le_of_eventually_generic hG hα B Q₂ h2 (by positivity) hB
    obtain ⟨B', hB'⟩ := (dvd_iff_isRoot (p := B - C β * Q₂) (a := α)).2 (by simp [hβ, h2 α hα])
    refine ⟨A + C β * Q₁, B', (X - C α) * Q₁, Q₂, by ring, by linear_combination Q₁ * hB', h2, fun z hz => ?_, ?_⟩
    · have h3 : ρ ≤ ‖z - α‖ := by have := ultrametric_triangle_cases z α a; grind
      have h4 : δ * ρ * ‖Q₁.eval z‖ ≤ δ * ‖((X - C α) * Q₁).eval z‖ := by
        simp only [eval_mul, eval_sub, eval_X, eval_C, norm_mul, mul_assoc]; gcongr
      rw [eval_add]
      refine ultrametric_norm_add_le_of_le₁₀ ((hA z hz).trans h4) (le_trans ?_ h4)
      simp only [eval_mul, eval_C, norm_mul]; gcongr
    · filter_upwards [hB, e1] with z h1 h2
      have h3 := congrArg (fun f => ‖f.eval z‖) hB'
      simp only [eval_mul, eval_sub, eval_X, eval_C, norm_mul, h2] at h3
      have h4 : ‖B.eval z - β * Q₂.eval z‖ ≤ δ * ρ * ‖Q₂.eval z‖ := ultrametric_norm_sub_le_of_le₇ h1 (by rw [norm_mul]; gcongr)
      rw [h3] at h4
      nlinarith [h4, hρ, le_of_mul_le_mul_left (a := ρ) (b := ‖B'.eval z‖) (c := δ * ‖Q₂.eval z‖) (by linarith) hρ]
end
end ProPGrothendieck.SenTheoryCharts
