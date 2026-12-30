import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set

theorem moving_family_comp {Z Y J : Type} [TopologicalSpace Z] [TopologicalSpace Y] {δ : ℝ}
    {A : Z → J → ℂ} (h : SeparatedContinuousMotion δ A) {f : Y → Z} (hf : Continuous f) : SeparatedContinuousMotion δ (fun y => A (f y)) :=
  ⟨h.1, fun y => h.2.1 (f y), fun y ε hε => (hf.tendsto y).eventually (h.2.2 (f y) ε hε)⟩

theorem moving_family_uniform {K J : Type} [TopologicalSpace K] [CompactSpace K] {δ : ℝ}
    {A : K × unitInterval → J → ℂ} (h : SeparatedContinuousMotion δ A) : ∃ η > (0 : ℝ), ∀ (k : K) (s t : unitInterval),
      |(s : ℝ) - t| ≤ η → ∀ j, ‖A (k, s) j - A (k, t) j‖ ≤ δ / 8 := by
  have hδ := h.1
  have H : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set (K × unitInterval)),
      ∀ j, ‖A (y.1, projIcc 0 1 zero_le_one ((y.2 : ℝ) + x)) j - A y j‖ ≤ δ / 8 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have c1 : Continuous (fun z : ℝ × (K × unitInterval) =>
        ((z.2.1, projIcc 0 1 zero_le_one ((z.2.2 : ℝ) + z.1)) : K × unitInterval)) :=
      (continuous_fst.comp continuous_snd).prodMk (continuous_projIcc.comp (by fun_prop))
    have t1 := c1.tendsto' (0, y) y (by simp)
    have t2 : Tendsto (fun z : ℝ × (K × unitInterval) => z.2) (𝓝 (0, y)) (𝓝 y) :=
      continuous_snd.tendsto (0, y)
    have e := h.2.2 y (δ / 16) (by positivity)
    filter_upwards [t1.eventually e, t2.eventually e] with z h1 h2 j
    have := norm_sub_le_norm_sub_add_norm_sub
      (A (z.2.1, projIcc 0 1 zero_le_one ((z.2.2 : ℝ) + z.1)) j) (A y j) (A z.2 j)
    rw [norm_sub_rev (A y j)] at this
    linarith [h1 j, h2 j]
  obtain ⟨η, hη, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 H
  refine ⟨η, hη, fun k s t hst j => ?_⟩
  have := @H ((s : ℝ) - t) (by simpa [Real.dist_eq] using hst) (k, t) trivial j
  simpa using this

theorem isotopy_of_bump (hBump : Bump) :
    Iso := by
  intro K J _ _ δ A hA
  obtain ⟨η, hη, hu⟩ := moving_family_uniform hA
  have hM : ∀ c : unitInterval, SeparatedContinuousMotion δ (fun y : K × unitInterval => A (y.1, min y.2 c)) :=
    fun c => moving_family_comp hA (f := fun y : K × unitInterval => (y.1, min y.2 c)) (by fun_prop)
  have main : ∀ m : ℕ, ∀ c : unitInterval, (c : ℝ) ≤ m * η →
      ∃ Φ : K × unitInterval → ℂ ≃ₜ ℂ, IsPlaneHomeomorphFamily Φ ∧ (∀ k w, Φ (k, 0) w = w) ∧
        (∀ k t j, Φ (k, t) (A (k, 0) j) = A (k, min t c) j) ∧
        ∀ k t w, (∀ j, (∀ s, A (k, s) j = A (k, 0) j) ∨ ∀ s, δ / 2 ≤ ‖w - A (k, s) j‖) →
          Φ (k, t) w = w := by
    intro m
    induction m with
    | zero =>
      intro c hc
      have : c = 0 := Subtype.ext (le_antisymm (by simpa using hc) c.2.1)
      subst this
      refine ⟨fun _ => Homeomorph.refl ℂ, ⟨continuous_snd, continuous_snd⟩, fun _ _ => rfl,
        fun k t j => ?_, fun _ _ _ _ => rfl⟩
      rw [min_eq_right (show (0 : unitInterval) ≤ t from t.2.1)]
      rfl
    | succ m ih =>
      intro c hc
      have hm : (0 : ℝ) ≤ m * η := by positivity
      let b : unitInterval := ⟨max 0 ((c : ℝ) - η), le_max_left _ _,
        max_le zero_le_one (by linarith [c.2.2])⟩
      have hb : (b : ℝ) = max 0 ((c : ℝ) - η) := rfl
      obtain ⟨Φ, hF, h0, h1, h2⟩ := ih b (by
        rw [hb]; push_cast at hc; exact max_le hm (by linarith))
      obtain ⟨Ψ, gF, g1, g2⟩ := hBump _ _ δ _ _ (hM b) (hM c) (by
        intro z j
        apply hu
        have e : ∀ x y : unitInterval, ((min x y : unitInterval) : ℝ) = min (x : ℝ) y :=
          fun x y => (Subtype.mono_coe _).map_min
        rw [e, e, hb, abs_le]
        have := c.2.1
        have := z.2.2.1
        constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith)
      refine ⟨fun z => (Φ z).trans (Ψ z), ⟨?_, ?_⟩, fun k w => ?_, fun k t j => ?_,
        fun k t w hw => ?_⟩
      · exact gF.1.comp (continuous_fst.prodMk hF.1)
      · exact hF.2.comp (continuous_fst.prodMk gF.2)
      · show Ψ (k, 0) (Φ (k, 0) w) = w
        rw [h0]
        refine g2 _ _ fun j hj => (hj ?_).elim
        show A (k, min 0 c) j = A (k, min 0 b) j
        rw [min_eq_left (show (0 : unitInterval) ≤ c from c.2.1),
          min_eq_left (show (0 : unitInterval) ≤ b from b.2.1)]
      · show Ψ (k, t) (Φ (k, t) _) = _
        rw [h1]
        exact g1 (k, t) j
      · show Ψ (k, t) (Φ (k, t) w) = w
        rw [h2 k t w hw]
        refine g2 _ _ fun j hj => ?_
        rcases hw j with h | h
        · exact (hj ((h _).trans (h _).symm)).elim
        · exact h _
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / η)
  obtain ⟨Φ, hF, h0, h1, h2⟩ := main m 1 (by simpa using (div_le_iff₀ hη).1 hm)
  refine ⟨Φ, hF, h0, fun k t j => ?_, h2⟩
  rw [h1, min_eq_left (show t ≤ 1 from t.2.2)]

end PadicSections.GrothendieckTeichmullerTheory.T
