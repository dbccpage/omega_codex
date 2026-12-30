import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set

private theorem finsum_eq_of_at_most_one_ne_zero {J : Type} (f : J → ℂ) (h : ∀ j l, f j ≠ 0 → f l ≠ 0 → j = l) :
    ((∀ j, f j = 0) ∧ ∑ᶠ j, f j = 0) ∨ ∃ j, (∀ l, l ≠ j → f l = 0) ∧ ∑ᶠ l, f l = f j := by
  by_cases h0 : ∀ j, f j = 0
  · exact Or.inl ⟨h0, by simp [h0]⟩
  · obtain ⟨j, hj⟩ := not_forall.1 h0
    have : ∀ l, l ≠ j → f l = 0 := fun l hl => by_contra fun h' => hl (h l j h' hj)
    exact Or.inr ⟨j, this, finsum_eq_single f j this⟩

private theorem norm_finsum_sub_finsum_le {J : Type} (f g : J → ℂ) (hf : ∀ j l, f j ≠ 0 → f l ≠ 0 → j = l)
    (hg : ∀ j l, g j ≠ 0 → g l ≠ 0 → j = l) (C : ℝ) (hC : 0 ≤ C) (h : ∀ j, ‖f j - g j‖ ≤ C) :
    ‖∑ᶠ j, f j - ∑ᶠ j, g j‖ ≤ 2 * C := by
  rcases finsum_eq_of_at_most_one_ne_zero f hf with ⟨a, a'⟩ | ⟨j, a, a'⟩ <;>
    rcases finsum_eq_of_at_most_one_ne_zero g hg with ⟨b, b'⟩ | ⟨l, b, b'⟩ <;> rw [a', b']
  · simpa using hC
  · have := h l
    rw [a l] at this
    linarith
  · have := h j
    rw [b j] at this
    linarith
  · by_cases e : j = l
    · subst e
      have := h j
      linarith
    · have h1 := h j
      have h2 := h l
      rw [b j e, sub_zero] at h1
      rw [a l (Ne.symm e), zero_sub, norm_neg] at h2
      have := norm_sub_le (f j) (g l)
      linarith

private noncomputable def RadialBump₂ (δ : ℝ) (x : ℂ) : ℝ := max (1 - 2 * ‖x‖ / δ) 0

private theorem radialBump_eq_zero {δ : ℝ} (hδ : 0 < δ) {x : ℂ} (h : δ / 2 ≤ ‖x‖) :
    RadialBump₂ δ x = 0 := by
  apply max_eq_right
  have : 1 ≤ 2 * ‖x‖ / δ := by rw [le_div_iff₀ hδ]; linarith
  linarith

private theorem norm_radialBump_smul_sub_le {δ : ℝ} (hδ : 0 < δ) (x x' d d' : ℂ) (hd : ‖d‖ ≤ δ / 8) :
    ‖RadialBump₂ δ x • d - RadialBump₂ δ x' • d'‖ ≤ ‖x - x'‖ / 4 + ‖d - d'‖ := by
  have e : RadialBump₂ δ x • d - RadialBump₂ δ x' • d'
      = (RadialBump₂ δ x - RadialBump₂ δ x') • d + RadialBump₂ δ x' • (d - d') := by
    rw [sub_smul, smul_sub]; abel
  have h1 : |RadialBump₂ δ x - RadialBump₂ δ x'| ≤ 2 / δ * ‖x - x'‖ := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have : (1 - 2 * ‖x‖ / δ) - (1 - 2 * ‖x'‖ / δ) = 2 / δ * (‖x'‖ - ‖x‖) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < 2 / δ), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x x') (by positivity)
  have h2 : |RadialBump₂ δ x'| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ RadialBump₂ δ x' from le_max_right _ _)]
    refine max_le ?_ zero_le_one
    have : 0 ≤ 2 * ‖x'‖ / δ := by positivity
    linarith
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul h1 hd (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) h2

private theorem continuous_uncurry_of_lipschitz {Z : Type} [TopologicalSpace Z] (g : Z → ℂ → ℂ)
    (h1 : ∀ z w w', ‖g z w - g z w'‖ ≤ 2 * ‖w - w'‖)
    (h2 : ∀ z w, ∀ ε > 0, ∀ᶠ z' in 𝓝 z, ‖g z' w - g z w‖ ≤ 2 * ε) :
    Continuous (fun w : Z × ℂ => g w.1 w.2) := by
  refine continuous_prod_of_continuous_lipschitzWith' _ 2 (fun z => ?_) (fun w => ?_)
  · refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    simpa [dist_eq_norm] using h1 z w w'
  · refine continuous_iff_continuousAt.2 fun z => Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h2 z w (ε / 4) (by positivity)] with z' hz'
    rw [dist_eq_norm]
    show ‖g z' w - g z w‖ < ε
    linarith

private theorem exists_planeHomeomorphFamily_add {Z : Type} [TopologicalSpace Z] (u : Z → ℂ → ℂ)
    (h1 : ∀ z w w', ‖u z w - u z w'‖ ≤ ‖w - w'‖ / 2)
    (h2 : ∀ z, ∀ ε > 0, ∀ᶠ z' in 𝓝 z, ∀ w, ‖u z' w - u z w‖ ≤ ε) :
    ∃ Φ : Z → ℂ ≃ₜ ℂ, IsPlaneHomeomorphFamily Φ ∧ ∀ z w, Φ z w = w + u z w := by
  have sur : ∀ z w, ∃ v, v + u z v = w := by
    intro z w
    have hc : ContractingWith (1 / 2) (fun v => w - u z v) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
      have := h1 z v v'
      rw [dist_sub_left, dist_eq_norm, dist_eq_norm]
      push_cast
      linarith
    refine ⟨hc.fixedPoint _, ?_⟩
    have : w - u z (hc.fixedPoint _) = hc.fixedPoint _ := hc.fixedPoint_isFixedPt
    linear_combination -this
  choose g hg using sur
  have low : ∀ z v v', ‖v - v'‖ ≤ 2 * ‖(v + u z v) - (v' + u z v')‖ := by
    intro z v v'
    have a := h1 z v v'
    have b := norm_sub_le ((v + u z v) - (v' + u z v')) (u z v - u z v')
    rw [show (v + u z v) - (v' + u z v') - (u z v - u z v') = v - v' by ring] at b
    linarith
  have c1 : Continuous (fun w : Z × ℂ => w.2 + u w.1 w.2) := by
    refine continuous_snd.add (continuous_uncurry_of_lipschitz u (fun z w w' => ?_) fun z w ε hε => ?_)
    · have := h1 z w w'
      have := norm_nonneg (w - w')
      linarith
    · filter_upwards [h2 z ε hε] with z' hz'
      have := hz' w
      linarith
  have c2 : Continuous (fun w : Z × ℂ => g w.1 w.2) := by
    refine continuous_uncurry_of_lipschitz g (fun z w w' => ?_) fun z w ε hε => ?_
    · have := low z (g z w) (g z w')
      rwa [hg, hg] at this
    · filter_upwards [h2 z ε hε] with z' hz'
      have a := low z (g z w) (g z' w)
      have b := hz' (g z' w)
      rw [show g z w + u z (g z w) - (g z' w + u z (g z' w))
        = u z' (g z' w) - u z (g z' w) by linear_combination hg z w - hg z' w] at a
      rw [norm_sub_rev]
      linarith
  refine ⟨fun z => ⟨⟨fun w => w + u z w, g z, fun w => ?_, hg z⟩,
    c1.comp (Continuous.prodMk_right z), c2.comp (Continuous.prodMk_right z)⟩,
    ⟨c1, c2⟩, fun _ _ => rfl⟩
  have := low z (g z (w + u z w)) w
  rw [hg, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem bump_function_holds  :
    Bump := by
  rintro Z J _ δ A B ⟨hδ, sA, cA⟩ ⟨-, -, cB⟩ hd
  let f : Z → ℂ → J → ℂ := fun z w j => RadialBump₂ δ (w - A z j) • (B z j - A z j)
  have f0 : ∀ z w j, δ / 2 ≤ ‖w - A z j‖ → f z w j = 0 := fun z w j h => by
    simp only [f, radialBump_eq_zero hδ h, zero_smul]
  have un : ∀ z w j l, f z w j ≠ 0 → f z w l ≠ 0 → j = l := by
    intro z w j l hj hl
    by_contra e
    have a := not_le.1 (mt (f0 z w j) hj)
    have b := not_le.1 (mt (f0 z w l) hl)
    have c := sA z j l e
    have d := norm_sub_le (w - A z l) (w - A z j)
    rw [show w - A z l - (w - A z j) = A z j - A z l by ring] at d
    linarith
  obtain ⟨Φ, hΦ, e⟩ := exists_planeHomeomorphFamily_add (fun z w => ∑ᶠ j, f z w j) (fun z w w' => by
      refine (norm_finsum_sub_finsum_le _ _ (un z w) (un z w') (‖w - w'‖ / 4) (by positivity) fun j => ?_).trans
        (le_of_eq (by ring))
      refine (norm_radialBump_smul_sub_le hδ _ _ _ _ (hd z j)).trans (le_of_eq ?_)
      simp) (fun z ε hε => by
      filter_upwards [cA z (ε / 8) (by positivity), cB z (ε / 8) (by positivity)] with z' a b w
      refine (norm_finsum_sub_finsum_le _ _ (un z' w) (un z w) (ε / 2) (by positivity) fun j => ?_).trans
        (le_of_eq (by ring))
      refine (norm_radialBump_smul_sub_le hδ _ _ _ _ (hd z' j)).trans ?_
      have a' := a j
      have b' := b j
      have c := norm_sub_le (B z' j - B z j) (A z' j - A z j)
      rw [show w - A z' j - (w - A z j) = -(A z' j - A z j) by ring, norm_neg,
        show B z' j - A z' j - (B z j - A z j) = B z' j - B z j - (A z' j - A z j) by ring]
      linarith)
  refine ⟨Φ, hΦ, fun z j => ?_, fun z w h => ?_⟩
  · rw [e]
    rw [finsum_eq_single _ j fun l hl => f0 z _ l (by have := sA z j l (Ne.symm hl); linarith)]
    simp [f, RadialBump₂]
  · rw [e]
    have : ∀ j, f z w j = 0 := fun j => by
      by_cases hj : B z j = A z j
      · simp [f, hj]
      · exact f0 z w j (h j hj)
    simp [this]

end PadicSections.GrothendieckTeichmullerTheory.T
