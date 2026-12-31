import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.CartanLemma.ExponentialBounds

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.CartanLemmaStrips
open NormedSpace Metric
noncomputable section
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]

theorem differentiableOn_and_bounded_prod_exp (U : Set ℂ) (l : List (ℂ → E)) (hl : ∀ F ∈ l, IsBoundedHolomorphicOn U F) :
    DifferentiableOn ℂ (fun u : ℂ => (l.map fun F : ℂ → E => exp (F u)).prod) U ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ‖(l.map fun F : ℂ → E => exp (F u)).prod‖ ≤ C := by
  induction l with
  | nil => exact ⟨by simpa using differentiableOn_const _, ‖(1 : E)‖, norm_nonneg _, by simp⟩
  | cons F l ih =>
    obtain ⟨h1, C, hC, h2⟩ := ih fun G hG => hl G (List.mem_cons_of_mem _ hG)
    obtain ⟨h3, R, h4⟩ := hl F List.mem_cons_self
    obtain ⟨B, hB, h5⟩ := exists_bound_norm_banachExp (E := E) R
    simp only [List.map_cons, List.prod_cons]
    refine ⟨(differentiable_banachExp.comp_differentiableOn h3).mul h1, B * C, by positivity, fun u hu => ?_⟩
    exact (norm_mul_le _ _).trans (mul_le_mul (h5 _ (h4 u hu)) (h2 u hu) (norm_nonneg _) hB)

theorem exists_approx_inverse_prod_exp_strip (hA : EntireApproximationStrip) (s c c' t : ℝ) (h1 : s < c) (h2 : c < c') (h3 : c' < t) (l : List (ℂ → E))
    (hl : ∀ F ∈ l, IsBoundedHolomorphicOn (OpenVerticalStrip s t) F) : ∀ η : ℝ, 0 < η → ∃ W : ℂ → E, Differentiable ℂ W ∧ (∀ u : ℂ, IsUnit (W u)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ OpenVerticalStrip c c', ‖W u‖ ≤ C) ∧
      ∀ u ∈ OpenVerticalStrip c c', ‖W u * (l.map fun F : ℂ → E => exp (F u)).prod - 1‖ ≤ η := by
  have hsub : OpenVerticalStrip c c' ⊆ OpenVerticalStrip s t := fun u hu => ⟨h1.trans hu.1, hu.2.trans h3⟩
  induction l with
  | nil =>
    intro η hη
    exact ⟨fun _ => 1, differentiable_const _, fun _ => isUnit_one, ⟨‖(1 : E)‖, norm_nonneg _, fun _ _ => le_rfl⟩,
      fun u _ => by simpa using hη.le⟩
  | cons F l ih =>
    intro η hη
    have hl' : ∀ G ∈ l, IsBoundedHolomorphicOn (OpenVerticalStrip s t) G := fun G hG => hl G (List.mem_cons_of_mem _ hG)
    obtain ⟨W, hW, hWu, ⟨C, hC, hWC⟩, hWη⟩ := ih hl' (η / 2) (by positivity)
    obtain ⟨-, D, hD, hPD⟩ := differentiableOn_and_bounded_prod_exp _ l hl'
    have hF := hl F List.mem_cons_self
    obtain ⟨R, hR⟩ := hF.2
    obtain ⟨B, hB, hBd⟩ := exists_bound_norm_banachExp (E := E) (R + 1)
    obtain ⟨L, hL, hLp⟩ := exists_lipschitz_bound_banachExp (E := E) R
    set N : ℝ := C * (L * B) * D + 1 with hN
    have hN0 : 0 < N := by positivity
    set ε : ℝ := min (1 / 2) (η / 2 / N) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    obtain ⟨Q, hQ, hQF⟩ := hA E s c c' t ε F h1 h2 h3 hε0 hF
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε * N ≤ η / 2 := by
      have := min_le_right (1 / 2 : ℝ) (η / 2 / N)
      rwa [← hε, le_div_iff₀ hN0] at this
    refine ⟨fun u => W u * exp (-Q u), hW.mul (differentiable_banachExp.comp hQ.neg), fun u => (hWu u).mul (isUnit_banachExp _),
      ⟨C * B, by positivity, fun u hu => ?_⟩, fun u hu => ?_⟩
    · refine (norm_mul_le _ _).trans (mul_le_mul (hWC u hu) (hBd _ ?_) (norm_nonneg _) hC)
      have a1 := norm_add_le (Q u - F u) (F u)
      rw [sub_add_cancel] at a1
      have a2 := hQF u hu
      have a3 := hR u (hsub hu)
      rw [norm_neg]
      linarith
    · simp only [List.map_cons, List.prod_cons]
      set T := (l.map fun F : ℂ → E => exp (F u)).prod with hT
      have e : W u * exp (-Q u) * (exp (F u) * T) - 1 =
          W u * ((exp (-Q u) - exp (-F u)) * exp (F u)) * T + (W u * T - 1) := by
        rw [sub_mul, (banachExp_neg_mul_and_mul_neg (F u)).1]
        noncomm_ring
      have a0 : ‖-Q u - -F u‖ ≤ ε := by
        rw [← norm_neg]
        have : -(-Q u - -F u) = Q u - F u := by abel
        rw [this]
        exact hQF u hu
      have a1 : ‖exp (-Q u) - exp (-F u)‖ ≤ L * ε :=
        (hLp (-F u) (-Q u) (by rw [norm_neg]; exact hR u (hsub hu)) (by linarith)).trans
          (mul_le_mul_of_nonneg_left a0 hL)
      have a2 : ‖exp (F u)‖ ≤ B := hBd _ (by linarith [hR u (hsub hu)])
      have a3 : ‖W u * ((exp (-Q u) - exp (-F u)) * exp (F u)) * T‖ ≤ C * (L * ε * B) * D := by
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hPD u (hsub hu)) (norm_nonneg _) (by positivity))
        refine (norm_mul_le _ _).trans (mul_le_mul (hWC u hu) ?_ (norm_nonneg _) hC)
        exact (norm_mul_le _ _).trans (mul_le_mul a1 a2 (norm_nonneg _) (by positivity))
      rw [e]
      have a4 := hWη u hu
      have a5 := norm_add_le (W u * ((exp (-Q u) - exp (-F u)) * exp (F u)) * T) (W u * T - 1)
      have a6 : C * (L * ε * B) * D = ε * N - ε := by rw [hN]; ring
      linarith

theorem isOpen_verticalStrip (s t : ℝ) : IsOpen (OpenVerticalStrip s t) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem cartanLemma_of_splitting_approximation (hF : FactorisationProperty) (hS : AdditiveSplittingStrips) (hA : EntireApproximationStrip) : CartanOrCartierStatement := by
  intro E _ _ _ al s c c' t be T h0 h1 h2 h3 h4 ⟨l, hl, hT⟩
  obtain ⟨ε, hε, hfac⟩ := hF E _ _ (isOpen_verticalStrip al c') (isOpen_verticalStrip c be) (hS E al c c' be h0 h2 h4)
  obtain ⟨W, hW, hWu, -, hWε⟩ := exists_approx_inverse_prod_exp_strip hA s c c' t h1 h2 h3 l hl ε hε
  have hI : OpenVerticalStrip al c' ∩ OpenVerticalStrip c be = OpenVerticalStrip c c' :=
    Set.ext fun u => ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨h0.trans h.1, h.2⟩, h.1, h.2.trans h4⟩⟩
  have hsub : OpenVerticalStrip c c' ⊆ OpenVerticalStrip s t := fun u hu => ⟨h1.trans hu.1, hu.2.trans h3⟩
  rw [hI] at hfac
  obtain ⟨α, β, hα, hβ, h⟩ := hfac (fun u => W u * (l.map fun F : ℂ → E => exp (F u)).prod)
    (hW.differentiableOn.mul ((differentiableOn_and_bounded_prod_exp _ l hl).1.mono hsub)) hWε
  refine ⟨fun u => exp (-α u) * W u, fun u => exp (β u),
    (differentiable_banachExp.comp_differentiableOn hα.1.neg).mul hW.differentiableOn, fun u _ => (isUnit_banachExp _).mul (hWu u),
    ⟨[β], by simpa using hβ, fun u _ => by simp⟩, fun u hu => ?_⟩
  show exp (-α u) * W u * T u = exp (β u)
  rw [hT u (hsub hu), mul_assoc, h u hu, ← mul_assoc, (banachExp_neg_mul_and_mul_neg _).1, one_mul]

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.CartanLemmaStrips
