import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.AdjointAction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

theorem norm_iteratedBasisDeriv_rightTranslate_sub_le {y : ComplexGLProduct W r} (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : ∀ a : W × I0 r, ∑ q : I0 r, |AdjointCoordinates₃ y a q - (if q = a.2 then 1 else 0)| ≤ β) :
    ∀ n (l : List (W × I0 r)), l.length = n → ∀ G : ComplexGLProduct W r → ℂ, IsSmoothAlongBasis G → ∀ (z : ComplexGLProduct W r) (M : ℝ),
      (∀ v : List (W × I0 r), v.length = n → ‖iteratedBasisDeriv v G (z * y)‖ ≤ M) →
      ‖iteratedBasisDeriv l (fun c => G (c * y)) z - iteratedBasisDeriv l G (z * y)‖ ≤ β * n * (1 + β) ^ n * M := by
  intro n
  induction n with
  | zero =>
    intro l hl G hG z M hM
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp [iteratedBasisDeriv]
  | succ n ih =>
    intro l hl G hG z M hM
    rcases List.eq_nil_or_concat l with h | ⟨l0, a, rfl⟩
    · subst h; simp at hl
    rw [List.concat_eq_append] at hl ⊢
    have hl0 : l0.length = n := by simp at hl; omega
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (List.replicate (n + 1) a) (by simp))
    set δ : I0 r → ℝ := fun q => if q = a.2 then 1 else 0 with hδ
    set R : I0 r → ℂ := fun q => iteratedBasisDeriv l0 (fun c => dr (a.1, q) G (c * y)) z
    set X : I0 r → ℂ := fun q => iteratedBasisDeriv l0 (dr (a.1, q) G) (z * y)
    have hR : iteratedBasisDeriv (l0 ++ [a]) (fun c => G (c * y)) z = ∑ q : I0 r, (AdjointCoordinates₃ y a q : ℂ) * R q := by
      rw [derl_append_comp_mul_right hG]
    have hX : iteratedBasisDeriv (l0 ++ [a]) G (z * y) = X a.2 := by
      rw [derl_append_singleton]
    have hsum : ∑ q : I0 r, (δ q : ℂ) * X q = X a.2 := by
      rw [Finset.sum_eq_single a.2 (fun q _ hq => by simp [hδ, hq]) (by simp)]; simp [hδ]
    have eq : iteratedBasisDeriv (l0 ++ [a]) (fun c => G (c * y)) z - iteratedBasisDeriv (l0 ++ [a]) G (z * y) =
        ∑ q : I0 r, (AdjointCoordinates₃ y a q : ℂ) * (R q - X q) + ∑ q : I0 r, ((AdjointCoordinates₃ y a q - δ q : ℝ) : ℂ) * X q := by
      rw [hR, hX, ← hsum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      push_cast; ring
    have hE : ∀ q, ‖R q - X q‖ ≤ β * n * (1 + β) ^ n * M := fun q =>
      ih l0 hl0 _ (aSmo_dr_of_aSmo hG _) z M (fun v hv => by
        have := hM (v ++ [(a.1, q)]) (by simp [hv])
        rwa [derl_append_singleton] at this)
    have hXb : ∀ q, ‖X q‖ ≤ M := fun q => by
      have := hM (l0 ++ [(a.1, q)]) (by simp [hl0])
      rwa [derl_append_singleton] at this
    have hA : ∑ q : I0 r, |AdjointCoordinates₃ y a q| ≤ 1 + β := by
      calc ∑ q : I0 r, |AdjointCoordinates₃ y a q| ≤ ∑ q : I0 r, (|δ q| + |AdjointCoordinates₃ y a q - δ q|) :=
            Finset.sum_le_sum fun q _ => by
              have := abs_add_le (δ q) (AdjointCoordinates₃ y a q - δ q); rwa [add_sub_cancel] at this
        _ = 1 + ∑ q : I0 r, |AdjointCoordinates₃ y a q - δ q| := by
            rw [Finset.sum_add_distrib]; congr 1
            rw [Finset.sum_eq_single a.2 (fun q _ hq => by simp [hδ, hq]) (by simp)]; simp [hδ]
        _ ≤ 1 + β := by linarith [hβ a]
    have hB0 : 0 ≤ β * n * (1 + β) ^ n * M := by positivity
    rw [eq]
    calc _ ≤ ‖∑ q : I0 r, (AdjointCoordinates₃ y a q : ℂ) * (R q - X q)‖ + ‖∑ q : I0 r, ((AdjointCoordinates₃ y a q - δ q : ℝ) : ℂ) * X q‖ :=
          norm_add_le _ _
      _ ≤ ∑ q : I0 r, |AdjointCoordinates₃ y a q| * (β * n * (1 + β) ^ n * M) + ∑ q : I0 r, |AdjointCoordinates₃ y a q - δ q| * M := by
          refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_))
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hE q) (abs_nonneg _)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hXb q) (abs_nonneg _)
      _ = (∑ q : I0 r, |AdjointCoordinates₃ y a q|) * (β * n * (1 + β) ^ n * M) + (∑ q : I0 r, |AdjointCoordinates₃ y a q - δ q|) * M := by
          rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ (1 + β) * (β * n * (1 + β) ^ n * M) + β * M :=
          add_le_add (mul_le_mul_of_nonneg_right hA hB0) (mul_le_mul_of_nonneg_right (hβ a) hM0)
      _ ≤ β * ((n + 1 : ℕ) : ℝ) * (1 + β) ^ (n + 1) * M := by
          have h1 : (1 : ℝ) ≤ (1 + β) ^ (n + 1) := one_le_pow₀ (by linarith)
          have h2 : 0 ≤ β * M := mul_nonneg hβ0 hM0
          have h4 : β * M ≤ β * M * (1 + β) ^ (n + 1) := by nlinarith
          have h5 : (1 + β) * (β * n * (1 + β) ^ n * M) + β * M = β * n * (1 + β) ^ (n + 1) * M + β * M := by ring
          have h6 : β * (((n + 1 : ℕ) : ℝ)) * (1 + β) ^ (n + 1) * M =
              β * n * (1 + β) ^ (n + 1) * M + β * M * (1 + β) ^ (n + 1) := by push_cast; ring
          rw [h5, h6]; linarith

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
