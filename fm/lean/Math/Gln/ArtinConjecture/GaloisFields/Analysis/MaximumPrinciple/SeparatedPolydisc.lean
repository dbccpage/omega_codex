import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.FDeriv.Pi
set_option autoImplicit false
open Metric

namespace ArtinGaloisProofs.SeparatedMaximumPrinciple

theorem exists_radius (m : ℕ) (θ : ℝ) (hθ : 0 < θ) (d : Fin m → ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ θ ∧ ∀ i, θ / (2 * ((m : ℝ) + 1)) ≤ |d i - r| := by
  set ρ := θ / (2 * ((m : ℝ) + 1)) with hρ
  have hm : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hρ0 : 0 < ρ := div_pos hθ hm
  by_contra h
  push Not at h
  let c : Fin (m + 1) → ℝ := fun l => 2 * ρ * (((l : ℕ) : ℝ) + 1)
  have hc0 : ∀ l, 0 < c l := fun l => by positivity
  have hcθ : ∀ l, c l ≤ θ := by
    intro l
    have hl : ((l : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have := l.isLt
      have : (l : ℕ) ≤ m := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    have h2 : 2 * ρ * ((m : ℝ) + 1) = θ := by rw [hρ]; field_simp
    calc c l = 2 * ρ * (((l : ℕ) : ℝ) + 1) := rfl
      _ ≤ 2 * ρ * ((m : ℝ) + 1) := by gcongr
      _ = θ := h2
  choose g hg using fun l => h (c l) (hc0 l) (hcθ l)
  have hinj : Function.Injective g := by
    intro l l' hll
    by_contra hne
    have h1 := hg l
    have h2 := hg l'
    rw [hll] at h1
    have hdiff : |c l - c l'| < 2 * ρ := by
      calc |c l - c l'| ≤ |c l - d (g l')| + |d (g l') - c l'| := abs_sub_le _ _ _
        _ = |d (g l') - c l| + |d (g l') - c l'| := by rw [abs_sub_comm (c l)]
        _ < ρ + ρ := add_lt_add h1 h2
        _ = 2 * ρ := by ring
    have hne' : (l : ℕ) ≠ (l' : ℕ) := fun e => hne (Fin.ext e)
    have h1le : (1 : ℝ) ≤ |((l : ℕ) : ℝ) - ((l' : ℕ) : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
      · have : ((l : ℕ) : ℝ) + 1 ≤ ((l' : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : ((l' : ℕ) : ℝ) + 1 ≤ ((l : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hge : 2 * ρ ≤ |c l - c l'| := by
      have e : c l - c l' = 2 * ρ * (((l : ℕ) : ℝ) - ((l' : ℕ) : ℝ)) := by simp only [c]; ring
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ρ)]
      nlinarith
    linarith
  have := Fintype.card_le_of_injective g hinj
  simp at this

theorem maxPrinciple_separation_step (m : ℕ) (θ : ℝ) (hθ : 0 < θ) (F : (Fin m → ℂ) → ℂ) (w : Fin m → ℂ) (A : ℝ)
    (U : Set (Fin m → ℂ)) (hsub : {s | ∀ j, ‖s j - w j‖ ≤ θ} ⊆ U) (hF : DifferentiableOn ℂ F U)
    (hA : ∀ s : Fin m → ℂ, (∀ j, ‖s j - w j‖ ≤ θ) →
      (∀ j j', j ≠ j' → θ / (2 * ((m : ℝ) + 1)) ≤ ‖s j - s j'‖) → ‖F s‖ ≤ A) :
    ∀ n k, k + n = m → ∀ v : Fin m → ℂ, (∀ j, ‖v j - w j‖ ≤ θ) → (∀ j : Fin m, k ≤ (j : ℕ) → v j = w j) →
      (∀ j j' : Fin m, (j : ℕ) < k → (j' : ℕ) < k → j ≠ j' → θ / (2 * ((m : ℝ) + 1)) ≤ ‖v j - v j'‖) →
      ‖F v‖ ≤ A := by
  intro n
  induction n with
  | zero =>
    intro k hk v hv _ hsep
    exact hA v hv fun j j' hne => hsep j j' (by omega) (by omega) hne
  | succ n ih =>
    intro k hk v hv hw hsep
    set ρ := θ / (2 * ((m : ℝ) + 1)) with hρ
    have hkm : k < m := by omega
    set kk : Fin m := ⟨k, hkm⟩ with hkk
    obtain ⟨r, hr0, hrθ, hr⟩ := exists_radius m θ hθ (fun i => ‖v i - w kk‖)
    have hvk : v kk = w kk := hw kk le_rfl
    let g : ℂ → ℂ := fun z => F (Function.update v kk z)
    have hupd : ∀ z, ‖z - w kk‖ ≤ θ → ∀ j, ‖Function.update v kk z j - w j‖ ≤ θ := by
      intro z hz j
      by_cases hj : j = kk
      · subst hj; simpa using hz
      · rw [Function.update_of_ne hj]; exact hv j
    have hdiff : DifferentiableOn ℂ g {z | Function.update v kk z ∈ U} := by
      intro z hz
      exact (hF _ hz).comp z
        ((hasFDerivAt_update (𝕜 := ℂ) v z).differentiableAt.differentiableWithinAt) (fun y hy => hy)
    have hdc : DiffContOnCl ℂ g (ball (w kk) r) := by
      apply hdiff.diffContOnCl_ball
      intro z hz
      apply hsub
      apply hupd z
      rw [mem_closedBall, dist_eq_norm] at hz
      linarith
    have hC : ∀ z ∈ frontier (ball (w kk) r), ‖g z‖ ≤ A := by
      intro z hz
      rw [frontier_ball (w kk) (ne_of_gt hr0), mem_sphere_iff_norm] at hz
      apply ih (k + 1) (by omega) (Function.update v kk z) (hupd z (by rw [hz]; exact hrθ))
      · intro j hj
        have hj' : j ≠ kk := by intro e; rw [e] at hj; simp [hkk] at hj
        rw [Function.update_of_ne hj']
        exact hw j (by omega)
      · have key : ∀ i : Fin m, i ≠ kk → ρ ≤ ‖v i - z‖ := by
          intro i _
          have h1 : ρ ≤ |‖v i - w kk‖ - r| := hr i
          have h2 : |‖v i - w kk‖ - ‖z - w kk‖| ≤ ‖(v i - w kk) - (z - w kk)‖ := abs_norm_sub_norm_le _ _
          rw [hz] at h2
          have : (v i - w kk) - (z - w kk) = v i - z := by ring
          rw [this] at h2
          linarith
        intro j j' hj hj' hne
        by_cases e1 : j = kk
        · have e2 : j' ≠ kk := by rw [← e1]; exact Ne.symm hne
          rw [e1, Function.update_self, Function.update_of_ne e2, norm_sub_rev]
          exact key j' e2
        · by_cases e2 : j' = kk
          · rw [e2, Function.update_self, Function.update_of_ne e1]
            exact key j e1
          · rw [Function.update_of_ne e1, Function.update_of_ne e2]
            have a1 : (j : ℕ) ≠ k := fun e => e1 (Fin.ext e)
            have a2 : (j' : ℕ) ≠ k := fun e => e2 (Fin.ext e)
            exact hsep j j' (by omega) (by omega) hne
    have hmain := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hC
      (subset_closure (mem_ball_self hr0))
    have e : Function.update v kk (w kk) = v := by rw [← hvk]; exact Function.update_eq_self kk v
    simpa [g, e] using hmain

theorem multivariableMaximumPrinciple_main : ∀ (m : ℕ) (θ : ℝ), 0 < θ → ∃ ρ > (0 : ℝ), ∀ (F : (Fin m → ℂ) → ℂ) (w : Fin m → ℂ) (A : ℝ),
    (∃ U : Set (Fin m → ℂ), IsOpen U ∧ {s | ∀ j, ‖s j - w j‖ ≤ θ} ⊆ U ∧ DifferentiableOn ℂ F U) →
    (∀ s : Fin m → ℂ, (∀ j, ‖s j - w j‖ ≤ θ) → (∀ j j', j ≠ j' → ρ ≤ ‖s j - s j'‖) → ‖F s‖ ≤ A) →
    ‖F w‖ ≤ A := by
  intro m θ hθ
  refine ⟨θ / (2 * ((m : ℝ) + 1)), by positivity, ?_⟩
  rintro F w A ⟨U, _, hsub, hF⟩ hA
  exact maxPrinciple_separation_step m θ hθ F w A U hsub hF hA m 0 (by omega) w (fun j => by simpa using hθ.le)
    (fun j _ => rfl) (fun j _ hj => absurd hj (Nat.not_lt_zero _))

end ArtinGaloisProofs.SeparatedMaximumPrinciple
