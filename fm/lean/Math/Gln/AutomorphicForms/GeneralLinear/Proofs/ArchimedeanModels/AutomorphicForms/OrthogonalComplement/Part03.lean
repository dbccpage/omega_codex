import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AdelicKernels

open Complex
open scoped Classical

namespace GeneralLinearForms.Proofs₂.OrthogonalComplementPartThree
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

theorem main : GeneralLinearForms.AdelicAnalysis.St_char → GeneralLinearForms.AdelicAnalysis.St_cusp → GeneralLinearForms.AdelicAnalysis.St_avg → InvariantSpaceCommonCharacter := by
  intro char cusp avgS k _ _ _ f M 𝒰 hU
  have hex : ∀ v ∈ 𝒰, v ≠ 0 → ∃ u : ℝ, ∀ x g, v (blockScalarDiagonal f.n (zr k x) * g) = exp (-(u * x) * I) * v g := by
    intro v hv h0
    obtain ⟨hcf, _⟩ := ((hU.2 v hv).1).resolve_left h0
    obtain ⟨η, hη, hz, _⟩ := (char k).1 ⟨f.n, f.pos, v, hcf⟩
    obtain ⟨u, hu⟩ := (char k).2 η hη
    exact ⟨u, fun x g => by rw [← hu x]; exact hz _ g⟩
  have hCu : ∀ v ∈ 𝒰, IsCuspidalFunction₂ (v : G k f.n → ℂ) := by
    intro v hv
    rcases (hU.2 v hv).1 with h0 | hc
    · subst h0
      refine ⟨fun γ g _ => rfl, fun i _ _ g => ?_⟩
      have := (avgS k (Blk f.n i)).le (fun x : Blk f.n i → Ad k => ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) (uni x * g)) 0 (fun x => by simp)
      exact norm_le_zero_iff.1 this
    · exact (cusp k f.n v).1 hc.1
  by_cases hne : ∃ v₀ ∈ 𝒰, v₀ ≠ 0
  · obtain ⟨v₀, hv₀, h0⟩ := hne
    obtain ⟨u, hu⟩ := hex v₀ hv₀ h0
    refine ⟨u, fun w hw => ⟨hCu w hw, (hU.2 w hw).2.1, fun x g => ?_⟩⟩
    by_cases hw0 : w = 0
    · subst hw0; simp
    obtain ⟨u', hu'⟩ := hex w hw hw0
    suffices h : exp (-(u' * x) * I) = exp (-(u * x) * I) by rw [← h]; exact hu' x g
    by_cases hs : v₀ + w = 0
    ·
      obtain ⟨g₀, hg₀⟩ : ∃ g, v₀ g ≠ 0 := by
        by_contra hc; push_neg at hc; exact h0 (by ext g; exact hc g)
      have hwv : ∀ g, w g = -v₀ g := fun g => by
        have := congrArg (fun b : AdelicBoundedContinuous k f.n => b g) hs
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, BoundedContinuousFunction.coe_zero, Pi.zero_apply] at this
        linear_combination this
      have h1 := hu' x g₀
      rw [hwv, hwv, hu x g₀] at h1
      have h2 : (exp (-(u' * x) * I) - exp (-(u * x) * I)) * v₀ g₀ = 0 := by linear_combination h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hg₀)
    · obtain ⟨u'', hu''⟩ := hex (v₀ + w) (𝒰.add_mem hv₀ hw) hs
      set e₀ := exp (-(u * x) * I)
      set e₁ := exp (-(u' * x) * I)
      set e₂ := exp (-(u'' * x) * I)
      have hrel : ∀ g, (e₂ - e₀) * v₀ g + (e₂ - e₁) * w g = 0 := by
        intro g
        have := hu'' x g
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply] at this
        rw [hu x g, hu' x g] at this
        linear_combination -this
      by_contra hne'
      have hd : e₀ - e₁ ≠ 0 := fun h => hne' (sub_eq_zero.1 h).symm
      have ha : e₂ - e₀ = 0 := by
        obtain ⟨g₀, hg₀⟩ : ∃ g, v₀ g ≠ 0 := by
          by_contra hc; push_neg at hc; exact h0 (by ext g; exact hc g)
        have h1 := hrel (blockScalarDiagonal f.n (zr k x) * g₀)
        rw [hu x g₀, hu' x g₀] at h1
        have h2 := hrel g₀
        have h3 : (e₂ - e₀) * ((e₀ - e₁) * v₀ g₀) = 0 := by linear_combination h1 - e₁ * h2
        exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero hd hg₀)
      have hb : e₂ - e₁ = 0 := by
        obtain ⟨g₀, hg₀⟩ : ∃ g, w g ≠ 0 := by
          by_contra hc; push_neg at hc; exact hw0 (by ext g; exact hc g)
        have h1 := hrel (blockScalarDiagonal f.n (zr k x) * g₀)
        rw [hu x g₀, hu' x g₀] at h1
        have h2 := hrel g₀
        have h3 : (e₂ - e₁) * ((e₁ - e₀) * w g₀) = 0 := by linear_combination h1 - e₀ * h2
        exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero (fun h => hd (by linear_combination -h)) hg₀)
      exact hd (by linear_combination hb - ha)
  · push_neg at hne
    refine ⟨0, fun w hw => ⟨hCu w hw, (hU.2 w hw).2.1, fun x g => ?_⟩⟩
    rw [hne w hw]; simp

end GeneralLinearForms.Proofs₂.OrthogonalComplementPartThree
