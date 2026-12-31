import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RecursiveContinuation

open Complex

namespace GeneralLinearForms.Proofs₂.VanishingOrderTopDerivative
open GeneralLinearForms.ArchimedeanModels

theorem cd {F : ℂ → ℂ} (h : Differentiable ℂ F) (n : ℕ) (s : ℂ) : ContDiffAt ℂ n F s := (h.contDiff (n := n)).contDiffAt

theorem zero_of {F : ℂ → ℂ} (h : Differentiable ℂ F) (s₀ : ℂ) (h0 : ∀ m, iteratedDeriv m F s₀ = 0) : ∀ s, F s = 0 := by
  have ha : AnalyticOnNhd ℂ F Set.univ := fun s _ => h.analyticAt s
  have ht : analyticOrderAt F s₀ = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h.analyticAt s₀)).2 fun i _ => h0 i
  have he := analyticOrderAt_eq_top.1 ht
  have := ha.eq_of_eventuallyEq (g := fun _ => 0) (fun s _ => analyticAt_const) (z₀ := s₀) he
  intro s; rw [this]

theorem main : EntireFamilyLeadingCoefficientExists := by
  intro V _ _ H s₀ hH ⟨v₀, s, hs⟩
  have hex : ∃ m, ∃ v, iteratedDeriv m (H v) s₀ ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hs (zero_of (hH v₀) s₀ (fun m => hc m v₀) s)
  classical
  refine ⟨Nat.find hex,
    { toFun := fun v => iteratedDeriv (Nat.find hex) (H v) s₀
      map_add' := fun a b => by
        rw [map_add]; exact iteratedDeriv_add (cd (hH a) _ s₀) (cd (hH b) _ s₀)
      map_smul' := fun c a => by
        rw [map_smul]
        have : (c • H a) = fun x => c * H a x := rfl
        rw [this, iteratedDeriv_const_mul_field]; rfl }, fun v m hm => ?_, fun v => rfl, ?_⟩
  · by_contra hne
    exact Nat.find_min hex hm ⟨v, hne⟩
  · obtain ⟨v, hv⟩ := Nat.find_spec hex
    intro h0
    exact hv (by have := congrArg (fun l : V →ₗ[ℂ] ℂ => l v) h0; simpa using this)

end GeneralLinearForms.Proofs₂.VanishingOrderTopDerivative
