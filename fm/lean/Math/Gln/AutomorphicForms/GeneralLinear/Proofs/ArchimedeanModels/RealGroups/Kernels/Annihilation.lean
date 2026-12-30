import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RecursiveContinuation

open Complex

namespace GeneralLinearForms.Proofs₂.KernelAnnihilation
open GeneralLinearForms.ArchimedeanModels

theorem sh (F : ℂ → ℂ) (δ s₀ : ℂ) (n : ℕ) : iteratedDeriv n (fun s => F (s + δ)) s₀ = iteratedDeriv n F (s₀ + δ) := by
  rw [iteratedDeriv_comp_add_const]

theorem main : St_van → St_kill := by
  intro van V _ _ H H' G G' p E s₀ δ ν ℓ hH hH' hG hG' hp hGp hHE hT hTP hN v
  classical
  obtain ⟨h0, h1, _⟩ := hT
  obtain ⟨v₁, m₁, hV₁, hn₁⟩ := hTP
  have hνm : ν ≤ m₁ := by
    by_contra h; exact hn₁ (h0 v₁ m₁ (by omega))
  have hVG : Van G s₀ (ν + 1) := fun a ha => hV₁ a (by omega)
  have hK : Differentiable ℂ fun s => H' v (s + δ) := (hH' v).comp (differentiable_id.add_const δ)
  have hGs : Differentiable ℂ fun s => G' (s + δ) := hG'.comp (differentiable_id.add_const δ)
  have eG : G = fun s => p s * G' (s + δ) := funext hGp
  have eH : H (E v) = fun s => p s * H' v (s + δ) := funext (hHE v)
  rw [h1, eH]
  by_cases hp0 : ∃ a, a ≤ ν ∧ iteratedDeriv a p s₀ ≠ 0
  · have ha := Nat.find_spec hp0
    set a := Nat.find hp0 with hadef
    have hVp : Van p s₀ a := by
      intro b hb
      by_contra hne
      exact Nat.find_min hp0 hb ⟨by omega, hne⟩
    have hVGs : Van (fun s => G' (s + δ)) s₀ (ν + 1 - a) := by
      by_contra hc
      have hex : ∃ c, c < ν + 1 - a ∧ iteratedDeriv c (fun s => G' (s + δ)) s₀ ≠ 0 := by
        unfold Van at hc; push_neg at hc; exact hc
      have hcs := Nat.find_spec hex
      have hVc : Van (fun s => G' (s + δ)) s₀ (Nat.find hex) := by
        intro b hb
        by_contra hne
        exact Nat.find_min hex hb ⟨by omega, hne⟩
      have := (van p (fun s => G' (s + δ)) s₀ a (Nat.find hex) hp hGs hVp hVc).2 ha.2 hcs.2
      rw [← eG] at this
      exact this (hVG _ (by omega))
    have hVK : Van (fun s => H' v (s + δ)) s₀ (ν + 1 - a) := by
      intro m hm
      rw [sh]
      by_contra hne
      refine hN ⟨v, m, fun b hb => ?_, hne⟩
      have := hVGs b (by omega)
      rwa [sh] at this
    have := (van p (fun s => H' v (s + δ)) s₀ a (ν + 1 - a) hp hK hVp hVK).1 ν (by omega)
    exact this
  · push_neg at hp0
    have hVp : Van p s₀ (ν + 1) := fun b hb => hp0 b (by omega)
    exact (van p (fun s => H' v (s + δ)) s₀ (ν + 1) 0 hp hK hVp (fun b hb => absurd hb (Nat.not_lt_zero b))).1 ν (by omega)

end GeneralLinearForms.Proofs₂.KernelAnnihilation
