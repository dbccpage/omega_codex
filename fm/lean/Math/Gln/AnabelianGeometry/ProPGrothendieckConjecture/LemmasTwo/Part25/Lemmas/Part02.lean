import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part25.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part08

namespace ProPGrothendieck.MotivicMarkedExtensions.S
open Module LinearMap
theorem zero_snd_mem_of_invariant_submodule {p : ℕ} [Fact p.Prime] {G E V V₁ : Type} [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup V₁] [Module ℚ_[p] V₁] {g : G → End ℚ_[p] V} {g₁ : G → End ℚ_[p] V₁}
    (s : ∀ W : Submodule ℚ_[p] V, (∀ γ, ∀ x ∈ W, g γ x ∈ W) → W = ⊥ ∨ W = ⊤) {j : V →ₗ[ℚ_[p]] E} (j0 : j ≠ 0) {A d} (nh : NoPairEquivariantMap A (g₁ d)) (h : ∀ a ∈ A, ∃ γ, a.2 = g₁ γ ∧ j ∘ₗ g γ = a.1 ∘ₗ j)
    (n) (W : Submodule ℚ_[p] ((Fin n → V₁) × V)) (o : ∀ w ∈ W, ∀ γ, (g₁ γ ∘ w.1, g γ w.2) ∈ W) : ∀ w ∈ W, (0, w.2) ∈ W := fun w m => by
  refine (s (W.comap (inr _ _ _)) fun γ x q => by simpa [show g₁ γ ∘ (0 : Fin n → V₁) = 0 from funext fun _ => map_zero _] using o _ q γ).elim (fun e => ?_) fun e => e.ge (Submodule.mem_top (x := w.2))
  obtain ⟨r, f⟩ := (fst _ _ _ ∘ₗ W.subtype).exists_leftInverse_of_injective (ker_eq_bot'.2 fun x q => Subtype.ext (Prod.ext q (e.le (show (0, x.1.2) ∈ W from (show x.1.1 = 0 from q) ▸ x.2))))
  replace f : ∀ w ∈ W, (j ∘ₗ snd _ _ _ ∘ₗ W.subtype ∘ₗ r :) w.1 = j w.2 := fun w m => congrArg (fun x : W => j x.1.2) (LinearMap.congr_fun f ⟨w, m⟩)
  have z := nh n (W.map (fst _ _ _)) _ (by
    rintro _ ⟨w, m, rfl⟩
    refine ⟨⟨_, o w m d, rfl⟩, fun a q => ?_⟩
    obtain ⟨γ, u, v⟩ := h a q
    rw [u]
    exact ⟨⟨_, o w m γ, rfl⟩, (f _ (o w m γ)).trans ((LinearMap.congr_fun v _).trans (congrArg a.1 (f w m).symm))⟩)
  rw [show w.2 = 0 from ((s (W.map (snd _ _ _)) (by rintro γ _ ⟨w, m, rfl⟩; exact ⟨_, o w m γ, rfl⟩)).resolve_right fun t => j0 (LinearMap.ext fun x =>
    let ⟨w, m, q⟩ := t.ge (Submodule.mem_top (x := x)); q ▸ (f w m).symm.trans (z _ ⟨w, m, rfl⟩))).le ⟨w, m, rfl⟩]
  exact zero_mem _
end ProPGrothendieck.MotivicMarkedExtensions.S
