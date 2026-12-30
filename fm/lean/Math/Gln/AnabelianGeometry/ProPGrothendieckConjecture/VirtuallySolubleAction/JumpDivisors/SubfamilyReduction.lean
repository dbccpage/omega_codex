import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem h7_sub {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] (U : Subgroup Q) : ∃ O ≤ U, ∀ y, y ∈ O ↔ y ∈ U ∧ ∀ f : Q → ZMod p, IsZeroExtendedHom U f → f y = 0 := by
  have z : ∀ f : Q → ZMod p, IsZeroExtendedHom U f → ∀ a ∈ U, ∀ b ∈ U, f (a * b) = f a + f b := fun f h => h.2.2
  have o : ∀ f : Q → ZMod p, IsZeroExtendedHom U f → f 1 = 0 := fun f h => by simpa using z f h 1 (one_mem _) 1 (one_mem _)
  exact ⟨⟨⟨⟨{y | y ∈ U ∧ ∀ f : Q → ZMod p, IsZeroExtendedHom U f → f y = 0}, fun a b => ⟨mul_mem a.1 b.1, fun f h => by rw [z f h _ a.1 _ b.1, a.2 f h, b.2 f h, add_zero]⟩⟩, one_mem _, o⟩,
    fun a => ⟨inv_mem a.1, fun f h => by simpa [o f h, a.2 f h] using (z f h _ a.1 _ (inv_mem a.1)).symm⟩⟩, fun _ a => a.1, fun _ => .rfl⟩
theorem h7_core (g7 : G7) (g8 : G8) : H7 := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U h8 h9 a2 ph i
  obtain ⟨O, h, e⟩ := h7_sub (p := p) U
  exact g8 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8 h9 O h e a2 (g7 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8 h9 O h e a2 ph i)
theorem h7_of (_ : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) : G7 → G8 → H7 := h7_core
end ProPGrothendieck.VirtuallySolubleAction
