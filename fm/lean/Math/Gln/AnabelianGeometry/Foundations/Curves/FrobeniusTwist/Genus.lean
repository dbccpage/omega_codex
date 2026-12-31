import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PowerIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.GenusInvariance

noncomputable section

open Classical

namespace PadicSections.G.GenusUniqueness

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.TwistPowerIsomorphism

theorem genus_unique {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {g g' : ℤ}
    (h1 : PadicSections.B.IsGenus Ω F g) (h2 : PadicSections.B.IsGenus Ω F g') : g = g' := by
  obtain ⟨a1, D1, e1⟩ := h1
  obtain ⟨a2, D2, e2⟩ := h2
  have := (a1 D2).2
  have := (a2 D1).2
  omega

theorem gen_holds : PadicSections.G.PropertyStatements.Gen := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ i j hT
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hU.1
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap Ω C₁.F).injective p
  let σ : Ω ≃+* Ω := iterateFrobeniusEquiv Ω p i
  have he : ∀ a, Φ hT (algebraMap Ω C₁.F a) = algebraMap Ω C.F (σ a) := fun a => by
    rw [Φ_alg]; simp [σ, iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  have h := (PadicSections.G.GenusTransportEquiv.genus_iff (Φ hT) σ he (C₁.g : ℤ)).1 hC₁.2.1
  have h2 := genus_unique h hC.2.1
  exact_mod_cast h2

end PadicSections.G.GenusUniqueness
