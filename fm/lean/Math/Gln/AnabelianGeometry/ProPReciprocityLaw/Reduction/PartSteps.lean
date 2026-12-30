import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Family Motives

def TorsionIsAlgebraic : Prop :=
  ∀ (p g a : ℕ) [Fact p.Prime] (Ω : Matrix (Fin g) (Fin g) ℂ), p ≠ 2 → IsPeriodMatrix Ω →
    ∃ T : Finset ℂ, (∀ z ∈ T, IsAlgebraic (moduliField Ω) z) ∧ ∀ σ γ, (∀ z ∈ T, σ z = z) →
      IsTateMatrix (l := p) σ Ω Ω γ → γ.map (PadicInt.toZModPow a) = 1

def PartsHaveGoodReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (j : PadicAlgCl p →+* ℂ) (S : Set (PadicAlgCl p))
    (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V]
    (R : (PadicAlgCl p ≃+* PadicAlgCl p) → Module.End (PadicAlgCl p) V) (A : Part j S R), p ≠ 2 →
    (∀ c, ι (j c) = (c : ℂ_[p])) → 1 < Module.finrank (PadicAlgCl p) V →
    (∀ s ∈ localGalois p, Submodule.span (PadicAlgCl p) (R '' s) = ⊤) →
    HasGoodReduction ι.toRingHom A.Ω

end MainClauses.AnabelianReciprocity.ProP.Reduction
