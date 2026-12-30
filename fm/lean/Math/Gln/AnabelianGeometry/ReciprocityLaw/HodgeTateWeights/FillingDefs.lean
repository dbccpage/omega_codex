import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField

def Extension.IsClosedSurface {K : Type} [Field K] (X : Extension K) : Prop :=
  ∃ g, 2 ≤ g ∧ X.HasType g 0

theorem Extension.IsClosedSurface.cuspGroups {K : Type} [Field K] {X : Extension K}
    (h : X.IsClosedSurface) : X.cuspGroups = ∅ := by
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  simp [h]

theorem Extension.IsClosedSurface.isHyperbolic {K : Type} [Field K] {X : Extension K}
    (h : X.IsClosedSurface) : X.IsHyperbolic := by
  refine ⟨?_, by simp [Extension.cuspidal, h.cuspGroups]⟩
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, 0, by omega, h⟩

structure Extension.Level.Filling {K : Type} [Field K] {X : Extension K} (Y : X.Level)
    (X' : Extension Y.L) where
  map : Y.R →* X'.E
  continuous : Continuous map
  surjective : Function.Surjective map
  proj_map : ∀ r, X'.proj (map r) = Y.proj r
  ker : (map.ker : Set Y.R) = closure (Subgroup.closure {r : Y.R | (r : X.E) ∈ X.cuspidal})
  cuspGroups : X'.cuspGroups = ∅

namespace Weights

def FillingsExist : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ R : OpenSubgroup X.E, ∃ (Y : X.Level) (X' : Extension Y.L),
      Y.R ≤ R ∧ Nonempty (Y.Filling X') ∧ X'.IsClosedSurface

structure Inherits {K : Type} [Field K] [NumberField K] {X : Extension K} (Y : X.Level)
    (X' : Extension Y.L) : Prop where
  abelian : ∀ (ℓ : ℕ) [Fact ℓ.Prime], X.Abelian ℓ → X'.Abelian ℓ
  finitelyRamified : ∀ (ℓ : ℕ) [Fact ℓ.Prime], X.FinitelyRamified ℓ → X'.FinitelyRamified ℓ
  noFiniteConstituent : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ (Z : X.Level) (V : Z.Layer ℓ), ¬ HasFiniteConstituent V.ρ) →
    ∀ (Z : X'.Level) (V : Z.Layer ℓ), ¬ HasFiniteConstituent V.ρ
  weights : ∀ w ∈ placesOver Y.L {v | X.WeightsAt v}, X'.WeightsAt w
  isAbelian : ∀ (ℓ : ℕ) [Fact ℓ.Prime], X'.Abelian ℓ → ∀ V : Y.Layer ℓ, IsAbelian V.ρ

def FillingsInherit : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (Y : X.Level) (X' : Extension Y.L), Y.Filling X' → Inherits Y X'

def CurveOfFillings : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    (∀ (Y : X.Level) (X' : Extension Y.L), Y.Filling X' → X'.IsClosedSurface →
      Nonempty (X'.Model Y.L)) → Nonempty (X.Model K)

def CurveOfAbelianPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    {v : Place K | ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∈ v.asIdeal →
      X.Abelian ℓ}.HasDirichletDensity 1 → Nonempty (X.Model K)

end Weights
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
