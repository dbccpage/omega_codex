import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.PlacesExistence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionPlaces.Stabiliser

noncomputable section
namespace PadicSections
namespace G
namespace TowerPlaceReductionUnique₂

open PadicSections.B PadicSections.V LayerPlaceReduction LayerReductionUnique TowerPlaceReductionExists₂

theorem un {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    [Algebra E A] [IsScalarTower E F A] {l : ℕ} {S0 : Set (HPlace E F)}
    {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {Tb : Type} [Field Tb] [Algebra Fb Tb] (halgT : Algebra.IsAlgebraic Fb Tb)
    (hAc : IsAlgClosed A) (halgA : Algebra.IsAlgebraic F A)
    (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    (R : GoodReductionWithPlaces E O F Fb S0)
    (B : ValuationSubring (twT E F A l S0))
    (hBc : B.comap (algebraMap F (twT E F A l S0)) = R.Gr.A)
    (r : B →+* Tb) (hrs : Function.Surjective r)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT E F A l S0) < 1)
    (hrF : ∀ (x : F) (h : algebraMap F (twT E F A l S0) x ∈ B),
      r ⟨_, h⟩ = algebraMap Fb Tb (R.Gr.red x))
    (W : ValuationSubring (twT E F A l S0)) (hW : W ≠ ⊤)
    (hc : ∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W) (V₁ V₂ : ValuationSubring Tb)
    (g₁ : Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V₁)
    (g₂ : Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V₂)
    (h₁ : Red B r W V₁) (h₂ : Red B r W V₂) : V₁ = V₂ := by
  ext t
  obtain ⟨f, rfl⟩ := hrs t
  obtain ⟨M, hfd, hgal, hdeg, hunr, hle, hsM⟩ :=
    lay halgT hAc halgA hE hl hl0 R B hBc r hrs hrk hrF {((f : twT E F A l S0) : A)} (by
      intro x hx
      rw [Finset.mem_singleton.1 hx]
      exact (f : twT E F A l S0).2)
  have := hfd; have := hgal
  exact ((layer halgT hE hl hl0 R B hBc r hrk hrF M hdeg hunr hle).1 W hW hc).2.1 V₁ V₂ g₁ g₂
    (h₁ M hfd hgal hdeg hunr hle) (h₂ M hfd hgal hdeg hunr hle) f
    (hsM _ (Finset.mem_singleton_self _))

theorem tower_reduction_place_lies_over {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    [Algebra E A] [IsScalarTower E F A] {l : ℕ} {S0 : Set (HPlace E F)}
    {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {Tb : Type} [Field Tb] [Algebra Fb Tb] (halgT : Algebra.IsAlgebraic Fb Tb)
    (hAc : IsAlgClosed A) (halgA : Algebra.IsAlgebraic F A)
    (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    (R : GoodReductionWithPlaces E O F Fb S0)
    (B : ValuationSubring (twT E F A l S0))
    (hBc : B.comap (algebraMap F (twT E F A l S0)) = R.Gr.A)
    (r : B →+* Tb) (hrs : Function.Surjective r)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT E F A l S0) < 1)
    (hrF : ∀ (x : F) (h : algebraMap F (twT E F A l S0) x ∈ B),
      r ⟨_, h⟩ = algebraMap Fb Tb (R.Gr.red x))
    (W : ValuationSubring (twT E F A l S0)) (hW : W ≠ ⊤)
    (hc : ∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W) (V : ValuationSubring Tb)
    (g : Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V) (h : Red B r W V)
    (P : HPlace E F) (hP : P.1 = W.comap (algebraMap F _))
    (Q : HPlace (IsLocalRing.ResidueField O) Fb) (hQ : Q.1 = V.comap (algebraMap Fb Tb)) :
    R.Gr.RedAt P Q := by
  obtain ⟨M, hfd, hgal, hdeg, hunr, hle, -⟩ :=
    lay halgT hAc halgA hE hl hl0 R B hBc r hrs hrk hrF ∅ (by simp)
  have := hfd; have := hgal
  exact ((layer halgT hE hl hl0 R B hBc r hrk hrF M hdeg hunr hle).1 W hW hc).2.2 V g
    (h M hfd hgal hdeg hunr hle) P hP Q hQ

theorem inj {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    [Algebra E A] [IsScalarTower E F A] {l : ℕ} {S0 : Set (HPlace E F)}
    {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {Tb : Type} [Field Tb] [Algebra Fb Tb] (halgT : Algebra.IsAlgebraic Fb Tb)
    (hAc : IsAlgClosed A) (halgA : Algebra.IsAlgebraic F A)
    (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    (R : GoodReductionWithPlaces E O F Fb S0)
    (B : ValuationSubring (twT E F A l S0))
    (hBc : B.comap (algebraMap F (twT E F A l S0)) = R.Gr.A)
    (r : B →+* Tb) (hrs : Function.Surjective r)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT E F A l S0) < 1)
    (hrF : ∀ (x : F) (h : algebraMap F (twT E F A l S0) x ∈ B),
      r ⟨_, h⟩ = algebraMap Fb Tb (R.Gr.red x))
    (W₁ W₂ : ValuationSubring (twT E F A l S0)) (hW₁ : W₁ ≠ ⊤) (hW₂ : W₂ ≠ ⊤)
    (hc₁ : ∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W₁)
    (hc₂ : ∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W₂)
    (ho₁ : twOverSet E F S0 _ W₁) (ho₂ : twOverSet E F S0 _ W₂) (V : ValuationSubring Tb)
    (g : Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V)
    (h₁ : Red B r W₁ V) (h₂ : Red B r W₂ V) : W₁ = W₂ := by
  ext x
  obtain ⟨M, hfd, hgal, hdeg, hunr, hle, hsM⟩ :=
    lay halgT hAc halgA hE hl hl0 R B hBc r hrs hrk hrF {(x : A)} (by
      intro y hy
      rw [Finset.mem_singleton.1 hy]
      exact x.2)
  have := hfd; have := hgal
  have e := (layer halgT hE hl hl0 R B hBc r hrk hrF M hdeg hunr hle).2 W₁ W₂ hW₁ hW₂ hc₁ hc₂
    ho₁ ho₂ V g (h₁ M hfd hgal hdeg hunr hle) (h₂ M hfd hgal hdeg hunr hle)
  have hxM : (x : A) ∈ M := hsM _ (Finset.mem_singleton_self _)
  have key : ∀ y : M, (IntermediateField.inclusion hle y ∈ W₁ ↔
      IntermediateField.inclusion hle y ∈ W₂) := fun y =>
    Iff.of_eq (congrArg (fun P : ValuationSubring M => y ∈ P) e)
  exact key ⟨x, hxM⟩

end TowerPlaceReductionUnique₂
end G
end PadicSections
