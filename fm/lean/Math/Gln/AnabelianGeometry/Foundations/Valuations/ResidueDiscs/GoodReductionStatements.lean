import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.ValuationFromInertia
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

def DiscUnitReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)),
    IsClosedEquicharRankOneValuedField E O → ∀ (R : GoodReductionWithPlaces E O F Fb S) (f : F), f ∈ R.Gr.A → R.Gr.A.valuation f = 1 →
    ∀ W : HPlace (IsLocalRing.ResidueField O) Fb,
      (∀ P' : HPlace E F, R.Gr.RedAt P' W → P'.1.valuation f = 1) →
    ∀ P : HPlace E F, R.Gr.RedAt P W →
      W.1.valuation (R.Gr.red f) = 1 ∧ ∃ (a : E) (ha : a ∈ O),
        P.1.valuation (f - algebraMap E F a) < 1 ∧
        W.1.valuation (R.Gr.red f - algebraMap _ Fb (IsLocalRing.residue O ⟨a, ha⟩)) < 1

def DiscParameterReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)),
    IsClosedEquicharRankOneValuedField E O → ∀ (R : GoodReductionWithPlaces E O F Fb S) (θ₀ : F), θ₀ ∈ R.Gr.A →
    ∀ W : HPlace (IsLocalRing.ResidueField O) Fb, IsUnif W (R.Gr.red θ₀) →
      (∀ P' : HPlace E F, R.Gr.RedAt P' W → θ₀ ∈ P'.1) →
    ∀ P : HPlace E F, R.Gr.RedAt P W →
      ∃ a : E, O.valuation a < 1 ∧ P.1.valuation (θ₀ - algebraMap E F a) < 1 ∧
        θ₀ - algebraMap E F a ∈ R.Gr.A ∧ R.Gr.A.valuation (θ₀ - algebraMap E F a) = 1 ∧
        R.Gr.red (θ₀ - algebraMap E F a) = R.Gr.red θ₀ ∧ IsUnif P (θ₀ - algebraMap E F a) ∧
        ∀ P' : HPlace E F, R.Gr.RedAt P' W → P' ≠ P →
          P'.1.valuation (θ₀ - algebraMap E F a) = 1

def InertiaPreservesReduction : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (L : Type) [Field L]
    [Algebra k L] [Algebra (IsLocalRing.ResidueField O) L] (F : Type) [Field F] [Algebra E F]
    [Algebra L F], IsClosedEquicharRankOneValuedField E O →
    (∀ c : k, algebraMap E F (algebraMap k E c) = algebraMap L F (algebraMap k L c)) →
    IntermediateField.adjoin E (Set.range (algebraMap L F)) = ⊤ →
    ∀ G : GoodRed E O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      (∀ (ι : Type) (b : ι → L), LinearIndependent k b → ∀ (s : Finset ι) (c : ι → E),
          (∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i)) ∈ G.A ↔ ∀ i ∈ s, c i ∈ O) →
    ∀ (σ : ConstantPreservingAut₃ E F) (ρ : E ≃+* E), (∀ a : L, σ.σ (algebraMap L F a) = algebraMap L F a) →
      (∀ x : E, σ.σ (algebraMap E F x) = algebraMap E F (ρ x)) →
      (∀ x : E, x ∈ O ↔ ρ x ∈ O) → (∀ x ∈ O, O.valuation (ρ x - x) < 1) →
      (∀ f : F, f ∈ G.A ↔ σ.σ f ∈ G.A) ∧ (∀ f ∈ G.A, G.A.valuation (σ.σ f - f) < 1) ∧
        ∀ (P : HPlace E F) (W : HPlace (IsLocalRing.ResidueField O) L),
          G.RedAt (HPlace.push σ P) W ↔ G.RedAt P W

end FrobeniusTraceConstantExtension
end G
end PadicSections
