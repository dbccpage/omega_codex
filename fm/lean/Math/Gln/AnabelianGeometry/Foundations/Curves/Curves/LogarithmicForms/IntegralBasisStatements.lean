import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.Defs

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def IsIntegralHolomorphicForm {E : Type} [Field E] {O : ValuationSubring E} {FZ Fb : Type} [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (G : V.GoodRed E O FZ Fb)
    (ω : KaehlerDifferential E FZ) : Prop :=
  G.IsIntForm ω ∧ PadicSections.O.FormIn (k := E) 0 ω

def DeckEigenProjection : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (ta : ConstantPreservingAut₃ E FZ) (l : ℕ) (JJ : Finset (ZMod l)) (ζ : E),
    V.ClosedRk1 E ((PadicComplexInt q).comap io) → G.NoDefect → Nat.Coprime l q → 1 < l →
    (∀ c : E, ta.σ (algebraMap E FZ c) = algebraMap E FZ c) → ta.σ ^ l = 1 →
    (∀ f : FZ, f ∈ G.A ↔ ta.σ f ∈ G.A) → IsPrimitiveRoot ζ l →
    ∃ p : KaehlerDifferential E FZ →ₗ[E] KaehlerDifferential E FZ, p ∘ₗ p = p ∧
      (∀ ω, IsIntegralHolomorphicForm G ω → IsIntegralHolomorphicForm G (p ω)) ∧
      ∀ ω, IsIntegralHolomorphicForm G ω → (FormInIsotypicPart ta l JJ ζ ω ↔ p ω = ω)

def ReducedFormsSpan : Prop :=
  V.FormReductionWellDefinedRankOne.{0} → V.IntegralFormsReduceAndLiftRankOne.{0} → V.Api_RedPlace5.{0} →
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (ta : ConstantPreservingAut₃ E FZ) (l : ℕ) (JJ : Finset (ZMod l)) (ζ : E)
    (tab : ConstantPreservingAut₃ (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb) (ζb : (IsLocalRing.ResidueField ((PadicComplexInt q).comap io))),
    V.ClosedRk1 E ((PadicComplexInt q).comap io) → G.NoDefect → Nat.Coprime l q → 1 < l →
    (∀ c : E, ta.σ (algebraMap E FZ c) = algebraMap E FZ c) → ta.σ ^ l = 1 →
    (∀ f : FZ, f ∈ G.A ↔ ta.σ f ∈ G.A) → IsPrimitiveRoot ζ l →
    (∀ f ∈ G.A, G.red (ta.σ f) = tab.σ (G.red f)) →
    (∀ hz : ζ ∈ (PadicComplexInt q).comap io, IsLocalRing.residue _ ⟨ζ, hz⟩ = ζb) →
    Submodule.span (IsLocalRing.ResidueField ((PadicComplexInt q).comap io))
        {ωb | ∃ ω, IsIntegralHolomorphicForm G ω ∧ FormInIsotypicPart ta l JJ ζ ω ∧ G.FormRedTo ω ωb} =
      Submodule.span (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) {ωb | PadicSections.O.FormIn 0 ωb ∧ FormInIsotypicPart tab l JJ ζb ωb}

def IdempotentFixedFree : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (g : ℕ) (P : Matrix (Fin g) (Fin g) O),
    P * P = P →
    ∃ (n : ℕ) (u : Fin n → Fin g → O), (∀ i, P *ᵥ u i = u i) ∧
      (∀ v : Fin g → O, P *ᵥ v = v → ∃! c : Fin n → O, v = ∑ i, c i • u i) ∧
      n = (P.map (IsLocalRing.residue O)).rank

def ReductionOfIntegralBasis : Prop :=
  V.FormReductionWellDefinedRankOne.{0} →
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (g : ℕ) (et : Fin g → KaehlerDifferential E FZ),
    V.ClosedRk1 E ((PadicComplexInt q).comap io) → G.NoDefect → IsIntegralHolomorphicBasis G et →
    ∃ etb : Fin g → KaehlerDifferential (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb, LinearIndependent (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) etb ∧
      ∀ c : Fin g → (PadicComplexInt q).comap io,
        G.FormRedTo (∑ j, algebraMap E FZ (c j : E) • et j)
          (∑ j, IsLocalRing.residue _ (c j) • etb j)

def FormsUniformPresentation : Prop :=
  ∀ (E FZ : Type) [Field E] [Field FZ] [Algebra E FZ] (h : ℕ)
    (et : Fin h → KaehlerDifferential E FZ),
    ∃ (r : ℕ) (ea eb : Fin h → Fin r → FZ),
      ∀ j, et j = ∑ k, ea j k • KaehlerDifferential.D E FZ (eb j k)

def OrbitFormsEqSpan : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D →
    PadicSections.Y.OrbitNewForms D.q D.C.l D.cZq =
      Submodule.span D.kq {ω | PadicSections.O.FormIn 0 ω ∧ FormInIsotypicPart D.σq D.C.l D.C.ResidueIndexSet D.ζq ω}

def IntegralFormBasisExists : Prop :=
  V.FormReductionWellDefinedRankOne.{0} → V.IntegralFormsReduceAndLiftRankOne.{0} → V.Api_RedPlace5.{0} →
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∃ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl

def IntegralFormBasisOfStages : Prop :=
  ExistsIntegralHolomorphicBasis → DeckEigenProjection → ReducedFormsSpan → IdempotentFixedFree → ReductionOfIntegralBasis →
    FormsUniformPresentation → OrbitFormsEqSpan → IntegralFormBasisExists

theorem integralFormBasisExists_of_stages (h0 : ExistsIntegralHolomorphicBasis) (h1 : DeckEigenProjection) (h2 : ReducedFormsSpan)
    (h3 : IdempotentFixedFree) (h4 : ReductionOfIntegralBasis) (h5 : FormsUniformPresentation) (h6 : OrbitFormsEqSpan)
    (h7 : IntegralFormBasisOfStages) : IntegralFormBasisExists :=
  h7 h0 h1 h2 h3 h4 h5 h6

end K
end PadicSections
