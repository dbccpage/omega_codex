import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.ReductionOfDerivations.Basic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.KahlerDifferentialsRank

noncomputable section

namespace PadicSections
namespace Z

open B V

def RFwdCut_BddDer : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    IsAlgClosed E → ∀ G : GoodRed E O F Fb, G.NoDefect →
    ∃ de : Derivation E F F, (∀ a ∈ G.A, de a ∈ G.A) ∧ ∃ a ∈ G.A, G.A.valuation (de a) = 1

def RFwdCut_Induce : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (de : Derivation E F F), (∀ a ∈ G.A, de a ∈ G.A) →
    ∃ deb : Derivation (IsLocalRing.ResidueField O) Fb Fb, ∀ a ∈ G.A, deb (G.red a) = G.red (de a)

def RFwdCut_Ddt : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O → ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ t ∈ G.A,
    KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t) ≠ 0 →
    ∃ D : Derivation E F F, D t = 1 ∧ (∀ a ∈ G.A, D a ∈ G.A) ∧ ∀ a ∈ G.A,
      KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red a) =
        G.red (D a) • KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t)

theorem RFwdCut_wd (h3 : RFwdCut_Ddt) : FormReductionWellDefinedRankOne.{0} := by
  intro E _ O F _ _ Fb _ _ hc _ G hG ω ωb ωb' h1 h2
  obtain ⟨h, t, hh, ht, hdt, hω, hωb⟩ := h1
  obtain ⟨h', t', hh', ht', -, hω', hωb'⟩ := h2
  obtain ⟨D, hD1, hDA, hDr⟩ := h3 E O F Fb hc G hG t ht hdt
  have key : h = h' * D t' := by
    have := congrArg D.liftKaehlerDifferential (hω.symm.trans hω')
    simpa [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, hD1] using this
  rw [hωb, hωb', hDr t' ht', smul_smul, key, RFwdBase_red_mul G hh' (hDA t' ht')]

end Z
end PadicSections
