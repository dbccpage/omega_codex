import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData

def PolynomialModelLevelOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
  ∃ Lr : Submodule (TruncatedWittModel.PowerQuotientRing (W0 X om) (p : W0 X om) 1) ((TargetPolynomialModel X om).A 1), Lr ≤ (TargetPolynomialModel X om).L 1 ∧
    Module.finrank (TruncatedWittModel.PowerQuotientRing (W0 X om) (p : W0 X om) 1) Lr = 2 ∧
    (∀ d, ∀ x ∈ Lr, (TargetPolynomialModel X om).T d 1 x ∈ Lr) ∧ (∀ d ∈ GapLetters X, Set.BijOn ((TargetPolynomialModel X om).T d 1) Lr Lr) ∧
    (∀ u : List (SiV X), u ≠ [] → (∀ d ∈ u, d ∈ BackgroundLetterSet X) → ∃ x ∈ Lr, (TargetPolynomialModel X om).ModelWordOperator 1 u x ≠ 0) ∧
    (∃ u : List (SiV X), u ≠ [] ∧ (∀ d ∈ u, d ∈ BackgroundLetterSet X) ∧
      Module.finrank (TruncatedWittModel.PowerQuotientRing (W0 X om) (p : W0 X om) 1)
        (TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 u) ((TargetPolynomialModel X om).L 1)) = 1) ∧
    ∃ u : List (SiV X), u ≠ [] ∧ (∀ d ∈ u, d ∈ GapLetters X) ∧
      TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 u) ((TargetPolynomialModel X om).L 1) = Lr

def PolynomialModelWordCompression : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → (TargetPolynomialModel X om).IsNonemptyWordModel →
  ∀ e, FFv (TargetPolynomialModel X om) (GapLetters X) e → (∀ κ, e κ * e κ = e κ) →
    Module.finrank (TruncatedWittModel.PowerQuotientRing (W0 X om) (p : W0 X om) 1) (LinearMap.range (e 1)) = 2 →
    ∀ κ (a : LinearMap.range (e κ) →ₗ[TruncatedWittModel.PowerQuotientRing (W0 X om) (p : W0 X om) κ] LinearMap.range (e κ)),
      LinearMap.det a = 1 →
      ∃ g, FFv (TargetPolynomialModel X om) (GapLetters X) g ∧ ∀ x : LinearMap.range (e κ), e κ (g κ (e κ x)) = (a x : (TargetPolynomialModel X om).L κ)

theorem tgtFacts_of (hA : TgtAx2) (h1 : PolynomialModelLevelOne) (h2 : PolynomialModelWordCompression) : TgtFacts := by
  intro p _ K _ X hX om hom
  exact ⟨h1 p K X hX om hom, h2 p K X hX om hom (hA p K X hX om hom)⟩

end Hzk
end G
end PadicSections
