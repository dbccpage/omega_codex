import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.ChartStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def ChartHasReading : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (M : GaussModel b F) (k₁ : FinitePadicSubfield l) (t : F) h,
  Ac b.j k τ → k.1 ≤ k₁.1 → (∀ w : M.SpecialFibrePlace, ¬ M.Gd w → M.red w.1 t ∈ w.2.1) → (∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M with t := t, ff := h} w ↔ M.Gd w)) →
  ∃ k₀ : FinitePadicSubfield l, k₁.1 ≤ k₀.1 ∧ ∀ (k' : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k' ρ f R), k₀.1 ≤ k'.1 →
    ∃ (r : ℕ) (S : Sv P r), Nonempty (ModelInDiscsAtInfinity {M with t := t, ff := h} τ S.C)
def EveryReadingPreservesModule : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) ε a' (M : GaussModel b F) (k₁ : FinitePadicSubfield l),
  Ac b.j k τ → IsSupersingularParameter l ε a → ArtinSchreierPicard.Cor a' → k.1 ≤ k₁.1 → M.ActsWithinComponentClasses k₁ τ →
  ∃ T : Set M.SpecialFibrePlace, T.Finite ∧ ∀ t h, (∀ w ∈ T, M.red w.1 t ∈ w.2.1) → (∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M with t := t, ff := h} w ↔ M.Gd w)) →
    ∃ k₀ : FinitePadicSubfield l, k₁.1 ≤ k₀.1 ∧ ∀ (k' : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k' ρ f R) (E : El P b a ε), k₀.1 ≤ k'.1 →
      ∀ (r : ℕ) (S : Sv P r) (X : ModelInDiscsAtInfinity {M with t := t, ff := h} τ S.C), ∀ i u J, IsInducedByPoint X E i u J → ∃ j' ∈ InducedHomLattice X E, ∃ N ≠ (0 : ℤ), ∀ y z z', X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (a' ∘ y) z' → j' z = N • J z'
end PadicSections.G.LocalCurveModels
