import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.FinitePointsReduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def TranslateLiftsOnParts : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) (ε : ℤˣ) (M : GaussModel b F) (r : ℕ) (E : Fin r → Type) [∀ ι, Field (E ι)] [∀ ι, Algebra Ω (E ι)] (p q : ∀ ι, F →ₐ[Ω] E ι) (i : Fin M.n) (v : PtL a (M.Fb i)),
  Ac b.j k τ → IsSupersingularParameter l ε a → (∀ ι, IsFunField Ω (E ι)) →
  ∃ (c : Pt a) (M' : GaussModel b F) (x y : F) (xc yc : κ), M.LiftsAffineCoordinates a i (v + ct a c) x y ∧ M.ValuationRangeLe M' ∧ (∀ ι (U : ValuationSubring (E ι)), LiesOverGaussPoint₂ b (p ι M.t) U → U.comap (q ι).toRingHom ∈ Set.range M'.V) ∧ (∀ i', x ∈ M'.V i' ∧ y ∈ M'.V i') ∧ (∃ pc : Pt a, HasAffineCoordinates₂ pc xc yc) ∧ (∀ i', M'.V i' ≠ M.V i → M'.red i' x = algebraMap κ (M'.Fb i') xc ∧ M'.red i' y = algebraMap κ (M'.Fb i') yc)
def TracesUniformPrimePower : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) (ε : ℤˣ) (M : GaussModel b F) (r : ℕ) (E : Fin r → Type) [∀ ι, Field (E ι)] [∀ ι, Algebra Ω (E ι)] (p q : ∀ ι, F →ₐ[Ω] E ι) (i : Fin M.n) (v : PtL a (M.Fb i)) (c₀ : b.O) (c : Pt a) (M' : GaussModel b F) (x y : F) (xc yc : κ),
  Ac b.j k τ → IsSupersingularParameter l ε a → b.r c₀ = a → (∀ ι, IsFunField Ω (E ι)) → M.LiftsAffineCoordinates a i (v + ct a c) x y → M.ValuationRangeLe M' ∧ (∀ ι (U : ValuationSubring (E ι)), LiesOverGaussPoint₂ b (p ι M.t) U → U.comap (q ι).toRingHom ∈ Set.range M'.V) ∧ (∀ i', x ∈ M'.V i' ∧ y ∈ M'.V i') ∧ (∃ pc : Pt a, HasAffineCoordinates₂ pc xc yc) ∧ (∀ i', M'.V i' ≠ M.V i → M'.red i' x = algebraMap κ (M'.Fb i') xc ∧ M'.red i' y = algebraMap κ (M'.Fb i') yc) →
  ∃ (u : Fin r → ∀ i₀, PtL a (M.Fb i₀)) (x' y' : Fin r → Fin M.n → F) (m : ℕ) (p₀ : Fin r → Fin M.n → Pt (b.j c₀)) (δ : ℝ) (T₀ : Set M.SpecialFibrePlace),
    δ < 1 ∧ T₀.Finite ∧ (∀ ι i₀, M.LiftsAffineCoordinates a i₀ (u ι i₀) (x' ι i₀) (y' ι i₀)) ∧ (∀ i₀ W, (⟨i₀, W⟩ : M.SpecialFibrePlace) ∉ T₀ → ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ ι D', ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) D' → ∃ pt : HPlace Ω (E ι) → Pt (b.j c₀), (∀ Q' ∈ D'.support, IsNearValues b Q' (q ι x) (q ι y) δ (pt Q')) ∧ IsNearValues b Q (x' ι i₀) (y' ι i₀) δ (l ^ m • (D'.sum fun Q' n => n • pt Q') + p₀ ι i₀))
theorem liftsAndTracesOnAllParts_of (h1 : TranslateLiftsOnParts) (h2 : TracesUniformPrimePower) : LiftsAndTracesOnAllParts := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M r E _ _ p q i v c₀ hA hS hc₀ hff
  obtain ⟨c, M', x, y, xc, yc, hL, hMod⟩ := h1 l Ω κ F b k τ a ε M r E p q i v hA hS hff
  obtain ⟨u, x', y', m, p₀, δ, T₀, hδ, hT₀, hL', hR⟩ := h2 l Ω κ F b k τ a ε M r E p q i v c₀ c M' x y xc yc hA hS hc₀ hff hL hMod
  exact ⟨c, M', x, y, xc, yc, u, x', y', m, p₀, δ, T₀, hδ, hT₀, hL, hMod.1, hMod.2.1, hMod.2.2.1, hMod.2.2.2.1, hMod.2.2.2.2, hL', hR⟩
theorem readingForFinitelyManyPoints_of_lifts_traces (h1 : TranslateLiftsOnParts) (h2 : TracesUniformPrimePower) (hs : TracesToReadingsSummed) : ReadingForFinitelyManyPoints := readingForFinitelyManyPoints_of_tracesOnParts (liftsAndTracesOnAllParts_of h1 h2) hs
end PadicSections.G.LocalCurveModels
