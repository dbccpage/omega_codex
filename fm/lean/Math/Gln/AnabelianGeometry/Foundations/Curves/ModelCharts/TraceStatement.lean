import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.LiftUniquenessStatement
import Gln.AnabelianGeometry.Foundations.Statements.Models.OrdersOnModels
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def LiftsAndTracesOnAllParts : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) (ε : ℤˣ) (M : GaussModel b F)
    (r : ℕ) (E : Fin r → Type) [∀ ι, Field (E ι)] [∀ ι, Algebra Ω (E ι)] (p q : ∀ ι, F →ₐ[Ω] E ι) (i : Fin M.n) (v : PtL a (M.Fb i)) (c₀ : b.O),
  Ac b.j k τ → IsSupersingularParameter l ε a → b.r c₀ = a → (∀ ι, IsFunField Ω (E ι)) →
  ∃ (c : Pt a) (M' : GaussModel b F) (x y : F) (xc yc : κ) (u : Fin r → ∀ i₀, PtL a (M.Fb i₀)) (x' y' : Fin r → Fin M.n → F) (m : ℕ) (p₀ : Fin r → Fin M.n → Pt (b.j c₀)) (δ : ℝ) (T₀ : Set M.SpecialFibrePlace), δ < 1 ∧ T₀.Finite ∧ M.LiftsAffineCoordinates a i (v + ct a c) x y ∧ M.ValuationRangeLe M' ∧ (∀ ι (U : ValuationSubring (E ι)), LiesOverGaussPoint₂ b (p ι M.t) U → U.comap (q ι).toRingHom ∈ Set.range M'.V) ∧ (∀ i', x ∈ M'.V i' ∧ y ∈ M'.V i') ∧ (∃ pc : Pt a, HasAffineCoordinates₂ pc xc yc) ∧ (∀ i', M'.V i' ≠ M.V i → M'.red i' x = algebraMap κ (M'.Fb i') xc ∧ M'.red i' y = algebraMap κ (M'.Fb i') yc) ∧
    (∀ ι i₀, M.LiftsAffineCoordinates a i₀ (u ι i₀) (x' ι i₀) (y' ι i₀)) ∧ (∀ i₀ W, (⟨i₀, W⟩ : M.SpecialFibrePlace) ∉ T₀ → ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ ι D', ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) D' → ∃ pt : HPlace Ω (E ι) → Pt (b.j c₀), (∀ Q' ∈ D'.support, IsNearValues b Q' (q ι x) (q ι y) δ (pt Q')) ∧ IsNearValues b Q (x' ι i₀) (y' ι i₀) δ (l ^ m • (D'.sum fun Q' n => n • pt Q') + p₀ ι i₀))
def TracesToReadingsSummed : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) (ε : ℤˣ) (M : GaussModel b F) (k₁ : FinitePadicSubfield l)
    (r : ℕ) (E : Fin r → Type) [∀ ι, Field (E ι)] [∀ ι, Algebra Ω (E ι)] (p q : ∀ ι, F →ₐ[Ω] E ι) (cc : Fin r → ℤ) (a' : Pic Ω F →+ Pic Ω F) (i : Fin M.n) (v : PtL a (M.Fb i)) (c₀ : b.O)
    (c : Pt a) (M' : GaussModel b F) (x y : F) (xc yc : κ) (u : Fin r → ∀ i₀, PtL a (M.Fb i₀)) (x' y' : Fin r → Fin M.n → F) (m : ℕ) (p₀ : Fin r → Fin M.n → Pt (b.j c₀)) (δ : ℝ) (T₀ : Set M.SpecialFibrePlace),
  Ac b.j k τ → IsSupersingularParameter l ε a → k.1 ≤ k₁.1 → M.ActsWithinComponentClasses k₁ τ → b.r c₀ = a → (∀ ι, IsFunField Ω (E ι)) → (∀ (D : HDiv Ω F) (D' : ∀ ι, HDiv Ω (E ι)) (D'' : Fin r → HDiv Ω F), (∀ ι, ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) D (D' ι) ∧ ZarhinThetaJacobians.IsDivisorPushforward (q ι) (D' ι) (D'' ι)) → a' (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ ι, cc ι • D'' ι)) →
  δ < 1 → T₀.Finite → M.LiftsAffineCoordinates a i (v + ct a c) x y → M.ValuationRangeLe M' ∧ (∀ ι (U : ValuationSubring (E ι)), LiesOverGaussPoint₂ b (p ι M.t) U → U.comap (q ι).toRingHom ∈ Set.range M'.V) ∧ (∀ i', x ∈ M'.V i' ∧ y ∈ M'.V i') ∧ (∃ pc : Pt a, HasAffineCoordinates₂ pc xc yc) ∧ (∀ i', M'.V i' ≠ M.V i → M'.red i' x = algebraMap κ (M'.Fb i') xc ∧ M'.red i' y = algebraMap κ (M'.Fb i') yc) → (∀ ι i₀, M.LiftsAffineCoordinates a i₀ (u ι i₀) (x' ι i₀) (y' ι i₀)) → (∀ i₀ W, (⟨i₀, W⟩ : M.SpecialFibrePlace) ∉ T₀ → ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ ι D', ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) D' → ∃ pt : HPlace Ω (E ι) → Pt (b.j c₀), (∀ Q' ∈ D'.support, IsNearValues b Q' (q ι x) (q ι y) δ (pt Q')) ∧ IsNearValues b Q (x' ι i₀) (y' ι i₀) δ (l ^ m • (D'.sum fun Q' n => n • pt Q') + p₀ ι i₀)) →
  ∃ T : Set M.SpecialFibrePlace, T.Finite ∧ ∀ t h, (∀ w ∈ T, M.red w.1 t ∈ w.2.1) → (∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M with t := t, ff := h} w ↔ M.Gd w)) →
    ∃ k₀ : FinitePadicSubfield l, k₁.1 ≤ k₀.1 ∧ ∀ (k' : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k' ρ f R) (E' : El P b a ε), k₀.1 ≤ k'.1 → E'.la.1 = b.j c₀ →
      ∀ (rr : ℕ) (S : Sv P rr) (X : ModelInDiscsAtInfinity {M with t := t, ff := h} τ S.C) (J : CoverHom E' S), IsInducedByPoint X E' i v J →
        ∃ Js : Fin r → Fin M.n → CoverHom E' S, (∀ ι i₀, IsInducedByPoint X E' i₀ (u ι i₀) (Js ι i₀)) ∧
          ∀ y z z', X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (a' ∘ y) z' → (∑ ι, ∑ i₀, cc ι • Js ι i₀) z = ((l : ℤ) ^ m) • J z'
end PadicSections.G.LocalCurveModels
