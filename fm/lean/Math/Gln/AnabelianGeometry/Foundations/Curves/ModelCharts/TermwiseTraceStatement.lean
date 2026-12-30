import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.UniformTraces
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def TracesTermwisePrimePower : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) (ε : ℤˣ) (M : GaussModel b F) (r : ℕ) (E : Fin r → Type) [∀ ι, Field (E ι)] [∀ ι, Algebra Ω (E ι)] (p q : ∀ ι, F →ₐ[Ω] E ι) (i : Fin M.n) (v : PtL a (M.Fb i)) (c₀ : b.O) (c : Pt a) (M' : GaussModel b F) (x y : F) (xc yc : κ),
  Ac b.j k τ → IsSupersingularParameter l ε a → b.r c₀ = a → (∀ ι, IsFunField Ω (E ι)) → M.LiftsAffineCoordinates a i (v + ct a c) x y → M.ValuationRangeLe M' ∧ (∀ ι (U : ValuationSubring (E ι)), LiesOverGaussPoint₂ b (p ι M.t) U → U.comap (q ι).toRingHom ∈ Set.range M'.V) ∧ (∀ i', x ∈ M'.V i' ∧ y ∈ M'.V i') ∧ (∃ pc : Pt a, HasAffineCoordinates₂ pc xc yc) ∧ (∀ i', M'.V i' ≠ M.V i → M'.red i' x = algebraMap κ (M'.Fb i') xc ∧ M'.red i' y = algebraMap κ (M'.Fb i') yc) →
  ∃ (u : Fin r → ∀ i₀, PtL a (M.Fb i₀)) (x' y' : Fin r → Fin M.n → F) (mm : Fin r → Fin M.n → ℕ) (p₀ : Fin r → Fin M.n → Pt (b.j c₀)) (δ : ℝ) (T₀ : Set M.SpecialFibrePlace),
    δ < 1 ∧ T₀.Finite ∧ (∀ ι i₀, M.LiftsAffineCoordinates a i₀ (u ι i₀) (x' ι i₀) (y' ι i₀)) ∧
    (∀ i₀ W, (⟨i₀, W⟩ : M.SpecialFibrePlace) ∉ T₀ → ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ ι D', ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) D' → ∃ pt : HPlace Ω (E ι) → Pt (b.j c₀),
      (∀ Q' ∈ D'.support, IsNearValues b Q' (q ι x) (q ι y) δ (pt Q')) ∧ IsNearValues b Q (x' ι i₀) (y' ι i₀) δ (l ^ mm ι i₀ • (D'.sum fun Q' n => n • pt Q') + p₀ ι i₀))
def TermMulPrimePower : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (c₀ : b.O) (i₀ : Fin M.n)
    (u : PtL (b.r c₀) (M.Fb i₀)) (x y : F) (δ : ℝ) (R : HPlace Ω F → Pt (b.j c₀) → Prop) (T : Set (HPlace κ (M.Fb i₀))) (k : ℕ),
  IsLegendreParameter (b.r c₀) → δ < 1 → T.Finite → M.LiftsAffineCoordinates _ i₀ u x y → (∀ W ∉ T, ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ P, R Q P → IsNearValues b Q x y δ P) →
  ∃ (u' : PtL (b.r c₀) (M.Fb i₀)) (x' y' : F) (p₁ : Pt (b.j c₀)) (δ' : ℝ) (T' : Set (HPlace κ (M.Fb i₀))),
    δ' < 1 ∧ T'.Finite ∧ M.LiftsAffineCoordinates _ i₀ u' x' y' ∧ ∀ W ∉ T', ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ P, R Q P → IsNearValues b Q x' y' δ' (l ^ k • P + p₁)
end PadicSections.G.LocalCurveModels
