import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.StatementsPart03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CompleteCurveSteps

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
open Module PadicSections.B ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis Cor OnK Fx)
def CommonTargetForAllPlaces : Prop := G.ForallGeometricOrderPData fun Ω _ Γ _ g 𝓝 P _ _ _ η V => ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (t : F) (r : ℕ) (s : Γ → ConstantPreservingAut₃ Ω F) (A : Γ → Fin r → Fin r → Pic Ω F →+ Pic Ω F) (N : Γ → ℕ) (wt : Fin r → ℕ) (J : Finset F), ∃ 𝓤 ∈ 𝓝,
  IsFunField Ω F ∧ Transcendental Ω t ∧ (∀ i, wt i ≠ 0) ∧ (s 1).σ = 1 ∧ (∀ γ, OnK (s γ) (g γ) ∧ (s γ).σ t = t ∧ N γ ≠ 0 ∧ ∀ i j, Cor (A γ i j)) ∧ ∀ (l : ℕ) [Fact l.Prime] (T : PicardTorsionBasis l Ω F) o, o = (fun γ => op T (s γ) (A γ) (N γ)) →
    ∃ (ψ : V l →ₗ[ℚ_[l]] Fin r → Fin T.w → ℚ_[l]) (Λ B ρ : _), Function.Injective ψ ∧ LatticeWithFormAndAction T {γ | cyclotomicCharacter Ω l (g γ) = 1} o wt (finrank ℚ_[l] (V l)) Λ B ρ ∧ ∀ γ, (o γ).range ≤ ψ.range ∧
      (P l γ → ∀ v v' : V l, v'.1 = ((cyclotomicCharacter Ω l (g γ) : ℤ_[l]ˣ) : ℤ_[l]) • η l γ v → ψ v' = o γ (ψ v)) ∧ (γ ∈ 𝓤 → ∀ s', OnK s' (g γ) → Fx J s' → ∀ v i, o γ (ψ v) i = ms T s' (ψ v i))
def OfT : Prop := (AbsoluteGenusZero.CompleteCurveMapsFreeValues → G.ConstantsStableCovering → G.GermsOverLargerConstants) ∧ (AbsoluteGenusZero.CompleteCurveMapsFreeValues → W0 → W1 → G.GermsOverLargerConstants → CommonTargetForAllPlaces)
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
