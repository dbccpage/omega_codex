import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PeriodPairing
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
def GapPartIndependentOfLift : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F),
  M.ActsWithinComponentClasses k τ → OnK s 1 → s.σ M.t = M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) →
  ∀ (ζ₁ ζ₂ : S.K ≃+* S.K) (s₁ s₂ : Module.End ℚ_[l] S.Z), AutomorphismActsOnCover S ζ₁ s₁ → AutomorphismActsOnCover S ζ₂ s₂ → (∀ x, X.ex (s.σ x) = ζ₁ (X.ex x)) → (∀ x, X.ex (s.σ x) = ζ₂ (X.ex x)) →
  ∀ x, S.C.h (ζ₁.symm x) = S.C.h (ζ₂.symm x)
def SelfMapPeriodPairing : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (s : ConstantPreservingAut₃ Ω F) (s' : Module.End ℚ_[l] S.Z) (V : Submodule ℚ_[l] S.Z)
    (g n : ℕ) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : Fin (4 * g) → CoverHom E S) (J : Fin n → CoverHom E S) (J' : Fin n → E.toSv.Z →ₗ[ℚ_[l]] S'.Z), M.ActsWithinComponentClasses k τ → OnK s 1 → s.σ M.t = M.t →
  (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) → V = Submodule.span ℚ_[l] {x | ∃ z, S.at z 0 = 0 ∧ x = s' z - z} →
  FiniteDimensional ℚ_[l] V → Module.finrank ℚ_[l] V = 2 * g → (∀ σ, IsIsometryFixingField k σ → (∀ z, (gV σ z).1 = S.V.g σ z) ∧ algebraMap _ ℂ_[l] (LinearMap.det (gV σ)) = chi σ ^ g) →
  (∀ i, (∃ T : Tm E S E.toSv, T.ComputesComposite (j i) LinearMap.id) ∧ ∀ σ, IsIsometryFixingField k σ → j i ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j i) → (LinearIndependent ℚ_[l] fun i => j i ∘ₗ V.subtype) →
  (∀ i, ∃ T : Tm E S S', T.ComputesComposite (J i) (J' i)) → (∀ z ∈ V, S'.V.L (S'.at (∑ i, J' i (J i z)) 0) = 0) →
  ∀ (ζ : S.K ≃+* S.K) (s'' : Module.End ℚ_[l] S.Z), AutomorphismActsOnCover S ζ s'' → (∀ x, X.ex (s.σ x) = ζ (X.ex x)) → (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s'' z)) →
  (∀ (T : Tm E S E.toSv) (W : DoubleSeries S E.toSv) (α w : W.K) (K : CoverHom E S) (K' : E.toSv.Z →ₗ[ℚ_[l]] E.toSv.Z), T.ComparesIdealsNearOne W α w → T.ComputesComposite K K' →
    ∃ (T' : Tm E S E.toSv) (α' w' : W.K), T'.ComparesIdealsNearOne W α' w' ∧ T'.ComputesComposite (K ∘ₗ s'') K' ∧ ∀ γ, W.la w' γ = ζ.symm (W.la w γ)) →
  ∀ ω : S.Z → S.K, CoverSeriesMapCondition S ω → (∀ z z', S.at z 0 = 0 → S.at z' 0 = 0 → ω (z + z') = ω z + ω z' ∧
    (∀ c : ℚ_[l], ‖c‖ ≤ 1 → ω (c • z) = S.C.c (algebraMap _ _ c) * ω z) ∧ ∀ x, S.C.re (x * ω z) = S.C.re (S.C.h x * ω z)) →
  ∀ x : S.K, (∀ u, S.at u 0 = 0 → S.C.re (S.C.h (ζ.symm x - x) * ω u) = 0) → S.C.h (ζ.symm x - x) = 0

theorem periodPairingDetectsGapPart_of_selfMap (hO6 : O6) (hHz : GapPartIndependentOfLift) (hPj : SelfMapPeriodPairing) : PeriodPairingDetectsGapPart := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X F' _ _ M' τ' X' s s' V g n gV j J J' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    ζ s'' hZ hex hIn hcl ω hOm hω x hx
  obtain ⟨ζ₂, s₂, hZ₂, hex₂, hIn₂, hcl₂⟩ := hO6 l f r 0 k ρ R Ω κ P b a ε E S E.toSv F M τ X s h2 h3 h4
  have e : ∀ y, S.C.h (ζ.symm y) = S.C.h (ζ₂.symm y) :=
    hHz l f r r' k ρ R Ω κ P b a ε E S S' F M τ X s h1 h2 h3 h4 ζ ζ₂ s'' s₂ hZ hZ₂ hex hex₂
  have e' : S.C.h (ζ.symm x - x) = S.C.h (ζ₂.symm x - x) := by rw [map_sub, map_sub, e]
  rw [e']
  refine hPj l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' s s' V g n gV j J J' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    ζ₂ s₂ hZ₂ hex₂ hIn₂ hcl₂ ω hOm hω x ?_
  intro u hu; rw [← e']; exact hx u hu

end PadicSections.G.LocalCurveModels
