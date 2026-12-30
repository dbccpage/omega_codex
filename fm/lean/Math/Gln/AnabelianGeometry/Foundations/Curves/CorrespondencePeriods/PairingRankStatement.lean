import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.IndependenceOfLift
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
def PeriodPairingRankBound : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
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
  ∃ (m : ℕ) (x' : Fin m → S.K) (θw : Fin m → S.Z →ₗ[ℚ_[l]] ℂ_[l]) (w : Fin (2 * g) → V →+ R), (∀ i, P.IsPeriod₂ gV (w i)) ∧ P.PeriodsIndependent w ∧
    (∀ i u, S.at u 0 = 0 → S.C.re (S.C.h (ζ.symm (x' i) - x' i) * ω u) = θw i (s' u - u)) ∧
    g ≤ Module.finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun i => fun v : V => θw i v.1))
def LogVanishesOnLevelZeroTorsion : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (z : S.Z) (N : ℕ), l ^ N • S.at z 0 = 0 → S.V.L (S.at z 0) = 0
end PadicSections.G.LocalCurveModels
