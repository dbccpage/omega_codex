import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.CoefficientMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def TiltChordAgreementModFiltration : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → IsModelMapWithOrders E S x' y' e → Up E S x' y' e J' →
  ∀ φ, IsExactChordMap U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e φ → ∀ z, ∃ δ < (1 : ℝ), ∀ n, ((U.ψ (J' z)).1 n : U.C.toCe.Q) - φ (Y.β z n) ∈ U.C.toCe.G δ

def TiltMapFlatCoefficients : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ]
    [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B)
    (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) (w : S.Z) (n : ℕ) (δ : ℝ) (u : S.K) (u' : U.K), ρ ≤ δ → δ < 1 → U1 u → U1 u' →
  S.at w n - S.C.toCe.cl u ∈ S.C.toCe.G δ → (∀ j i, ‖U.C.co u' j i - Y.fl (S.C.co u j i)‖ ≤ δ) →
  U.C.toCe.at (U.ψ w) n - U.C.toCe.cl u' ∈ U.C.toCe.G δ

def ChordMapsFlatCoefficients : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → IsModelMapWithOrders E S x' y' e → Up E S x' y' e J' →
  ∀ φ, IsExactChordMap U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e φ → ∀ δ' < (1 : ℝ), ∀ φS : Pt E.la.1 → S.C.toCe.Q,
  (∀ p ∈ NearOriginSubgroup E.la.1 1, φS p ∈ S.C.toCe.G 1 ∧ (p ∈ NearOriginSubgroup E.la.1 ρ → φS p ∈ S.C.toCe.G δ') ∧ ∀ p' ∈ NearOriginSubgroup E.la.1 1, φS (p + p') - φS p - φS p' ∈ S.C.toCe.G δ') →
  (∀ p₀ p₁ x₀ y₀ x₁ y₁, HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → IsAwayFromConstantTerms S x' e x₀ → ‖y₀‖ = 1 → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 →
    φS (p₁ - p₀) + S.C.toCe.cl (ep S x' y' x₀ y₀ x₁ y₁) ∈ S.C.toCe.G δ') →
  ∃ δ₂ < (1 : ℝ), ρ ≤ δ₂ ∧ δ' ≤ δ₂ ∧ ∀ z n, ∃ (v : S.K) (v' : U.K), U1 v ∧ U1 v' ∧
    φS (E.γ (E.toSv.at z n)) - S.C.toCe.cl v ∈ S.C.toCe.G δ₂ ∧ φ (Y.β z n) - U.C.toCe.cl v' ∈ U.C.toCe.G δ₂ ∧
    ∀ j i, ‖U.C.co v' j i - Y.fl (S.C.co v j i)‖ ≤ δ₂

theorem tiltChordAgreement_of_flatCoefficients (hFa : TiltMapFlatCoefficients) (hFp : ChordMapsFlatCoefficients) : TiltChordAgreementModFiltration := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hφ z
  obtain ⟨δ', hδ', φS, h1, h2, h3⟩ := hUp ρ P.ul.2.2.2.1
  obtain ⟨δ₂, hδ₂, hρ, hd', hF⟩ := hFp l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hφ δ' hδ' φS (fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1, (h1 p hp).2.2⟩) h3
  refine ⟨δ₂, hδ₂, fun n => ?_⟩
  obtain ⟨v, v', hv, hv', e1, e2, ec⟩ := hF z n
  have a1 : S.at (J' z) n - S.C.toCe.cl v ∈ S.C.toCe.G δ₂ := by
    have h4 := add_mem (ringClassFiltration_mono S.C.toCe hd' (h2 z n)) e1
    rwa [sub_add_sub_cancel] at h4
  have b1 := hFa l f r k ρ R Ω κ F B P b a ε E Y M τ S X U (J' z) n δ₂ v v' hρ hδ₂ hv hv' a1 ec
  have h5 := sub_mem b1 e2
  rwa [sub_sub_sub_cancel_right] at h5

end PadicSections.G.LocalCurveModels
