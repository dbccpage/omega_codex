import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.InertialCommutatorStatement
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option synthInstance.maxHeartbeats 400000 in
def UnipotentTwistProperty : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) →
  ∀ (σ σ' : Au l), IsIsometryFixingField k₀ σ → IsIsometryFixingField k₀ σ' → IsInertiaElement₄ k₀ (σ * σ' * σ⁻¹ * σ'⁻¹) → IsInverseFrobeniusPowerLift k (σ * σ' * σ⁻¹ * σ'⁻¹) 0 →
  ∀ gE : (Module.End ℚ_[l] E.toSv.Z)ˣ, E.C.LiftsCoefficientMap E.C ⇑(σ * σ' * σ⁻¹ * σ'⁻¹) ρ gE.1.toAddMonoidHom →
  (∀ j ∈ MapSubgroupAlongEmbedding X E io0, (gE⁻¹).1 ∘ₗ ((gE⁻¹).1 ∘ₗ j ∘ₗ g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹))) ∘ₗ g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹))
    - 2 • ((gE⁻¹).1 ∘ₗ j ∘ₗ g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹))) + j = 0) →
  ∀ m : ℕ, ζ'.σ = ζ.σ ^ l ^ m → ∃ s z : Module.End ℚ_[l] S.Z,
    (∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push (τ (σ * σ' * σ⁻¹ * σ'⁻¹)) ∘ y) (s x) ∧ X.PicardSequenceMapsTo (Pic.push ζ ∘ y) (z x)) ∧
    ∀ j ∈ InducedHomLattice X E, ∀ x, S.at x 0 = 0 → ∀ w : Module.End ℚ_[l] S.Z, w = Polynomial.aeval z ((Polynomial.X : Polynomial ℤ) ^ l ^ m - 1) →
      j (w (s (s x))) - 2 • gE.1 (j (w (s x))) + gE.1 (gE.1 (j (w x))) = 0

def CoprimalityContradiction : Prop := ∀ (l : ℕ) (G : Type) [AddCommGroup G] (A Z : Module.End ℤ G) (Nz : AddSubgroup G) (Pp q : Polynomial ℤ) (m p : ℕ),
  p.Prime → Commute A Z → IsCoprime ((Pp.comp q).map (Int.castRingHom ℚ)) ((Polynomial.X : Polynomial ℚ) ^ l ^ m - 1) →
  (∃ c : ℕ, ∀ x (N : ℕ), p ^ N • x = 0 → p ^ c • Polynomial.aeval Z ((Polynomial.X : Polynomial ℤ) ^ l ^ m - 1) (((A - 1) ^ 2 : Module.End ℤ G) x) ∈ Nz) →
  (∀ c : ℕ, ∃ (x : G) (N : ℕ), p ^ N • x = 0 ∧ Polynomial.aeval (Polynomial.aeval Z q) Pp x = 0 ∧ p ^ c • (((A - 1) ^ 2 : Module.End ℤ G) x) ∉ Nz) → False

end PadicSections.G.LocalCurveModels
