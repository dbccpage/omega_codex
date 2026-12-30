import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.Reduction
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

def CommutatorTwistNonUnipotenceLemma : Prop := ∀ (l : ℕ) [Fact l.Prime] (V W : Type) [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
    (N : Submodule ℚ_[l] (V →ₗ[ℚ_[l]] W)) (w₂ w₃ : (Module.End ℚ_[l] W)ˣ) (u₂ u₃ : (Module.End ℚ_[l] V)ˣ), FiniteDimensional ℚ_[l] N →
  (∀ j ∈ N, (w₂⁻¹).1 ∘ₗ j ∘ₗ u₂.1 ∈ N ∧ (w₃⁻¹).1 ∘ₗ j ∘ₗ u₃.1 ∈ N) →
  (∃ j ∈ N, ((w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹).1 ∘ₗ (((w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹).1 ∘ₗ j ∘ₗ (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1) ∘ₗ (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1
    - 2 • (((w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹).1 ∘ₗ j ∘ₗ (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1) + j ≠ 0) →
  ∃ j ∈ N, (w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ j ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1
    - 2 • ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ j ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) + j ≠ 0
def CommutatorInertialPointwise : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) →
  ∀ (Pp : Polynomial ℤ) (p : ℕ) (σ σ' : Au l) (J : Finset F), Pp.Monic → Pp.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] θ → p.Prime → p ≠ l →
  IsIsometryFixingField k₀ σ → IsIsometryFixingField k₀ σ' → (∀ c : ℕ, ∃ (x : Pic Ω F) (N : ℕ), p ^ N • x = 0 ∧ Polynomial.aeval (φ.toIntLinearMap : Module.End ℤ _) Pp x = 0 ∧
    p ^ c • ((((Pic.push (τ (σ * σ' * σ⁻¹ * σ'⁻¹))).toIntLinearMap : Module.End ℤ _) - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x ∉ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J) →
  ∀ (h h' : Au l) (m₂ m₃ : ℕ) (w₂ w₃ : (Module.End ℚ_[l] E.toSv.Z)ˣ) (u₂ u₃ : (Module.End ℚ_[l] V0)ˣ), IsIsometryFixingField k h → IsIsometryFixingField k h' →
  IsInverseFrobeniusPowerLift k (σ * h) m₂ → IsInverseFrobeniusPowerLift k (σ' * h') m₃ → E.C.LiftsCoefficientMap E.C (fun c => (σ * h) c ^ l ^ m₂) ρ w₂.1.toAddMonoidHom →
  E.C.LiftsCoefficientMap E.C (fun c => (σ' * h') c ^ l ^ m₃) ρ w₃.1.toAddMonoidHom → (∀ q, Commute w₂.1 (Y.I q) ∧ Commute w₃.1 (Y.I q)) →
  u₂.1 = g0 (some (σ * h)) → u₃.1 = g0 (some (σ' * h')) →
  IsInertiaElement₄ k₀ (σ * σ' * σ⁻¹ * σ'⁻¹) ∧ IsInverseFrobeniusPowerLift k (σ * σ' * σ⁻¹ * σ'⁻¹) 0 ∧
  IsIsometryFixingField k ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹) ∧
  ∃ gE : (Module.End ℚ_[l] E.toSv.Z)ˣ, E.C.LiftsCoefficientMap E.C (σ * σ' * σ⁻¹ * σ'⁻¹) ρ gE.1.toAddMonoidHom ∧
    (w₂ * w₃ * w₂⁻¹ * w₃⁻¹).1 = E.V.g ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹) * gE.1 ∧
    (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1 = g0 (some ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹)) * g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹))
def GaloisEquivariantMaps : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) →
  ∀ i, IsIsometryFixingField k i → ∀ j ∈ MapSubgroupAlongEmbedding X E io0, j ∘ₗ g0 (some i) = E.V.g i ∘ₗ j
def CommutatorTwistNotUnipotentPointwise : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) →
  ∀ (Pp : Polynomial ℤ) (p : ℕ) (σ σ' : Au l) (J : Finset F), Pp.Monic → Pp.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] θ → p.Prime → p ≠ l →
  IsIsometryFixingField k₀ σ → IsIsometryFixingField k₀ σ' → (∀ c : ℕ, ∃ (x : Pic Ω F) (N : ℕ), p ^ N • x = 0 ∧ Polynomial.aeval (φ.toIntLinearMap : Module.End ℤ _) Pp x = 0 ∧
    p ^ c • ((((Pic.push (τ (σ * σ' * σ⁻¹ * σ'⁻¹))).toIntLinearMap : Module.End ℤ _) - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x ∉ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J) →
  IsInertiaElement₄ k₀ (σ * σ' * σ⁻¹ * σ'⁻¹) → IsInverseFrobeniusPowerLift k (σ * σ' * σ⁻¹ * σ'⁻¹) 0 → ∀ gE : (Module.End ℚ_[l] E.toSv.Z)ˣ, E.C.LiftsCoefficientMap E.C (σ * σ' * σ⁻¹ * σ'⁻¹) ρ gE.1.toAddMonoidHom →
  ∃ j ∈ MapSubgroupAlongEmbedding X E io0, (gE⁻¹).1 ∘ₗ ((gE⁻¹).1 ∘ₗ j ∘ₗ g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹))) ∘ₗ g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹))
    - 2 • ((gE⁻¹).1 ∘ₗ j ∘ₗ g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹))) + j ≠ 0

end PadicSections.G.LocalCurveModels
