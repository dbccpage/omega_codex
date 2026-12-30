import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.Data
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
def ExistsIntegralAnnihilatingPolynomial : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) → ∃ p : Polynomial ℤ, p.natDegree = (minpoly ℚ_[l] θ).natDegree ∧ Irreducible (p.map (Int.castRingHom ℚ_[l])) ∧ Polynomial.aeval (g0 none) p = 0
def ExistsQuaternionUnits : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) → IsUnit (Y.I 0) ∧ IsUnit (Y.I 1) ∧ Y.I 0 * Y.I 1 = -(Y.I 1 * Y.I 0) ∧
  ∃ m n : ℤ, Y.I 0 ^ 2 = (m : Module.End ℚ_[l] E.toSv.Z) ∧ Y.I 1 ^ 2 = (n : Module.End ℚ_[l] E.toSv.Z)
def WeilCommutatorNotUnipotent : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) → ∃ (σ₂ σ₃ : Au l) (m₂ m₃ : ℕ) (w₂ w₃ : (Module.End ℚ_[l] E.toSv.Z)ˣ) (u₂ u₃ : (Module.End ℚ_[l] V0)ˣ),
  IsIsometryFixingField k₀ σ₂ ∧ IsIsometryFixingField k₀ σ₃ ∧ IsInverseFrobeniusPowerLift k σ₂ m₂ ∧ IsInverseFrobeniusPowerLift k σ₃ m₃ ∧ E.C.LiftsCoefficientMap E.C (fun c => σ₂ c ^ l ^ m₂) ρ w₂.1.toAddMonoidHom ∧ E.C.LiftsCoefficientMap E.C (fun c => σ₃ c ^ l ^ m₃) ρ w₃.1.toAddMonoidHom ∧
  (∀ q, Commute w₂.1 (Y.I q) ∧ Commute w₃.1 (Y.I q)) ∧ u₂.1 = g0 (some σ₂) ∧ u₃.1 = g0 (some σ₃) ∧ Commute u₂.1 (g0 none) ∧ Commute u₃.1 (g0 none) ∧
  ∃ j ∈ MapSubgroupAlongEmbedding X E io0, (w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ j ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1
    - 2 • ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ j ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) + j ≠ 0
def LatticesStableUnderActions : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) → (∀ j ∈ MapSubgroupAlongEmbedding X E io0, IsInSaturation (MapSubgroupAlongEmbedding X E io0) (j ∘ₗ g0 none) ∧ ∀ q, IsInSaturation (MapSubgroupAlongEmbedding X E io0) (Y.I q ∘ₗ j)) ∧
  (∀ σ (m : ℕ) (w : (Module.End ℚ_[l] E.toSv.Z)ˣ), IsIsometryFixingField k₀ σ → IsInverseFrobeniusPowerLift k σ m → E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ w.1.toAddMonoidHom → ∀ j ∈ MapSubgroupAlongEmbedding X E io0, IsInSaturation (MapSubgroupAlongEmbedding X E io0) ((w⁻¹).1 ∘ₗ j ∘ₗ g0 (some σ))) ∧
  (∀ q, ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C), GoodChartCondition M' k₀ k τ' a → ∀ j ∈ InducedHomLattice X' E, IsInSaturation (InducedHomLattice X' E) (Y.I q ∘ₗ j)) ∧
  ∀ σ (m : ℕ) (w : (Module.End ℚ_[l] E.toSv.Z)ˣ), IsIsometryFixingField k₀ σ → IsInverseFrobeniusPowerLift k σ m → E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ w.1.toAddMonoidHom → ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C), GoodChartCondition M' k₀ k τ' a → ∃ s'' : Module.End ℚ_[l] S'.Z,
    (∀ y z, X'.PicardSequenceMapsTo y z → X'.PicardSequenceMapsTo (Pic.push (τ' σ) ∘ y) (s'' z)) ∧ ∀ j ∈ InducedHomLattice X' E, IsInSaturation (InducedHomLattice X' E) ((w⁻¹).1 ∘ₗ j ∘ₗ s'')
def EquivariantCountFirstDataStatement : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) → PreservesLinearIndependence l (MapSubgroupAlongEmbedding X E io0)
def EquivariantMapCountDataBound : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) → Module.rank ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))) ≤ 4 * (minpoly ℚ_[l] θ).natDegree
end PadicSections.G.LocalCurveModels
