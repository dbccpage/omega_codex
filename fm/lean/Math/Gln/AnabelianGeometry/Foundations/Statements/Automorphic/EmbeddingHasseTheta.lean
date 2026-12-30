import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.TraceIntegrality
noncomputable section
open Classical NumberField TensorProduct
namespace PadicSections.G.QuaternionEmbeddingHasseTheta
open RealQuadraticModularity (Qb)
section Q
variable {E : Type} [CommRing E] {a b : E}
abbrev StandardQuaternionAlgebra (a b : E) := QuaternionAlgebra E a 0 b
def mp {E' : Type} [CommRing E'] {a' b' : E'} (f : E → E') (x : StandardQuaternionAlgebra a b) : StandardQuaternionAlgebra a' b' := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
def HasQuaternionCoordinatesIn (Λ : Set E) (x : StandardQuaternionAlgebra a b) : Prop := x.re ∈ Λ ∧ x.imI ∈ Λ ∧ x.imJ ∈ Λ ∧ x.imK ∈ Λ
def nm (σ : E ≃+* E) (r : ℕ) (δ : StandardQuaternionAlgebra a b) : StandardQuaternionAlgebra a b := ((List.range r).map fun i => mp (σ ^ i : E ≃+* E) δ).prod
def IsRegularQuaternion (γ : StandardQuaternionAlgebra a b) : Prop := IsUnit (γ.re ^ 2 - (γ * star γ).re)
def IntegralQuaternionUnits (O : Subring E) : Set (StandardQuaternionAlgebra a b)ˣ := {x | HasQuaternionCoordinatesIn O x.1 ∧ HasQuaternionCoordinatesIn O (x⁻¹).1}
def IsTwistedMatching (σ : E ≃+* E) (r : ℕ) (K' Ω' Ω : Set (StandardQuaternionAlgebra a b)ˣ) : Prop :=
  (∀ γ ∈ Ω, IsRegularQuaternion γ.1 → ∃ δ ∈ Ω', δ * γ = γ * δ ∧ nm σ r δ.1 = γ.1 ∧ ∀ x : (StandardQuaternionAlgebra a b)ˣ, (∃ u ∈ Ω', δ.1 * mp σ x.1 = x.1 * u.1) ↔
    ∃ g : (StandardQuaternionAlgebra a b)ˣ, mp σ g.1 = g.1 ∧ g⁻¹ * x ∈ K' ∧ g⁻¹ * γ * g ∈ Ω) ∧
  ∀ u ∈ Ω', IsRegularQuaternion (nm σ r u.1) → ∃ γ ∈ Ω, ∃ x : (StandardQuaternionAlgebra a b)ˣ, x.1 * nm σ r u.1 = γ.1 * x.1
def NormalBasisLattice (σ : E ≃+* E) (r : ℕ) (θ N : E) (O : Subring E) : Set E :=
  {x | ∃ c : ℕ → E, (∀ i, c i ∈ O ∧ σ (c i) = c i) ∧ x = N * ∑ i ∈ Finset.range r, c i * (σ ^ i : E ≃+* E) θ}
def IwahoriUnits (O : Subring E) (m : E) (ε : StandardQuaternionAlgebra a b) : Set (StandardQuaternionAlgebra a b)ˣ := {x | x ∈ IntegralQuaternionUnits O ∧ ∃ y, HasQuaternionCoordinatesIn O y ∧ star ε * x.1 * ε = m • y}
def QuaternionDoubleCoset (K : Set (StandardQuaternionAlgebra a b)ˣ) (t : StandardQuaternionAlgebra a b) : Set (StandardQuaternionAlgebra a b)ˣ := {x | ∃ u ∈ K, ∃ u' ∈ K, x.1 = u.1 * t * u'.1}
def fx (σ : E ≃+* E) (K : Set (StandardQuaternionAlgebra a b)ˣ) : Set (StandardQuaternionAlgebra a b)ˣ := {x | x ∈ K ∧ mp σ x.1 = x.1}
end Q
def Lo (p r : ℕ) [Fact p.Prime] {E : Type} [CommRing E] [Algebra ℚ_[p] E] (σ : E ≃+* E) (a b θ : E) (O : Subring E) : Prop :=
  Module.Finite ℚ_[p] E ∧ IsReduced E ∧ r.Prime ∧ σ ^ r = 1 ∧ (∀ c : ℚ_[p], σ (algebraMap _ E c) = algebraMap _ E c) ∧
  (∀ x, x ∈ O ↔ ((algebraMap ℚ_[p] E).comp PadicInt.Coe.ringHom).IsIntegralElem x) ∧ IsUnit (a * b) ∧ a ∈ O ∧ b ∈ O ∧ θ ∈ O ∧ σ a = a ∧ σ b = b ∧
  IsUnit (Matrix.of fun i j : Fin r => (σ ^ (i.1 + j.1) : E ≃+* E) θ).det
def Gd (p r : ℕ) {E : Type} [CommRing E] (σ : E ≃+* E) (a b θ : E) (O : Subring E) : Prop :=
  (∃ c ∈ O, 2 * a * b * c = 1) ∧ NormalBasisLattice σ r θ 1 O = O ∧ ∀ x ∈ O, (∃ y ∈ O, x ^ 2 = p * y) → ∃ y ∈ O, x = p * y
def M0 : Prop := ∀ (p r : ℕ) [Fact p.Prime] (E : Type) [CommRing E] [Algebra ℚ_[p] E] (σ : E ≃+* E) (a b θ : E) (O : Subring E), Lo p r σ a b θ O → ∀ γ δ δ' : (StandardQuaternionAlgebra a b)ˣ, mp σ γ.1 = γ.1 → IsRegularQuaternion γ.1 →
  nm σ r δ.1 = γ.1 → nm σ r δ'.1 = γ.1 → ∃ y : (StandardQuaternionAlgebra a b)ˣ, y * γ = γ * y ∧ δ.1 * mp σ y.1 = y.1 * δ'.1
def M1 : Prop := ∀ (p r : ℕ) [Fact p.Prime] (E : Type) [CommRing E] [Algebra ℚ_[p] E] (σ : E ≃+* E) (a b θ : E) (O : Subring E), Lo p r σ a b θ O → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ K : Subgroup (StandardQuaternionAlgebra a b)ˣ,
  (∀ x, x ∈ K ↔ HasQuaternionCoordinatesIn (NormalBasisLattice σ r θ (p ^ n) O) (x.1 - 1)) ∧ IsTwistedMatching σ r K K (fx σ (K : Set (StandardQuaternionAlgebra a b)ˣ))
def M2 : Prop := ∀ (p r : ℕ) [Fact p.Prime] (E : Type) [CommRing E] [Algebra ℚ_[p] E] (σ : E ≃+* E) (a b θ : E) (O : Subring E), Lo p r σ a b θ O → Gd p r σ a b θ O →
  IsTwistedMatching σ r (IntegralQuaternionUnits O : Set (StandardQuaternionAlgebra a b)ˣ) (IntegralQuaternionUnits O) (fx σ (IntegralQuaternionUnits O)) ∧ ∃ ε : StandardQuaternionAlgebra a b, HasQuaternionCoordinatesIn O ε ∧ mp σ ε = ε ∧ ε * ε = ε ∧ ε + star ε = 1
def M3 : Prop := ∀ (p r : ℕ) [Fact p.Prime] (E : Type) [CommRing E] [Algebra ℚ_[p] E] (σ : E ≃+* E) (a b θ : E) (O : Subring E), Lo p r σ a b θ O → Gd p r σ a b θ O → ∀ (ε : StandardQuaternionAlgebra a b) (x y : Eˣ), HasQuaternionCoordinatesIn O ε → mp σ ε = ε → ε * ε = ε → ε + star ε = 1 →
  (∃ c ∈ O, (x : E) = p * c * y) → IsTwistedMatching σ r (IwahoriUnits O p ε) (QuaternionDoubleCoset (IwahoriUnits O p ε) ((x : E) • ε + (y : E) • star ε))
    (QuaternionDoubleCoset (fx σ (IwahoriUnits O p ε)) (nm σ r ((x : E) • ε + (y : E) • star ε)))
open RealQuadraticModularity (Fx)
open CompatibleSystemConstruction (IntegralParamQuaternionAlgebra HarmonicPolynomials pk nr ch dm IsTotallyDefinite)
instance instFactPrimeValNat_anabelianGeometry (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
abbrev FiniteAdeles₁₀ (F : Type) [Field F] := F ⊗[ℤ] (∀ p : Nat.Primes, ℤ_[p.1])
section A
variable {F : Type} [Field F] [NumberField F]
def up (c : 𝓞 F) : FiniteAdeles₁₀ F := algebraMap F _ (c : F)
def IntegralFiniteAdeles₇ (F : Type) [Field F] [NumberField F] : Subring (FiniteAdeles₁₀ F) := Subring.closure (Set.range (up (F := F)) ∪ Set.range fun z => (1 : F) ⊗ₜ[ℤ] z)
def ih (𝔫 : Ideal (𝓞 F)) : AddSubgroup (FiniteAdeles₁₀ F) := AddSubgroup.closure {x | ∃ c ∈ 𝔫, ∃ z ∈ IntegralFiniteAdeles₇ F, x = up c * z}
abbrev FiniteAdelicQuaternionUnits (a b : 𝓞 F) := (StandardQuaternionAlgebra (up a) (up b))ˣ
variable (a b : 𝓞 F)
def QuaternionPrincipalCongruenceSubgroup (N : ℕ) : Subgroup (FiniteAdelicQuaternionUnits a b) := Subgroup.closure {x | x ∈ IntegralQuaternionUnits (IntegralFiniteAdeles₇ F) ∧ HasQuaternionCoordinatesIn (ih (Ideal.span {(N : 𝓞 F)})) (x.1 - 1)}
def HarmonicQuaternionicForms (U : Subgroup (FiniteAdelicQuaternionUnits a b)) (k : HilbertQuasimodularForms.T F → ℕ) (e : FiniteAdelicQuaternionUnits a b → IntegralParamQuaternionAlgebra a b → ℂ) : Prop := ∀ g, e g ∈ HarmonicPolynomials a b k ∧ (∀ u ∈ U, e (g * u) = e g) ∧
  ∀ (γ ξ : IntegralParamQuaternionAlgebra a b) (g' : FiniteAdelicQuaternionUnits a b), g'.1 = mp (algebraMap F _) γ * g.1 → e g' (γ * ξ) = pk k (nr γ) * e g ξ
def CosetSumOperator₂ (U : Subgroup (FiniteAdelicQuaternionUnits a b)) (Ω : Set (FiniteAdelicQuaternionUnits a b)) (e : FiniteAdelicQuaternionUnits a b → IntegralParamQuaternionAlgebra a b → ℂ) : FiniteAdelicQuaternionUnits a b → IntegralParamQuaternionAlgebra a b → ℂ :=
  fun g => ∑ᶠ c ∈ {c : FiniteAdelicQuaternionUnits a b ⧸ U | c.out ∈ Ω}, e (g * c.out)
def HeckeSetAtPrime (N : ℕ) (𝔭 : Ideal (𝓞 F)) : Set (FiniteAdelicQuaternionUnits a b) := {x | HasQuaternionCoordinatesIn (ih (Ideal.span {(N : 𝓞 F)})) (x.1 - 1) ∧
  ∀ z, z ∈ ih 𝔭 ↔ ∃ c ∈ IntegralFiniteAdeles₇ F, z = (x.1 * star x.1).re * c}
end A
def IsQuaternionFormSystem (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (a b : 𝓞 (Fx W)) (N : ℕ) (k : HilbertQuasimodularForms.T (Fx W) → ℕ) (y : Ideal (𝓞 (Fx W)) → Qb) : Prop :=
  k ≠ 0 ∧ RealQuadraticModularity.IsMultiplicativeSystem W N y ∧ (∀ 𝔫, ((y 𝔫 : Qb) : ℂ).im = 0) ∧ ∃ e ≠ 0, HarmonicQuaternionicForms a b (QuaternionPrincipalCongruenceSubgroup a b N) k e ∧
    (∀ (g g' : FiniteAdelicQuaternionUnits a b) (z : FiniteAdeles₁₀ (Fx W)), g'.1 = z • g.1 → e g' = e g) ∧
    ∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 → CosetSumOperator₂ a b (QuaternionPrincipalCongruenceSubgroup a b N) (HeckeSetAtPrime a b N 𝔭) e = ((y 𝔭 : Qb) : ℂ) • e
def IsCyclicStep₂ (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] [NumberField (Fx W')] (i : 𝓞 (Fx W) →+* 𝓞 (Fx W')) : Prop := TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W' ∧
  W' ≤ W ∧ (W'.subgroupOf W).Normal ∧ (W'.relIndex W).Prime ∧ ∀ c, ((i c : Fx W') : HE.Cl ℚ) = ((c : Fx W) : HE.Cl ℚ)
def IsBaseChangeOfHeckeRoots {F F' R : Type} [Field F] [Field F'] [NumberField F] [NumberField F'] [CommRing R] (i : 𝓞 F →+* 𝓞 F') (N' : ℕ)
    (y : Ideal (𝓞 F) → R) (y' : Ideal (𝓞 F') → R) : Prop := ∀ 𝔭' : Ideal (𝓞 F'), 𝔭'.IsMaximal → (N' : 𝓞 F') ∉ 𝔭' → ∃ (α β : R) (f : ℕ),
  α + β = y (𝔭'.comap i) ∧ α * β = Ideal.absNorm (𝔭'.comap i) ∧ Ideal.absNorm 𝔭' = Ideal.absNorm (𝔭'.comap i) ^ f ∧ y' 𝔭' = α ^ f + β ^ f
def QuaternionCyclicBaseChange : Prop := ∀ (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] [NumberField (Fx W')] (i : 𝓞 (Fx W) →+* 𝓞 (Fx W')), IsCyclicStep₂ W W' i →
  ∀ (a b : 𝓞 (Fx W)) (N : ℕ), IsTotallyDefinite a b → N ≠ 0 → 2 * a * b ∣ (N : 𝓞 (Fx W)) → ∃ N' : ℕ, N' ≠ 0 ∧ N ∣ N' ∧ ∀ k y k', IsQuaternionFormSystem W a b N k y →
    (∀ τ' τ, (∀ c : 𝓞 (Fx W), τ' (i c : Fx W') = τ (c : Fx W)) → k' τ' = k τ) → ∃ y', IsQuaternionFormSystem W' (i a) (i b) N' k' y' ∧ IsBaseChangeOfHeckeRoots i N' y y'
def QuaternionEmbedding : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (t n : F) (x : FiniteAdelicQuaternionUnits a b), IsTotallyDefinite a b → HilbertQuasimodularForms.IsTotallyPositiveElement (n - t ^ 2) →
  x.1.re = algebraMap F _ t → (x.1 * star x.1).re = algebraMap F _ n → ∃ γ : IntegralParamQuaternionAlgebra a b, γ.re = t ∧ nr γ = n
def HasseNormPrinciple₂ : Prop := ∀ (L L' : Type) [Field L] [Field L'] [NumberField L] [NumberField L'] [Algebra L L'] [IsGalois L L'] (c : L) (z : FiniteAdeles₁₀ L'),
  (Module.finrank L L').Prime → IsTotallyComplex L → c ≠ 0 →
  ∏ σ : L' ≃ₐ[L] L', LinearMap.rTensor _ σ.toAddEquiv.toIntLinearEquiv.toLinearMap z = algebraMap L' _ (algebraMap L L' c) → ∃ d : L', Algebra.norm L d = c
def QuaternionThetaSeries : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (a b : 𝓞 (Fx W)) (N : ℕ) (𝒜 : Finset (Ideal (𝓞 (Fx W)))), TwoAdicTraceWeights.IsOpenContainingConjugations W →
  2 ≤ Module.finrank ℚ (Fx W) → IsTotallyDefinite a b → N ≠ 0 → 2 * a * b ∣ (N : 𝓞 (Fx W)) → ⊥ ∉ 𝒜 → ∃ M ≠ 0, ∀ k y, IsQuaternionFormSystem W a b N k y → CompatibleSystemConstruction.HasBoundedForms W M 𝒜 k y
end PadicSections.G.QuaternionEmbeddingHasseTheta
