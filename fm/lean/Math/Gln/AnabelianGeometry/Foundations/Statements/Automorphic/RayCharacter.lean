import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Automorphic.GroupData
noncomputable section
open Classical NumberField Matrix
namespace PadicSections.G.CuspFormModules
open RealQuadraticModularity (Fx Qb)
open QuaternionEmbeddingHasseTheta (FiniteAdeles₁₀ IntegralFiniteAdeles₇ up ih IsCyclicStep₂ IsBaseChangeOfHeckeRoots)
open CompatibleSystemConstruction (FinitePrime₆ od)
section A
variable {F : Type} [Field F] [NumberField F]
def IsRayCharacter₂ (s : Prop) (N : ℕ) (χ : (FiniteAdeles₁₀ F)ˣ →* ℂˣ) : Prop := N ≠ 0 ∧ ∀ y : (FiniteAdeles₁₀ F)ˣ, ((∃ c : F, (s ∨ HilbertQuasimodularForms.IsTotallyPositiveElement c) ∧ (y : FiniteAdeles₁₀ F) = algebraMap F _ c) ∨
  ((y : FiniteAdeles₁₀ F) - 1 ∈ ih (Ideal.span {(N : 𝓞 F)}) ∧ ((y⁻¹ : (FiniteAdeles₁₀ F)ˣ) : FiniteAdeles₁₀ F) ∈ IntegralFiniteAdeles₇ F)) → χ y = 1
def IsLocalCharacterAt (χ : (FiniteAdeles₁₀ F)ˣ →* ℂˣ) (𝔭 : FinitePrime₆ F) (θ : Fˣ →* ℂˣ) : Prop := ∀ (c : Fˣ) (y : (FiniteAdeles₁₀ F)ˣ), (y : FiniteAdeles₁₀ F) = 1 + ev 𝔭 * algebraMap F _ ((c : F) - 1) → χ y = θ c
def IsIdealCharacterOf (N : ℕ) (χ : (FiniteAdeles₁₀ F)ˣ →* ℂˣ) (d : Ideal (𝓞 F) → ℂ) : Prop := ∀ (y : (FiniteAdeles₁₀ F)ˣ) 𝔫, (y : FiniteAdeles₁₀ F) - 1 ∈ ih (Ideal.span {(N : 𝓞 F)}) →
  (∀ z, z ∈ ih 𝔫 ↔ ∃ b ∈ IntegralFiniteAdeles₇ F, z = (y : FiniteAdeles₁₀ F) * b) → d 𝔫 = χ y
def IsEntireCompletedLSeries (V : HilbertQuasimodularForms.T F → ℤ) (N : ℕ) (c : Ideal (𝓞 F) → ℂ) (Λ : ℂ → ℂ) : Prop := Differentiable ℂ Λ ∧ ∀ s : ℂ, 2 < s.re → ∃ L, L ≠ 0 ∧
  HasSum (fun 𝔫 => if IsCoprime 𝔫 (Ideal.span {(N : 𝓞 F)}) then c 𝔫 * (Ideal.absNorm 𝔫 : ℂ) ^ (1 / 2 - s) else 0) L ∧
    Λ s = (∏ τ, Complex.Gammaℂ (s + (V τ - 1) / 2)) * L
end A
def G1a : Prop := ∀ (F : Type) [Field F] [NumberField F] V, IsTotallyReal F → HilbertFormsHodgeTate.MultivariableSenOperator V → ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (A : Au F V X),
  (∀ M ≠ 0, ∀ f, HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M) V f → ∃ x, (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (A.cl x) f) ∧ ∀ N χ, IsRayCharacter₂ False N χ → ∃ t : X ≃ₗᵢ[ℂ] X, ∀ x, A.cl (t x) = A.cl x ∧
    ∀ g, A.ρ g (t x) = (χ (GeneralLinearGroup.det g) : ℂ) • t (A.ρ g x)
def ForAllCuspFormModules (p : ∀ (F : Type) [Field F] [NumberField F] (V : HilbertQuasimodularForms.T F → ℤ) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X], Au F V X → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] V (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] (A : Au F V X), IsTotallyReal F → p F V X A
def G0 : Prop := ForAllCuspFormModules fun F _ _ V X _ _ A => ∀ x, ((∀ y : (FiniteAdeles₁₀ F)ˣ, A.la (A.ρ (an y) x) = 0) → x = 0) ∧ ∀ (b : F) (z : FiniteAdeles₁₀ F), z ∈ IntegralFiniteAdeles₇ F →
  A.la (A.ρ (mk !![1, algebraMap F _ b + z; 0, 1]) x) = CompatibleSystemConstruction.ea (-b) * A.la x
def G1b : Prop := ForAllCuspFormModules fun F _ _ V X _ _ A => ∀ x, ∃ (N n : ℕ) (v : Fin n → X) (c w : Fin n → Ideal (𝓞 F) → ℂ) (χ : Fin n → (FiniteAdeles₁₀ F)ˣ →* ℂˣ), x = ∑ i, v i ∧ ∀ i,
  IsRayCharacter₂ False N (χ i) ∧ IsIdealCharacterOf N (χ i) (w i) ∧ c i ⊤ = 1 ∧ (∀ g, MemPrincipalCongruenceGLTwo N g → A.ρ g (v i) = v i) ∧ (∀ (y : (FiniteAdeles₁₀ F)ˣ) 𝔫, (y : FiniteAdeles₁₀ F) - 1 ∈ ih (Ideal.span {(N : 𝓞 F)}) →
    (∀ z, z ∈ ih 𝔫 ↔ ∃ b ∈ IntegralFiniteAdeles₇ F, z = (y : FiniteAdeles₁₀ F) * b) → ∀ g : AdelicGLTwo₃ F, (∀ 𝔭 : FinitePrime₆ F, (N : 𝓞 F) ∉ 𝔭.asIdeal → ev 𝔭 • (g.1 - 1) = 0) →
      A.la (A.ρ (g * an y) (v i)) = c i 𝔫 * A.la (A.ρ g (v i))) ∧ ∀ 𝔭 𝔫 : Ideal (𝓞 F), 𝔭.IsMaximal → (N : 𝓞 F) ∉ 𝔭 →
    (¬ 𝔭 ∣ 𝔫 → c i (𝔭 * 𝔫) = c i 𝔭 * c i 𝔫) ∧ c i 𝔭 * c i (𝔭 * 𝔫) = c i (𝔭 ^ 2 * 𝔫) + w i 𝔭 / Ideal.absNorm 𝔭 * c i 𝔫
def MultiplicativeIndependence : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (c : Fin (n + 1) → Ideal (𝓞 F) → ℂ) (b : Fin n → ℂ) (N : ℕ), N ≠ 0 → (∀ i, c i ⊤ = 1 ∧ ∀ 𝔪 𝔫, IsCoprime 𝔪 𝔫 →
  IsCoprime (𝔪 * 𝔫) (Ideal.span {(N : 𝓞 F)}) → c i (𝔪 * 𝔫) = c i 𝔪 * c i 𝔫) → (∀ 𝔫, IsCoprime 𝔫 (Ideal.span {(N : 𝓞 F)}) → c 0 𝔫 = ∑ i, b i * c i.succ 𝔫) →
  ∃ (i : Fin n) (M : ℕ), M ≠ 0 ∧ ∀ 𝔫, IsCoprime 𝔫 (Ideal.span {(M : 𝓞 F)}) → c i.succ 𝔫 = c 0 𝔫
def DeeperLevelAndProducts : Prop := ∀ (F : Type) [Field F] [NumberField F] (V : HilbertQuasimodularForms.T F → ℤ) (N : ℕ) (x ε : Ideal (𝓞 F) → Qb) (X : Type) [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] (A : Au F V X) (x₀ : X), IsModuleOfSystem₂ N x ε A x₀ → ∀ M ≠ 0, N ∣ M → ∃ M' x₁, M ∣ M' ∧ IsModuleOfSystem₂ M' x ε A x₁ ∧ ∀ 𝔭 κ ω, A.HasLocalExponent x₀ 𝔭 κ ω ↔ A.HasLocalExponent x₁ 𝔭 κ ω
def SystemModuleStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (V : HilbertQuasimodularForms.T F → ℤ) (N : ℕ) (x ε : Ideal (𝓞 F) → Qb) (X : Type) [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] (A : Au F V X) (x₀ : X), IsModuleOfSystem₂ N x ε A x₀ → ∀ x' (X' : Type) [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] (A' : Au F V X') x₁, IsModuleOfSystem₂ N x' ε A' x₁ →
  (∀ 𝔫, IsCoprime 𝔫 (Ideal.span {(N : 𝓞 F)}) → x' 𝔫 = x 𝔫) → ∀ g, A'.la (A'.ρ g x₁) = A.la (A.ρ g x₀)
def HeckeSystemRayCharacterProperty : Prop := ∀ (F : Type) [Field F] [NumberField F] (V : HilbertQuasimodularForms.T F → ℤ) (N : ℕ) (x ε : Ideal (𝓞 F) → Qb) (X : Type) [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] (A : Au F V X) (x₀ : X), IsModuleOfSystem₂ N x ε A x₀ → ∀ (𝔭 : FinitePrime₆ F) (g : Sk.G F) (h : AdelicGLTwo₃ F), ev 𝔭 • (h.1 - 1) = 0 →
  A.la (A.ρ (lo 𝔭 g * h) x₀) = A.la (A.ρ (lo 𝔭 g) x₀) * A.la (A.ρ h x₀)
def G4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (V : HilbertQuasimodularForms.T F → ℤ) (N : ℕ) (x ε : Ideal (𝓞 F) → Qb) (X : Type) [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] (A : Au F V X) (x₀ : X), IsModuleOfSystem₂ N x ε A x₀ → ∀ χ d (T : Finset (FinitePrime₆ F)), IsRayCharacter₂ True N χ → IsIdealCharacterOf N χ d → (∀ 𝔭, 𝔭 ∈ T ↔ (N : 𝓞 F) ∈ 𝔭.asIdeal) →
  ∃ (Λ Λ' : ℂ → ℂ) (γ : FinitePrime₆ F → RatFunc ℂ) (C : ℂ), IsEntireCompletedLSeries V N (fun 𝔫 => cx x ε 𝔫 * d 𝔫) Λ ∧ IsEntireCompletedLSeries V N (fun 𝔫 => cx x ε⁻¹ 𝔫 / d 𝔫) Λ' ∧ C ≠ 0 ∧
    (∀ 𝔭 ∈ T, ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (P : Sk.KirillovModel₂ F Y) θ, A.IsLocalComponentAt x₀ 𝔭 P → IsLocalCharacterAt χ 𝔭 θ → P.IsLocalGammaFactor θ (γ 𝔭)) ∧
    ∀ s : ℂ, s.re ≤ 1 / 2 → Λ s = C * Λ' (1 - s) * ∏ 𝔭 ∈ T, (γ 𝔭).eval (RingHom.id ℂ) ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (1 / 2 - s))
def X1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : Finset (FinitePrime₆ F)) (θ : FinitePrime₆ F → Fˣ →* ℂˣ), (∀ 𝔭 ∈ T, IsSmoothCharacterAtPrime 𝔭 (θ 𝔭)) →
  ∃ N χ, IsRayCharacter₂ True N χ ∧ ∀ 𝔭 ∈ T, ∃ θ', IsLocalCharacterAt χ 𝔭 θ' ∧ ∀ u : Fˣ, od 𝔭 u = 0 → θ' u = θ 𝔭 u
def X2 : Prop := ∀ (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] [NumberField (Fx W')] (i : 𝓞 (Fx W) →+* 𝓞 (Fx W')), IsCyclicStep₂ W W' i → ∃ N η d, IsRayCharacter₂ True N η ∧ IsIdealCharacterOf N η d ∧ ∀ 𝔭' : Ideal (𝓞 (Fx W')), 𝔭'.IsMaximal →
  (N : 𝓞 (Fx W')) ∉ 𝔭' → Ideal.absNorm 𝔭' = Ideal.absNorm (𝔭'.comap i) ^ orderOf (d (𝔭'.comap i)) ∧ ¬ 𝔭' ^ 2 ∣ (𝔭'.comap i).map i
def X3 : Prop := ∀ (F F' : Type) [Field F] [Field F'] [NumberField F] [NumberField F'] [Algebra F F'] s N (χ : (FiniteAdeles₁₀ F)ˣ →* ℂˣ), IsTotallyReal F' → IsRayCharacter₂ s N χ →
  ∃ χ' : (FiniteAdeles₁₀ F')ˣ →* ℂˣ, IsRayCharacter₂ s N χ' ∧ (∀ d, IsIdealCharacterOf N χ d → IsIdealCharacterOf N χ' fun 𝔫 => d (Ideal.relNorm (𝓞 F) 𝔫)) ∧ ∀ (𝔭 : FinitePrime₆ F) (𝔭' : FinitePrime₆ F') θ θ',
    𝔭'.asIdeal.under (𝓞 F) = 𝔭.asIdeal → IsLocalCharacterAt χ 𝔭 θ → IsLocalCharacterAt χ' 𝔭' θ' → IsLocalNormComposite 𝔭' θ θ'
def IsPrimeIndexNormalPair (W W' : Subgroup (HE.GK ℚ)) : Prop := TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W' ∧ W' ≤ W ∧ (W'.subgroupOf W).Normal ∧ (W'.relIndex W).Prime
def X4 : Prop := ∀ (l n : ℕ) (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], l.Prime → n ≠ 0 → TwoAdicTraceWeights.IsOpenContainingConjugations W → ∃ W', Relation.ReflTransGen IsPrimeIndexNormalPair W W' ∧
  ∀ [NumberField (Fx W')] [Algebra (Fx W) (Fx W')], (∀ c : Fx W, (algebraMap _ (Fx W') c : HE.Cl ℚ) = c) → ∀ (𝔭 : FinitePrime₆ (Fx W)) (𝔭' : FinitePrime₆ (Fx W')) θ,
    (l : 𝓞 (Fx W)) ∈ 𝔭.asIdeal → 𝔭'.asIdeal.under (𝓞 (Fx W)) = 𝔭.asIdeal → IsSmoothCharacterAtPrime 𝔭 θ → θ ^ n = 1 → IsLocalNormComposite 𝔭' θ 1
def IntegralSeriesRelation : Prop := ∀ (l : ℕ), ∀ (F : Type) [Field F] [NumberField F] V (M : ℕ) (a : 𝓞 F → Qb), l.Prime → l ≠ 2 → IsTotallyReal F → HilbertFormsHodgeTate.MultivariableSenOperator V → M ≠ 0 → HilbertFormsHodgeTate.IsHilbertModularFormCoeffs (HilbertQuasimodularForms.Γ F M) V a → ∃ M₀ : ℕ, M₀.Coprime l ∧
  ∀ (γ : SpecialLinearGroup (Fin 2) F) (μ : 𝓞 F) (b : 𝓞 F → ℂ), (∀ i k, ∃ c : 𝓞 F, (γ.1 - 1) i k = M₀ * (c : F)) → HilbertQuasimodularForms.Pos μ →
    (∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, HasSum (fun ν => b ν * HilbertQuasimodularForms.eF (ν / μ : F) z) (HilbertQuasimodularForms.sl γ V (HilbertQuasimodularForms.ev fun ν => (a ν : ℂ)) z)) →
    ∃ (Ω : IntermediateField ℚ Qb) (b' : 𝓞 F → Qb), FiniteDimensional ℚ Ω ∧ ∀ ν, b' ν ∈ Ω ∧ (b' ν : ℂ) = b ν
def PadicSeriesRadiusStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* ℂ_[l]), ∀ (F : Type) [Field F] [NumberField F] V (M c : ℕ) (C : ℝ) (a : 𝓞 F → Qb), IsTotallyReal F → HilbertFormsHodgeTate.MultivariableSenOperator V → M ≠ 0 →
  HilbertFormsHodgeTate.IsHilbertModularFormCoeffs (HilbertQuasimodularForms.Γ F M) V a → (∀ ν, ‖j (a ν)‖ ≤ C * (HilbertFormsHodgeTate.nm ν : ℝ) ^ c) → ∃ K : ℝ, ∀ ν, ‖j (a ν)‖ ≤ K
end PadicSections.G.CuspFormModules
