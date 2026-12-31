import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.CuspidalAdmissibility
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev Fa (K : Type) [Field K] [NumberField K] (n : ℕ) := GK K n → ℂ
def AtI (P : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop) : Prop :=
  (∀ w, P ℝ (jR w)) ∧ ∀ w, P ℂ (jC w) ∧ P ℂ ((jC w).comp (cj n))
def IsAdelicLieCompactSubmodule (U : Submodule ℂ (Fa K n)) : Prop := ∀ φ ∈ U, (AtI fun _ _ j => ∀ X, lieDerivativeAlong j X φ ∈ U) ∧
  (∀ k ∈ ArchimedeanMaximalCompactGL K n, rt ((k, 1) : GK K n) φ ∈ U) ∧ ∀ h, rt ((1, h) : GK K n) φ ∈ U
def IsIrreducibleAdelicModule (V : Submodule ℂ (Fa K n)) : Prop := IsAdelicLieCompactSubmodule V ∧ V ≠ ⊥ ∧ ∀ Q ≤ V, IsAdelicLieCompactSubmodule Q → Q = ⊥ ∨ Q = V
structure Fin' (φ : Fa K n) : Prop where
  sm : RankinSelbergTheory.Sm φ
  lev : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ
  kf : IsRightTranslationFinite ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n) φ
def Mod (φ : Fa K n) : Prop := ∀ g, ∃ (C : ℝ) (N : ℕ), ∀ h : ArchimedeanGL₃ K n, ‖φ (g * (h, 1))‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N
structure Pre (φ : Fa K n) : Prop extends Fin' φ where
  inv : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g
  mod : Mod φ
def IsCapelliFinite (φ : Fa K n) : Prop := ∃ U : Submodule ℂ (Fa K n), FiniteDimensional ℂ U ∧ φ ∈ U ∧
  AtI fun _ _ j => ∀ u, ∀ ψ ∈ U, capelli j u ψ ∈ U
def IsCuspidalFunction (φ : Fa K n) : Prop := ∀ g, SymplecticTransfer.Cuspidal (Γ1 K (Fin n)) (𝒩 K (Fin n)) (res1 (rt g φ))
def HasHeckeCentralCharacter (V : Submodule ℂ (Fa K n)) (om : Hecke K) : Prop := ∀ φ ∈ V, ∀ z g, φ (scA z * g) = om.χ z * φ g
def HasUnitaryCentralCharacter (V : Submodule ℂ (Fa K n)) : Prop := ∃ om, HasHeckeCentralCharacter V om ∧ ∀ z, ‖(om.χ z : ℂ)‖ = 1
def IsIrreducibleAdelicSubquotient (W V : Submodule ℂ (Fa K n)) : Prop := IsAdelicLieCompactSubmodule W ∧ IsAdelicLieCompactSubmodule V ∧ W < V ∧ ∀ U, IsAdelicLieCompactSubmodule U → W ≤ U → U ≤ V → U = W ∨ U = V
def IsRep (W V : Submodule ℂ (Fa K n)) : Prop := IsIrreducibleAdelicSubquotient W V ∧ ∀ φ ∈ V, Pre φ ∧ IsCapelliFinite φ
def IsSubquotientLocalComponent (W V : Submodule ℂ (Fa K n)) (v : Pl K) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (σ : Representation ℂ (GLv (Fin n) v) Y) : Prop :=
  ∃ T : Y →ₗ[ℂ] Fa K n, (∃ y, T y ∉ W) ∧ ∀ y, T y ∈ V ∧ ∀ g, T (σ g y) - rt (finitePlaceEmbeddingGL v g) (T y) ∈ W
def SubquotientReceivesModule (W V : Submodule ℂ (Fa K n)) {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (M : Set (GLFin n 𝕜 → ℂ)) : Prop :=
  ∃ T : (GLFin n 𝕜 → ℂ) →ₗ[ℂ] Fa K n, (∃ f ∈ M, T f ∉ W) ∧ ∀ f ∈ M, T f ∈ V ∧
    (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), T (rt k f) - rt (j k) (T f) ∈ W) ∧ ∀ X, T (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong j X (T f) ∈ W
def hk (v : Pl K) (t : GLv (Fin n) v) (φ : Fa K n) (g : GK K n) : ℂ :=
  ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) (t : _ ⧸ RamanujanSelberg.KO v n), φ (g * finitePlaceEmbeddingGL v h.out)
def HasSubquotientSatakeParameter (W V : Submodule ℂ (Fa K n)) (v : Pl K) (a : Multiset ℂ) : Prop := a.card = n ∧ ∃ φ ∈ V, φ ∉ W ∧
  (∀ k ∈ RamanujanSelberg.KO v n, rt (finitePlaceEmbeddingGL v k) φ = φ) ∧ ∀ ϖ, RamanujanSelberg.Unif v ϖ → ∀ i ≤ n,
    hk v (RamanujanSelberg.blockScalarDiagonal i ϖ) φ - ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * a.esymm i) • φ ∈ W
def IsAdelicSubquotientIso (V₀ V₁ W V : Submodule ℂ (Fa K n)) : Prop := ∃ T : Fa K n →ₗ[ℂ] Fa K n, V₁.map T ⊔ W = V ∧
  ∀ f ∈ V₁, (T f ∈ W ↔ f ∈ V₀) ∧ (AtI fun _ _ j => ∀ X, T (lieDerivativeAlong j X f) - lieDerivativeAlong j X (T f) ∈ W) ∧
    (∀ k ∈ ArchimedeanMaximalCompactGL K n, T (rt ((k, 1) : GK K n) f) - rt ((k, 1) : GK K n) (T f) ∈ W) ∧
    ∀ h, T (rt ((1, h) : GK K n) f) - rt ((1, h) : GK K n) (T f) ∈ W
def HasAdelicLeviComponent {r : ℕ} {m : Fin r → ℕ} (p : GK K (∑ i, m i)) (y : ∀ i, GK K (m i)) : Prop :=
  (∀ w, HasLeviBlocks (p.1.1 w) fun i => (y i).1.1 w) ∧ (∀ w, HasLeviBlocks (p.1.2 w) fun i => (y i).1.2 w) ∧ HasLeviBlocks p.2 fun i => (y i).2
def InIndI {r : ℕ} {m : Fin r → ℕ} (π : ∀ i, Cusp K (Fin (m i))) (f : Fa K (∑ i, m i)) : Prop := Fin' f ∧ ∀ k ∈ StandardMaximalCompactAdelic K _,
  ∃ Φ ∈ prods fun i => (π i).fin, ∀ p y, HasAdelicLeviComponent p y → f (p * k) = (∏ i, abI (adelicDet (y i)) ^ rho m i : ℝ) * Φ y
def pl (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (U : Submodule ℂ (Fa K n)) : Submodule ℂ (AdelicFunction K n) := U.map (LinearMap.funLeft ℂ ℂ e)
def CM (V : Submodule ℂ (Fa K n)) : Prop := IsIrreducibleAdelicModule V ∧ ∀ φ ∈ V, Pre φ ∧ IsCuspidalFunction φ
def fin (π : Cusp K (Fin n)) : Submodule ℂ (Fa K n) := Submodule.span ℂ π.fin
def IsFiniteVectorModuleOf (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (ρ : Rep K n) (π : Cusp K (Fin n)) : Prop := ρ.W = ⊥ ∧ ρ.V = pl e (fin π)
def tw (x : ℝ) (V : Submodule ℂ (Fa K n)) : Submodule ℂ (Fa K n) := V.map (mulFn fun g => (abI (adelicDet g) : ℂ) ^ (x : ℂ))
def Eqv (V : Submodule ℂ (Fa K n)) (T : Fa K n →ₗ[ℂ] Fa K n) : Prop := ∀ φ ∈ V,
  (AtI fun _ _ j => ∀ X, T (lieDerivativeAlong j X φ) = lieDerivativeAlong j X (T φ)) ∧
  (∀ k ∈ ArchimedeanMaximalCompactGL K n, T (rt ((k, 1) : GK K n) φ) = rt ((k, 1) : GK K n) (T φ)) ∧
  ∀ h, T (rt ((1, h) : GK K n) φ) = rt ((1, h) : GK K n) (T φ)
structure IsModerateCuspFunction (φ : Fa K n) : Prop where
  cont : Continuous φ
  inv : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g
  cen : ∀ z : IdeleGroup₃ K, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (scA z * g) = c * φ g
  lev : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ
  mod : Mod φ
  cusp : IsCuspidalFunction φ
def cv (ν : Measure (ArchimedeanGL₃ K n)) (a : ArchimedeanMatrixAlgebra₂ K n → ℂ) (φ : Fa K n) (g : GK K n) : ℂ := ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν
def HasUniformModerateGrowth (φ : Fa K n) : Prop := ∃ N : ℕ, ∀ (i : ℕ) (Ω : Set (GF K n)), IsCompact Ω → ∃ C : ℝ, ∀ h, ∀ k ∈ Ω,
  ‖iteratedFDeriv ℝ i (RankinSelbergTheory.lc φ (h, k)) 1‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N
def IsPeterssonData (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))) : Prop := μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K _) D μ
def SameSplitCentreAction (φ ψ : Fa K n) : Prop := ∃ s : ℂ, s.re = 0 ∧ Cen (Submodule.span ℂ {φ}) s ∧ Cen (Submodule.span ℂ {ψ}) s
end defs
def All (P : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → P K n
def A2I : Prop := ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))), (∀ i, 0 < m i) →
  (∀ V₀ V₁, IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI π f) → ∃ W V, IsRep W V ∧ IsAdelicSubquotientIso V₀ V₁ W V) ∧
  ∃ V₀ V₁, IsIrreducibleAdelicSubquotient V₀ V₁ ∧ (∀ f ∈ V₁, InIndI π f) ∧
    ∀ v, (∀ i, ((π i).loc v).Sph) → HasSubquotientSatakeParameter V₀ V₁ v (∑ i, RamanujanSelberg.satR (π i) v)
def InducedModuleAdmissible : Prop := ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))), (∀ i, 0 < m i) →
  ∀ T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ), FiniteDimensional ℂ T → ∃ U : Submodule ℂ (Fa K (∑ i, m i)), FiniteDimensional ℂ U ∧
    ∀ f, InIndI π f → (∀ a, (fun κ : StandardMaximalCompactAdelic K (∑ i, m i) => f (a * κ.1)) ∈ T) → f ∈ U
def ForAllGroupModelEquivalences (P : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), (RamanujanSelberg.G K n ≃ₜ* GK K n) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (e : RamanujanSelberg.G K n ≃ₜ* GK K n), RamanujanSelberg.IsAdelicModelComparison e → P K n e
def E0 : Prop := ForAllGroupModelEquivalences fun K _ _ n e => ∃ (c : GL (Fin n) (InfiniteAdeleSpace K) ≃* ArchimedeanGL₃ K n) (l : (Fin n → Fin n → InfiniteAdeleSpace K) ≃L[ℝ] ArchimedeanMatrixAlgebra₂ K n),
  (∀ h, e (jArch h) = (c h, 1)) ∧ (∀ h, e (finiteAdelicInclusion h) = (1, h)) ∧ (∀ h, rI (c h) = l h.val) ∧
  (∀ x, IsUnit (Matrix.of x).det ↔ l x ∈ Set.range rI) ∧ (∀ h, h ∈ UnitaryMatrices n (InfiniteAdeleSpace K) ↔ c h ∈ ArchimedeanMaximalCompactGL K n) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ h, height h ≤ C * ArchimedeanWhittakerTheory.ht (c h) ∧ ArchimedeanWhittakerTheory.ht (c h) ≤ C * height h) ∧ (∀ g, g ∈ AdelicMaximalCompact ↔ e g ∈ StandardMaximalCompactAdelic K n) ∧
  (∀ g, adelicAbs g.val.det = abI (adelicDet (e g))) ∧ (∀ (𝕜 : Type) [RCLike 𝕜] k, k ∈ UnitaryMatrices n 𝕜 ↔ k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) ∧
  ∀ P : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop,
    (AtInf fun 𝕜 _ j => P 𝕜 (e.toMulEquiv.toMonoidHom.comp j)) ↔ AtI P
def E1 : Prop := E0 → ForAllGroupModelEquivalences fun K _ _ n e => ∀ φ : Fa K n, (SmFin (φ ∘ e) ↔ Fin' φ) ∧ (IsAut (φ ∘ e) ↔ Pre φ ∧ IsCapelliFinite φ) ∧
  (Fin' φ → Continuous φ) ∧ (Pre φ → (AutomorphicRepresentation.HasVanishingConstantTerms (φ ∘ e) ↔ IsCuspidalFunction φ))
def E2 : Prop := E0 → ForAllGroupModelEquivalences fun K _ _ n e => (∀ U, ∃ U', U = pl e U') ∧ ∀ W V : Submodule ℂ (Fa K n),
  (Stable (pl e V) ↔ IsAdelicLieCompactSubmodule V) ∧ (IrrSub (pl e W) (pl e V) ↔ IsIrreducibleAdelicSubquotient W V) ∧ ∀ ρ : Rep K n, ρ.W = pl e W → ρ.V = pl e V →
    (∀ v (Y : Type) [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ (GLv (Fin n) v) Y), ρ.Loc v σ ↔ IsSubquotientLocalComponent W V v σ) ∧
    (∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* RamanujanSelberg.G K n) M, ρ.Receives j M ↔ SubquotientReceivesModule W V (e.toMulEquiv.toMonoidHom.comp j) M) ∧
    (∀ v a, ρ.HasSatakeParameters v a ↔ HasSubquotientSatakeParameter W V v a) ∧ (∀ V₀ V₁, ρ.IsoTo (pl e V₀) (pl e V₁) ↔ IsAdelicSubquotientIso V₀ V₁ W V) ∧
    (W = ⊥ → ∀ om, HasHeckeCentralCharacter V om → ∀ x : ℝ, (ρ.HasCentralExponent₃ x ↔ ∀ z, ‖(om.χ z : ℂ)‖ = abI z ^ (n * x)) ∧
      (ρ.Unitary ↔ ∀ z, ‖(om.χ z : ℂ)‖ = 1))
def E3 : Prop := E0 → E1 → ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (e : ∀ n, RamanujanSelberg.G K n ≃ₜ* GK K n),
  (∀ n, RamanujanSelberg.IsAdelicModelComparison (e n)) → ∀ (σ : ∀ i, Rep K (m i)) (π : ∀ i, Cusp K (Fin (m i))), (∀ i, ((σ i).V : Set (AdelicFunction K (m i))) =
    (fun φ => φ ∘ e _) '' (π i).fin) → ∀ f : Fa K (∑ i, m i), InInd σ (f ∘ e _) ↔ InIndI π f
def U1 : Prop := All fun K _ _ n => ∀ π : Cusp K (Fin n), (fin π : Set (Fa K n)) = π.fin ∧ IsAdelicLieCompactSubmodule (fin π) ∧ fin π ≠ ⊥ ∧
  (∀ φ ∈ π.1, φ ∈ π.fin ↔ (∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ) ∧
    IsRightTranslationFinite ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n) φ) ∧ ∀ x : ℝ, fin (π.twAbs x) = tw x (fin π)
def U2 : Prop := All fun K _ _ n => ∀ π : Cusp K (Fin n), π.Unitary → ∀ ψ ∈ π.fin, RankinSelbergTheory.IsSmoothBoundedCuspidal ψ
def U4 : Prop := U1 → All fun K _ _ n => ∀ π : Cusp K (Fin n), IsIrreducibleAdelicModule (fin π)
def TwP : Prop := All fun K _ _ n => ∀ (x : ℝ) (V : Submodule ℂ (Fa K n)), (CM V → CM (tw x V)) ∧ tw (-x) (tw x V) = V ∧
  ∀ om, V ≠ ⊥ → HasHeckeCentralCharacter V om → ∃ y : ℝ, HasUnitaryCentralCharacter (tw y V)
def U5 : Prop := U1 → U2 → U4 → TwP → All fun K _ _ n => ∀ π : Cusp K (Fin n), CM (fin π) ∧ (∀ φ ∈ fin π, IsCapelliFinite φ) ∧
  (π.Unitary ↔ HasUnitaryCentralCharacter (fin π))
def U6 : Prop := All fun K _ _ n => ∀ π : Cusp K (Fin n),
  (∀ v, ∃ j : (π.loc v).Y →ₗ[ℂ] Fa K n, j ≠ 0 ∧ (∀ y, j y ∈ π.fin) ∧ ∀ g y, j ((π.loc v).π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧
  AtI fun 𝕜 _ j => ∀ P, IsGK P → Maps j P π.1 → π.fin ⊆ Submodule.span ℂ
    {φ | ∃ T, IsGKModuleMap j P π.1 T ∧ (∀ f ∈ P, T f ∈ π.fin) ∧ φ ∈ P.map T}
def D0 : Prop := All fun K _ _ n => ∀ V : Submodule ℂ (Fa K n), IsIrreducibleAdelicModule V → (∀ φ ∈ V, Pre φ ∧ IsCapelliFinite φ) → ∃ om, HasHeckeCentralCharacter V om
def ModerateCuspFunctionBounded : Prop := All fun K _ _ n => ∀ φ : Fa K n, IsModerateCuspFunction φ → RankinSelbergTheory.Sm φ → HasUniformModerateGrowth φ → ∃ C, ∀ g, ‖φ g‖ ≤ C
def ModerateCuspConvolutionExists : Prop := All fun K _ _ n => ∀ φ : Fa K n, IsModerateCuspFunction φ → φ ≠ 0 → ∃ (ν : Measure (ArchimedeanGL₃ K n)) (a : _), ν.IsHaarMeasure ∧
  (glL (RP K) (CP K) n).Test a ∧ cv ν a φ ≠ 0 ∧ IsModerateCuspFunction (cv ν a φ) ∧ RankinSelbergTheory.Sm (cv ν a φ) ∧ HasUniformModerateGrowth (cv ν a φ)
def MgB : Prop := All fun K _ _ n => ∀ φ ψ : Fa K n, IsModerateCuspFunction φ → RankinSelbergTheory.IsSmoothBoundedCuspidal ψ → ∀ Ω, IsCompact Ω →
  ∃ C, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ g, ‖φ (g * x) * ψ (g * y)‖ ≤ C
def Pair : Prop := MgB → All fun K _ _ n => ∀ μ D, IsPeterssonData μ D → ∀ φ ψ : Fa K n, IsModerateCuspFunction φ → RankinSelbergTheory.IsSmoothBoundedCuspidal ψ → SameSplitCentreAction φ ψ →
  IntegrableOn (fun y : G1 K (Fin n) => φ y.1 * conj (ψ y.1)) D μ ∧ (∀ x, ipK μ D (rt x φ) (rt x ψ) = ipK μ D φ ψ) ∧
  (AtI fun _ _ j => ∀ X, RankinSelbergTheory.Sm φ → IsModerateCuspFunction (lieDerivativeAlong j X φ) → RankinSelbergTheory.IsSmoothBoundedCuspidal (lieDerivativeAlong j X ψ) →
    ipK μ D (lieDerivativeAlong j X φ) ψ + ipK μ D φ (lieDerivativeAlong j X ψ) = 0) ∧
  ∀ (Z : Type) [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) [SFinite ν]
    (α : Z → ℂ) (p : Z → GK K n) (C : Set Z), Integrable α ν → Continuous p → IsCompact C → (∀ z ∉ C, α z = 0) →
    ipK μ D (fun g => ∫ z, α z * φ (g * p z) ∂ν) ψ = ∫ z, α z * ipK μ D (rt (p z) φ) ψ ∂ν ∧
    ipK μ D φ (fun g => ∫ z, α z * ψ (g * p z) ∂ν) = ∫ z, conj (α z) * ipK μ D φ (rt (p z) ψ) ∂ν
def D3 : Prop := U1 → U2 → ModerateCuspFunctionBounded → ModerateCuspConvolutionExists → MgB → Pair → All fun K _ _ n => (∃ μ D, IsPeterssonData (K := K) (n := n) μ D) ∧
  ∀ (φ : Fa K n) μ D, IsPeterssonData μ D → IsModerateCuspFunction φ → φ ≠ 0 → IsRightTranslationFinite ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n) φ →
    ∃ π, PairsWithCuspidal φ π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0
def D4 : Prop := U1 → U2 → MgB → Pair → All fun K _ _ n => ∀ (V : Submodule ℂ (Fa K n)) π μ D, IsAdelicLieCompactSubmodule V →
  (∀ φ ∈ V, IsModerateCuspFunction φ ∧ Fin' φ ∧ PairsWithCuspidal φ π μ D) → ∃ T : Fa K n →ₗ[ℂ] Fa K n, Eqv V T ∧
    ∀ φ ∈ V, T φ ∈ π.fin ∧ ∀ ψ ∈ π.fin, ipK μ D (T φ) ψ = ipK μ D φ ψ
def M1 : Prop := U1 → U6 → All fun K _ _ n => ∀ (π π' : Cusp K (Fin n)) (T : Fa K n →ₗ[ℂ] Fa K n), Eqv (fin π) T →
  (∀ φ ∈ fin π, T φ ∈ π'.1 ∧ (T φ = 0 → φ = 0)) → π = π'
def CuspidalModuleIsFiniteVectors : Prop := All fun K _ _ n => ∀ V : Submodule ℂ (Fa K n), CM V → (∀ φ ∈ V, IsCapelliFinite φ) → ∃ π : Cusp K (Fin n), V = fin π
def D5 : Prop := U1 → U2 → U4 → U5 → U6 → TwP → D0 → ModerateCuspFunctionBounded → ModerateCuspConvolutionExists → MgB → Pair → D3 → D4 → M1 → CuspidalModuleIsFiniteVectors
def UpR : Prop := ForAllGroupModelEquivalences fun K _ _ n e => 0 < n → ∀ π : Cusp K (Fin n), ∃ ρ : Rep K n, IsFiniteVectorModuleOf e ρ π
def DnR : Prop := ForAllGroupModelEquivalences fun K _ _ n e => ∀ ρ : Rep K n, ρ.Cuspidal → ∃ π : Cusp K (Fin n), IsFiniteVectorModuleOf e ρ π
def FiniteVectorModuleTransfer : Prop := ForAllGroupModelEquivalences fun K _ _ n e => 0 < n → ∀ (ρ : Rep K n) (π : Cusp K (Fin n)), IsFiniteVectorModuleOf e ρ π → ρ.Cuspidal ∧
  ((ρ.V : Set (AdelicFunction K n)) = (fun φ => φ ∘ e) '' π.fin) ∧ (ρ.Unitary ↔ π.Unitary) ∧
  (∀ x : ℝ, ρ.HasCentralExponent₃ x ↔ (π.twAbs (-x : ℝ)).Unitary) ∧
  (∀ v (σ : Rp (GLv (Fin n) v)), σ.Good → (ρ.Loc v σ.π ↔ IsIsomorphicRep σ (π.loc v))) ∧
  (∀ v a, ρ.HasSatakeParameters v a ↔ (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a) ∧
  ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* RamanujanSelberg.G K n) (P : Submodule ℂ (GLFin n 𝕜 → ℂ)), IsGK P →
    (∀ Q : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop, AtI Q → Q 𝕜 (e.toMulEquiv.toMonoidHom.comp j)) →
    (ρ.Receives j P ↔ Maps (e.toMulEquiv.toMonoidHom.comp j) P π.1)
def AsUp : Prop := E0 → E1 → E2 → U1 → U2 → U4 → TwP → U5 → UpR
def AsDn : Prop := E0 → E1 → E2 → CuspidalModuleIsFiniteVectors → DnR
def AsOf : Prop := E0 → E1 → E2 → U1 → U2 → U4 → U5 → U6 → TwP → FiniteVectorModuleTransfer
def LanglandsFromModuleComparison : Prop := E0 → E1 → E2 → E3 → DnR → FiniteVectorModuleTransfer → A2I → AutomorphicRepresentation.Langlands
end AutomorphicRepComparison
