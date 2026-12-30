import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.BesselFunctions.LanglandsKernelDifferentialEquation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.BesselFunctions.LanglandsKernelNonzero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.BesselFunctions.LanglandsKernelDerivative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.BesselFunctions.LanglandsKernelIntegrable
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.BesselFunctions.LanglandsWhittakerEquationModerateGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter psi)
section
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def IsLocalFactorData (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) (P Pd : Pl K → Polynomial ℂ) (ε : Pl K → ℂ → ℂ) : Prop :=
  ∀ v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (psi v) (P v) (Pd v) (ε v)
def LfK (P : Pl K → Polynomial ℂ) (Q f : ℂ → ℂ) : Prop := ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∃ a,
  HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a ∧ f s = Q s * a
def IsTwistedConjugate (π : Cusp K (Fin n)) (π' : Cusp K (Fin n)) (t : ℝ) : Prop :=
  ∀ φ, φ ∈ π'.1 ↔ (fun g => conj (φ g * (ad g : ℂ) ^ (t * Complex.I))) ∈ π.1
def IsPoleCancellingFactor (π : Cusp K (Fin n)) (π' : Cusp K (Fin n)) (Q : ℂ → ℂ) : Prop :=
  ((∀ t, ¬ IsTwistedConjugate π π' t) ∧ Q = 1) ∨ ∃ t : ℝ, IsTwistedConjugate π π' t ∧ Q = fun s => s - 1 - t * Complex.I
def AdmΦ (Φ : ∀ v : Pl K, (Fin n → AdelicSymplecticBasics.Fv K v) → ℂ) : Prop :=
  (∀ v, Φ v ∈ SymplecticTransfer.SchwartzBruhatSpace n v) ∧ ∀ᶠ v in cofinite, Φ v = SymplecticTransfer.integralVectorIndicator n v
def HasPolynomiallyBoundedContinuation (x y δ : ℝ) (Q : ℂ → ℂ) (Ψ : ℝ → ℂ → ℂ) (Z : Pl K → ℂ → ℂ) : Prop := ∃ (I : ℝ → ℂ → ℂ) (x₀ C : ℝ) (N : ℕ),
  (∀ t, Differentiable ℂ (I t)) ∧ (∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖I s.im s‖ ≤ C * (1 + |s.im|) ^ N) ∧
  ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => Z v s) a ∧ ∀ t, I t s = Q s * Ψ t s * a
def Low (x y δ : ℝ) (Ψ : ℝ → ℂ → ℂ) : Prop := 0 < δ ∧ (∀ t, Differentiable ℂ (Ψ t)) ∧
  ∀ s : ℂ, x ≤ s.re → s.re ≤ y → δ ≤ ‖Ψ s.im s‖
def HasDualCommonContinuation (Q Ψ Ψd : ℂ → ℂ) (Z Zd : Pl K → ℂ → ℂ) : Prop := ∃ (I : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ I ∧
  ∀ s : ℂ, x₀ < s.re → (∀ a, HasProd (fun v => Z v s) a → I s = Q s * Ψ s * a) ∧
    ∃ a, HasProd (fun v => Zd v s) a ∧ I (1 - s) = Q (1 - s) * Ψd s * a
def EqualRankIntegral₂ (μ : Measure (G K n)) (DP : Set (G K n)) (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (s : ℂ) : ℂ :=
  ∫ g in DP, φ g * φ' g * (Φ (lr g) * (ad g : ℂ) ^ s) ∂μ
end
def CrudeSatakeBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), π.Unitary →
  ∃ C : ℝ, ∀ v α, HeckeM (π.loc v) α → ∀ i, ‖α i‖ ≤ SymplecticTransfer.qv v ^ C ∧ ‖(α i)⁻¹‖ ≤ SymplecticTransfer.qv v ^ C
def DirLt : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (π : Cusp K (Fin m)) (π' : Cusp K (Fin n)) (x y : ℝ),
  0 < n → n < m → π.Unitary → π'.Unitary → ∃ δ Ψ, Low x y δ Ψ ∧ ∀ W W', Adm true π W → Adm false π' W' →
    HasPolynomiallyBoundedContinuation x y δ 1 Ψ fun v => PsiJ (psi v) 0 (W v) (W' v)
def DualLt : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (π : Cusp K (Fin m)) (π' : Cusp K (Fin n)),
  0 < n → n < m → π.Unitary → π'.Unitary → ∃ Ψ Ψd : ℂ → ℂ, Differentiable ℂ Ψd ∧ Ψd ≠ 0 ∧
    ∀ π₁ π₁', π₁.Unitary → π₁'.Unitary → SameInf π π₁ → SameInf π' π₁' → ∀ W W', Adm true π₁ W → Adm false π₁' W' →
      HasDualCommonContinuation 1 Ψ Ψd (fun v => PsiJ (psi v) 0 (W v) (W' v))
        fun v => PsiJ (psi v) (m - n - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ m n v) (tilde (W v))) (tilde (W' v))
def DirEq : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π π' : Cusp K (Fin n)) (x y : ℝ) Q,
  0 < n → π.Unitary → π'.Unitary → IsPoleCancellingFactor π π' Q → ∃ δ Ψ, Low x y δ Ψ ∧ ∀ W W' Φ, Adm true π W → Adm false π' W' → AdmΦ Φ →
    HasPolynomiallyBoundedContinuation x y δ Q Ψ fun v => PsiE (W v) (W' v) (Φ v)
def DualEq : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π π' : Cusp K (Fin n)),
  0 < n → π.Unitary → π'.Unitary → ∃ Ψ Ψd : ℂ → ℂ, Differentiable ℂ Ψd ∧ Ψd ≠ 0 ∧
    ∀ π₁ π₁', π₁.Unitary → π₁'.Unitary → SameInf π π₁ → SameInf π' π₁' → ∃ t : ℝ, ∀ W W' Φ, Adm true π₁ W → Adm false π₁' W' →
      AdmΦ Φ → HasDualCommonContinuation (fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I)) Ψ Ψd (fun v => PsiE (W v) (W' v) (Φ v))
        fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φ v))
def ConjugateRankinSelbergEntire : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) P Pd ε, 0 < n →
  0 < m → π.Unitary → π'.Unitary → IsLocalFactorData π π' P Pd ε → (n ≠ m → ∃ f, Differentiable ℂ f ∧ Poly f ∧ LfK P 1 f) ∧
  ∀ (h : m = n) Q, IsPoleCancellingFactor π (h ▸ π') Q → ∃ f, Differentiable ℂ f ∧ Poly f ∧ LfK P Q f
def EqualRankFunctionalEquation₃ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP (μ₁ : Measure (G1 K (Fin n))) D₁
  (U : Subgroup (GF K n)) (L : ℕ) (x y : ℝ), 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → μ₁.IsHaarMeasure →
  SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ → IsOpen (U : Set (GF K n)) → 0 < L → ∃ (c : ℝ) (k : ℕ) (C : ℝ), 0 < c ∧
  ∀ φ φ' B B' Φ A (z : ℂ), IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → IsSmoothBoundedCuspidal φ' → RightDerivativesBounded₂ 0 B' φ' → RapidDecayWithFourier Φ → Bd L k A Φ → Bd L k A (FT Φ) → z.re = 0 →
    (∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (z * τ) * (φ g * φ' g)) →
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖E s‖ ≤ C * B * B' * A) ∧
      let R := c * ∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁
      ‖R‖ ≤ C * B * B' ∧ ∀ s : ℂ,
      (1 < s.re → IntegrableOn (fun g => φ g * φ' g * (Φ (lr g) * (ad g : ℂ) ^ s)) DP μ ∧ EqualRankIntegral₂ μ DP φ φ' Φ s =
        E s + R * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z))) ∧
      (s.re < 0 → EqualRankIntegral₂ μ DP (ti φ) (ti φ') (FT Φ) (1 - s) =
        E s + R * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z)))
def KirillovKernelEqualRank : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (b : Bool), 0 < n → ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ K n),
  ∃ (f : ArchimedeanGL₃ K n → ℂ) (T : ℝ → ArchimedeanRowVector K (Fin n) → Op K n) (a : ArchimedeanRowVector K (Fin n) → SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ),
    Continuous f ∧ f 1 = 1 ∧ (∀ u, IsArchimedeanUnitriangular u → ∀ h, f (u * h) = cb b u * f h) ∧
    (∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) ∧ (∀ t y, GoodOp (T t y)) ∧ (∀ y, a y 0 = 0) ∧
    (Continuous fun p : ArchimedeanRowVector K (Fin n) × ArchimedeanRowVector K (Fin n) => a p.1 p.2) ∧
    (∀ k l, ∃ (C : ℝ) (N : ℕ), ∀ y, SchwartzMap.seminorm ℝ k l (a y) ≤ C * (1 + ‖y‖) ^ N) ∧
    (∀ t φ, IsSmoothBoundedCuspidal φ → (Continuous fun p : ArchimedeanRowVector K (Fin n) × G K n => lift (T t p.1) φ p.2) ∧ ∀ h r,
      PartialWhittakerCoefficient (χb K b) 1 (fun g => ∫ y, lift (T t y) φ g * a y (inf (lr g)) ∂μI K (Fin n)) (h, r) =
        f h * (adI h : ℂ) ^ (-(t * Complex.I)) * PartialWhittakerCoefficient (χb K b) 1 φ (1, r)) ∧
    ∀ k M : ℕ, ∃ (k' N : ℕ) (C : ℝ), ∀ t y φ B, IsSmoothBoundedCuspidal φ → RightDerivativesBounded₂ k' B φ →
      RightDerivativesBounded₂ k (C * (1 + |t|) ^ N * (1 + ‖y‖) ^ (-(M : ℝ)) * B) (lift (T t y) φ)
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter psi)
def KirillovDualProductForm : Prop := ∀ (K : Type) [Field K] [NumberField K] (n j : ℕ) (b : Bool), ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ K n),
  ∃ (f : ArchimedeanGL₃ K n → ℂ) (Θ : (Fin j → Fin n → ArchimedeanCompletionProduct K) → ℝ) (T : Op K (n + 1 + j)), Continuous f ∧ f 1 = 1 ∧
    (∀ u, IsArchimedeanUnitriangular u → ∀ h, f (u * h) = cb b u * f h) ∧ (∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) ∧
    Continuous Θ ∧ HasCompactSupport Θ ∧ (∀ x, 0 ≤ Θ x) ∧ Θ 0 = 1 ∧ GoodOp T ∧
    ∀ φ, IsSmoothBoundedCuspidal φ → ∀ h x a, PartialWhittakerCoefficient (χb K b) 1 (lift T φ) (archimedeanBlockElement _ h x, a) = f h * Θ x * PartialWhittakerCoefficient (χb K b) 1 φ (1, a)
def IsUnfoldable {K : Type} [Field K] [NumberField K] {n : ℕ} (m : ℕ) (b : Bool) (φ' : G K n → ℂ) : Prop :=
  ∀ (hnm : n < m) (μ : Measure (G K n)) D DN, μ.IsHaarMeasure → IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain 0 μ DN → ∀ φ, IsSmoothBoundedCuspidal φ → ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re →
    IntegrableOn (fun h => PartialWhittakerCoefficient (χb K b) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !b) 1 φ' h * (ad h : ℂ) ^ (s - ((m : ℂ) - n) / 2)) DN μ ∧
    GlobalRankinSelbergIntegral₂ hnm.le (χb K b) μ D φ φ' s =
      ∫ h in DN, PartialWhittakerCoefficient (χb K b) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !b) 1 φ' h * (ad h : ℂ) ^ (s - ((m : ℂ) - n) / 2) ∂μ
structure Aut' {K : Type} [Field K] [NumberField K] {n : ℕ} (m : ℕ) (φ' : G K n → ℂ) (w' : ArchimedeanGL₃ K n → ℂ)
    (W' : ∀ v : Pl K, GLv (Fin n) v → ℂ) : Prop where
  au : Au φ'
  mg : ∃ r B, HasModerateGrowth₃ r B φ'
  u1 : IsUnfoldable m true φ'
  u2 : IsUnfoldable m false (ti φ')
  wk : PartialWhittakerCoefficient (χb K false) 1 φ' = pW w' W'
  wt : ∀ g, PartialWhittakerCoefficient (χb K true) 1 (ti φ') g = PartialWhittakerCoefficient (χb K false) 1 φ' (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * iT g)
  ae : AeS W'
  cont : ∀ v, Continuous (W' v)
  eqv : ∀ v u, SymplecticTransfer.UniT u → ∀ g, W' v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W' v g
def GenDual : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (π : Cusp K (Fin m)) (w' : ArchimedeanGL₃ K n → ℂ),
  0 < n → n < m → π.Unitary → Continuous w' → (∀ u, IsArchimedeanUnitriangular u → ∀ g, w' (u * g) = cb false u * w' g) →
  w' (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K)).1 ≠ 0 → ∃ Ψ Ψd : ℂ → ℂ, Differentiable ℂ Ψd ∧ Ψd ≠ 0 ∧
    ∀ π₁, π₁.Unitary → SameInf π π₁ → ∀ W φ' W', Adm true π₁ W → Aut' m φ' w' W' →
      HasDualCommonContinuation 1 Ψ Ψd (fun v => PsiJ (psi v) 0 (W v) (W' v))
        fun v => PsiJ (psi v) (m - n - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ m n v) (tilde (W v))) (tilde (W' v))
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter psi)
def ScaledBesselK (μ : ℂ) (y : ℝ) : ℂ := ∫ r in Ioi (0 : ℝ), (Real.exp (-(2 * Real.pi * y * (r + r⁻¹))) : ℂ) * (r : ℂ) ^ (μ - 1)
section
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def IsSphericalWhittakerComplex (u₁ u₂ : ℂ) (w : ArchimedeanGL₃ K 2 → ℂ) : Prop := Continuous w ∧ ∀ (u t k : ArchimedeanGL₃ K 2) (y : CP K → Fin 2 → ℝ), IsArchimedeanUnitriangular u →
  (∀ v i, 0 < y v i) → (∀ v, (t.2 v).val = diagonal fun i => (y v i : ℂ)) → (∀ v, k.2 v ∈ UnitaryMaximalCompact ℂ (Fin 2)) →
  w (u * t * k) = cb false u * ∏ v, ((y v 0 / y v 1 : ℝ) : ℂ) * ((y v 0 * y v 1 : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (y v 0 / y v 1)
def opAt (v : CP K) (T : (GL (Fin n) ℂ → ℂ) → GL (Fin n) ℂ → ℂ) : Op K n :=
  fun F g => T (fun y => F (g.1, Function.update g.2 v y)) (g.2 v)
def c1 (b : Bool) (u : GL (Fin n) ℂ) : ℂ := Complex.exp ((if b then 1 else -1) * (2 * Real.pi * Complex.I * (2 * (SymplecticTransfer.supA u.val).re)))
end
def MaassFixedVectorBesselFactorisation : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (π : Cusp K (Fin 2)) e u₁ u₂, π.Unitary →
  MaassInf π e u₁ u₂ → |(u₁ - u₂).re| < 1 → ∃ w, IsSphericalWhittakerComplex u₁ u₂ w ∧ Fac false π w
def BesselFunctionProperties : Prop := (∀ μ y, 0 < y → ScaledBesselK (-μ) y = ScaledBesselK μ y) ∧ (∀ μ, ContDiffOn ℝ (⊤ : ℕ∞) (ScaledBesselK μ) (Ioi 0)) ∧ (∀ μ, ∃ y, 0 < y ∧ ScaledBesselK μ y ≠ 0) ∧
  (∀ μ (N : ℕ), ∃ C, ∀ y, 1 ≤ y → ‖ScaledBesselK μ y‖ ≤ C * y ^ (-(N : ℝ))) ∧ ∀ μ : ℝ, 0 < μ → μ < 1 → ∃ (a : ℂ) (C : ℝ), a ≠ 0 ∧
    ∀ y, 0 < y → y ≤ 1 → ‖ScaledBesselK μ y - a * (y : ℂ) ^ (-(μ : ℂ))‖ ≤ C * y ^ μ
def FactorizableArchWhittaker₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) (π : Cusp K (Fin n)) (b : Bool), 0 < n →
  π.Unitary → ∃ w : CP K → GL (Fin n) ℂ → ℂ, (∀ v, Continuous (w v) ∧ w v 1 = 1 ∧
    ∀ u, SymplecticTransfer.UniT u → ∀ g, w v (u * g) = c1 b u * w v g) ∧ Fac b π fun g => ∏ v, w v (g.2 v)
def KirillovOneComplexPlace : Prop := ∀ (K : Type) [Field K] [NumberField K] (n j : ℕ) (b : Bool) (v : CP K), ∀ Ω ∈ 𝓝 (1 : GL (Fin n) ℂ),
  ∃ (f : GL (Fin n) ℂ → ℂ) (Θ : (Fin j → Fin n → ℂ) → ℝ) (T : (GL (Fin (n + 1 + j)) ℂ → ℂ) → GL (Fin (n + 1 + j)) ℂ → ℂ),
    Continuous f ∧ f 1 = 1 ∧ (∀ u, SymplecticTransfer.UniT u → ∀ h, f (u * h) = c1 b u * f h) ∧
    (∀ h, f h ≠ 0 → ∃ u, SymplecticTransfer.UniT u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) ∧
    Continuous Θ ∧ HasCompactSupport Θ ∧ (∀ x, 0 ≤ Θ x) ∧ Θ 0 = 1 ∧ GoodOp (opAt (K := K) v T) ∧
    ∀ φ, IsSmoothBoundedCuspidal φ → ∀ g : G K (n + 1 + j), g.1.2 v = 1 → ∀ h x,
      PartialWhittakerCoefficient (χb K b) 1 (lift (opAt v T) φ) (g * jC v (bl _ h x)) = f h * Θ x * PartialWhittakerCoefficient (χb K b) 1 φ g
def WhittakerColumnStepAtComplexPlace : Prop := ∀ (K : Type) [Field K] [NumberField K] (k m : ℕ) (hk : k < m) (b : Bool) (v : CP K)
  (Φ : (Fin k → ℂ) → ℂ) (s : (Fin k → ℂ) → Matrix (Fin k) (Fin k) ℂ), ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
  ContDiff ℝ (⊤ : ℕ∞) s → (∀ x ∈ tsupport Φ, (s x).det ≠ 0) →
  ∃ T : (GL (Fin m) ℂ → ℂ) → GL (Fin m) ℂ → ℂ, GoodOp (opAt (K := K) v T) ∧ ∀ φ, IsSmoothBoundedCuspidal φ → ∀ g : G K m, g.1.2 v = 1 →
    ∀ h : GL (Fin k) ℂ, PartialWhittakerCoefficient (χb K b) 1 (lift (opAt v T) φ) (g * jC v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hk.le h)) = Φ (SymplecticTransfer.eA k ℂ ᵥ* h.val) *
      PartialWhittakerCoefficient (χb K b) 1 φ (g * jC v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hk.le (h * (toGL (s (SymplecticTransfer.eA k ℂ ᵥ* h.val)))⁻¹)))
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter psi)
def IsArchWhittakerOfType {K : Type} [Field K] [NumberField K] (e : ℕ) (u₁ u₂ : ℂ) (w : ArchimedeanGL₃ K 2 → ℂ) : Prop := Continuous w ∧
  ∀ (u t k : ArchimedeanGL₃ K 2) (x : RP K → Fin 2 → ℝ) (y : CP K → Fin 2 → ℝ), IsArchimedeanUnitriangular u → (∀ v i, 0 < x v i) → (∀ v i, 0 < y v i) →
  (∀ v, (t.1 v).val = diagonal (x v)) → (∀ v, (t.2 v).val = diagonal fun i => (y v i : ℂ)) →
  (∀ v, k.1 v ∈ UnitaryMaximalCompact ℝ (Fin 2)) → (∀ v, k.2 v ∈ UnitaryMaximalCompact ℂ (Fin 2)) → w (u * t * k) = cb false u *
    (∏ v, (((k.1 v).val.det : ℝ) : ℂ) ^ e * ((x v 0 / x v 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((x v 0 * x v 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) *
      ScaledBesselK ((u₁ - u₂) / 2) (x v 0 / x v 1 / 2)) *
    ∏ v, ((y v 0 / y v 1 : ℝ) : ℂ) * ((y v 0 * y v 1 : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (y v 0 / y v 1)
def MaassWhittakerBesselFactorisation : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 2)) e u₁ u₂, π.Unitary →
  MaassInf π e u₁ u₂ → |(u₁ - u₂).re| < 1 → ∃ w, IsArchWhittakerOfType e u₁ u₂ w ∧ Fac false π w
def GenDualE : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 2)) (w' : ArchimedeanGL₃ K 2 → ℂ),
  π.Unitary → Continuous w' → (∀ u, IsArchimedeanUnitriangular u → ∀ g, w' (u * g) = cb false u * w' g) →
  w' (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1 ≠ 0 → ∃ Ψ Ψd : ℂ → ℂ, Differentiable ℂ Ψd ∧ Ψd ≠ 0 ∧
    ∀ W φ' W' Φ (z : ℂ), Adm true π W → Aut' 0 φ' w' W' → (∀ (τ : ℝ) g, φ' (scA (aI τ) * g) = Complex.exp (z * τ) * φ' g) →
      AdmΦ Φ → ∃ c : ℂ, HasDualCommonContinuation (fun s => (s - 1 - c) * (s - c)) Ψ Ψd (fun v => PsiE (W v) (W' v) (Φ v))
        fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φ v))
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
namespace EqualRankIntegral
open AutomorphicRepresentationsGL
def EqualRankIntegrandBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP
  (U : Subgroup (GF K n)) (L : ℕ) (x y : ℝ), 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP →
  IsOpen (U : Set (GF K n)) → 0 < L → 1 < x → ∃ (k : ℕ) (C : ℝ),
  ∀ φ φ' B B' (Φ : AdelicRowVector K (Fin n) → ℂ) A (z : ℂ), IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → IsSmoothBoundedCuspidal φ' → RightDerivativesBounded₂ 0 B' φ' → Bd L k A Φ → z.re = 0 →
    (∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (z * τ) * (φ g * φ' g)) →
    ∀ σ : ℝ, x ≤ σ → σ ≤ y →
      ∫⁻ g in DP, ‖φ g * φ' g‖ₑ * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ) ∂μ ≤ ENNReal.ofReal (C * B * B' * A)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def PhF (Φ : ∀ v : Pl K, (Fin n → AdelicSymplecticBasics.Fv K v) → ℂ) (x : Fin n → FiniteAdeles₄ K) : ℂ := ∏ᶠ v, Φ v fun i => ev v (x i)
structure IsBoundedLatticeSupported (b : (Fin n → FiniteAdeles₄ K) → ℂ) (L : ℕ) (M : ℝ) : Prop where
  cont : Continuous b
  bd : ∀ x, ‖b x‖ ≤ M
  lev : ∀ x, b x ≠ 0 → ∀ i, (L : FiniteAdeles₄ K) * x i ∈ IntegralFiniteAdeles₃ K
end EqualRankIntegral
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open Real
def gam (μ ρ : ℝ) : ℝ := exp (-(2 * π * ρ)) * ρ ^ (μ - 1)
def GammaWeightedTransform (μ : ℝ) (h : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ ρ in Ioi (0 : ℝ), gam μ ρ * h (2 * π * ε / ρ)
def HS : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {h | ∃ l > (0 : ℝ), h = fun τ => exp (-(l * τ))}
def invertedMellinMoment (a : ℝ) (g : ℝ → ℝ) : ℝ := ∫ τ in Ioi (0 : ℝ), τ ^ (a - 1) * g (2 * π / τ)
variable {μ a : ℝ} {h g : ℝ → ℝ} {L : ℕ}
theorem gam_int (hμ : 0 < μ) : IntegrableOn (gam μ) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := μ - 1) (p := 1) (b := 2 * π) (by linarith) one_pos (by positivity)
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [gam, mul_comm]
theorem gam_pos {ρ : ℝ} (h : 0 < ρ) : 0 < gam μ ρ := mul_pos (exp_pos _) (rpow_pos_of_pos h _)
theorem HS_bd (hh : h ∈ HS) : Continuous h ∧ ∃ C, ∀ τ, 0 ≤ τ → |h τ| ≤ C := by
  induction hh using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨l, l0, rfl⟩ := m
    exact ⟨by fun_prop, 1, fun τ t => by rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩
  | zero => exact ⟨continuous_const, 0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨a, C, a'⟩ := a; obtain ⟨b, D, b'⟩ := b
    exact ⟨a.add b, C + D, fun τ t => (abs_add_le _ _).trans (add_le_add (a' τ t) (b' τ t))⟩
  | smul r _ _ a =>
    obtain ⟨a, C, a'⟩ := a
    exact ⟨a.const_smul r, |r| * C, fun τ t => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (a' τ t) (abs_nonneg _)⟩
theorem HS_dil (hh : h ∈ HS) : (fun τ => h (2 * τ)) ∈ HS := by
  induction hh using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨l, l0, rfl⟩ := m
    exact Submodule.subset_span ⟨l * 2, by positivity, by simp [mul_assoc]⟩
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul r _ _ a => exact HS.smul_mem r a
theorem HS_exp (hh : h ∈ HS) : (fun τ => exp (-τ) * h τ) ∈ HS := by
  induction hh using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨l, l0, rfl⟩ := m
    exact Submodule.subset_span ⟨1 + l, by positivity, funext fun τ => by rw [← exp_add]; ring_nf⟩
  | zero => convert zero_mem HS using 1; funext τ; simp
  | add _ _ _ _ a b => convert add_mem a b using 1; funext τ; simp [mul_add]
  | smul r _ _ a => convert HS.smul_mem r a using 1; funext τ; simp [mul_left_comm]
theorem HS_one : (fun τ => exp (-τ)) ∈ HS := Submodule.subset_span ⟨1, one_pos, by simp⟩
theorem HS_base (L : ℕ) : (fun τ => 1 - (1 - exp (-τ)) ^ (L + 1)) ∈ HS := by
  induction L with
  | zero => simpa using HS_one
  | succ L ih =>
    convert (sub_mem (add_mem ih HS_one) (HS_exp ih)) using 1
    funext τ; simp only [Pi.add_apply, Pi.sub_apply]; ring
theorem integrableOn_gam_mul (hμ : 0 < μ) (hc : Continuous h) {C} (b : ∀ τ, 0 ≤ τ → |h τ| ≤ C) {ε : ℝ} (e : 0 ≤ ε) :
    IntegrableOn (fun ρ => gam μ ρ * h (2 * π * ε / ρ)) (Ioi 0) := by
  refine Integrable.mul_bdd (c := C) (gam_int hμ) (hc.measurable.comp (by fun_prop)).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun ρ r => b _ (by have : (0 : ℝ) < ρ := r; positivity))
theorem abs_GB_le (hμ : 0 < μ) {C} (b : ∀ τ, 0 ≤ τ → |h τ| ≤ C) {ε : ℝ} (e : 0 ≤ ε) : |GammaWeightedTransform μ h ε| ≤ GammaWeightedTransform μ 1 0 * C := by
  rw [GammaWeightedTransform, GammaWeightedTransform, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (by simpa [IntegrableOn] using (gam_int hμ).mul_const C)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun ρ r => ?_))
  have r : (0 : ℝ) < ρ := r
  rw [norm_mul, Real.norm_of_nonneg (gam_pos r).le, Pi.one_apply, mul_one]
  exact mul_le_mul_of_nonneg_left (b _ (by positivity)) (gam_pos r).le
theorem GB_pos_of_pos (hμ : 0 < μ) (hc : Continuous h) {C} (b : ∀ τ, 0 ≤ τ → |h τ| ≤ C) (p : ∀ τ, 0 < h τ) {ε : ℝ} (e : 0 ≤ ε) :
    0 < GammaWeightedTransform μ h ε := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun ρ r =>
    (mul_pos (gam_pos r) (p _)).le)) (integrableOn_gam_mul hμ hc b e)).2 ?_
  rw [inter_eq_right.2 (show Ioi 0 ⊆ Function.support (fun ρ => gam μ ρ * h (2 * π * ε / ρ)) from fun ρ r => (mul_pos (gam_pos r) (p _)).ne')]; simp
def IsBoundedVanishingToOrder (L : ℕ) (g : ℝ → ℝ) : Prop := Continuous g ∧ ∃ C, ∀ τ, 0 < τ → |g τ| ≤ C ∧ |g τ| ≤ C * τ ^ L
theorem integrableOn_rpow_mul_of_sml (s : IsBoundedVanishingToOrder L g) (a0 : 0 < a) (aL : a < L) : IntegrableOn (fun τ => τ ^ (a - 1) * g (2 * π / τ)) (Ioi 0) := by
  obtain ⟨c, C, b⟩ := s
  have m : Measurable fun τ : ℝ => τ ^ (a - 1) * g (2 * π / τ) := (by fun_prop : Measurable fun τ : ℝ => τ ^ (a - 1)).mul
    (c.measurable.comp (by fun_prop))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (((intervalIntegral.intervalIntegrable_rpow' (r := a - 1) (a := 0) (b := 1) (by linarith)).1).mul_const C)
      m.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun τ t => ?_))
    rw [norm_mul, Real.norm_of_nonneg (rpow_pos_of_pos t.1 _).le]
    exact mul_le_mul_of_nonneg_left (b _ (by have := t.1; positivity)).1 (rpow_pos_of_pos t.1 _).le
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := a - 1 - L) (by linarith) one_pos).mul_const (C * (2 * π) ^ L))
      m.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun τ t => ?_))
    have t : 0 < τ := one_pos.trans t
    rw [norm_mul, Real.norm_of_nonneg (rpow_pos_of_pos t _).le, rpow_sub_natCast t.ne']
    refine (mul_le_mul_of_nonneg_left (b _ (by positivity)).2 (rpow_pos_of_pos t _).le).trans_eq ?_
    rw [div_pow]; ring
theorem mom_comp_two_mul : invertedMellinMoment a (fun τ => g (2 * τ)) = 2 ^ a * invertedMellinMoment a g := by
  have := integral_comp_mul_left_Ioi (fun τ => τ ^ (a - 1) * g (2 * (2 * π / τ))) 0 two_pos
  rw [mul_zero, ← invertedMellinMoment.eq_1 a fun τ => g (2 * τ), setIntegral_congr_fun measurableSet_Ioi
    (g := fun τ => 2 ^ (a - 1) * (τ ^ (a - 1) * g (2 * π / τ))) (fun τ t => by
      have t : 0 < τ := t
      simp only [mul_rpow two_pos.le t.le, mul_assoc]; congr 3; field_simp), integral_const_mul, ← invertedMellinMoment.eq_1,
    rpow_sub_one two_ne_zero, smul_eq_mul] at this
  linarith
theorem IsBoundedVanishingToOrder.dil (s : IsBoundedVanishingToOrder L g) : IsBoundedVanishingToOrder L fun τ => g (2 * τ) := by
  obtain ⟨c, C, b⟩ := s
  have C0 : 0 ≤ C := (abs_nonneg _).trans (b 1 one_pos).1
  refine ⟨by fun_prop, C * 2 ^ L, fun τ t => ⟨(b _ (by positivity)).1.trans (le_mul_of_one_le_right C0
    (one_le_pow₀ one_le_two)), (b _ (by positivity)).2.trans_eq (by rw [mul_pow, mul_assoc])⟩⟩
theorem IsBoundedVanishingToOrder.lin {g'} (s : IsBoundedVanishingToOrder L g) (s' : IsBoundedVanishingToOrder L g') (x y : ℝ) : IsBoundedVanishingToOrder L fun τ => x * g τ + y * g' τ := by
  obtain ⟨c, C, b⟩ := s
  obtain ⟨c', C', b'⟩ := s'
  refine ⟨by fun_prop, |x| * C + |y| * C', fun τ t => ⟨(abs_add_le _ _).trans ?_, (abs_add_le _ _).trans ?_⟩⟩ <;>
    rw [abs_mul, abs_mul]
  · gcongr; exacts [(b τ t).1, (b' τ t).1]
  · rw [add_mul, mul_assoc, mul_assoc]; gcongr; exacts [(b τ t).2, (b' τ t).2]
theorem ex_kill (hμ : 0 < μ) (M : ℕ) (hL : μ + M < L) (k : ℕ) (hk : k ≤ M) :
    ∃ h ∈ HS, IsBoundedVanishingToOrder L (fun τ => h τ - 1) ∧ ∀ i < k, invertedMellinMoment (μ + i) (fun τ => h τ - 1) = 0 := by
  induction k with
  | zero =>
    obtain ⟨L, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by
      have : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
      have : 0 < L := by exact_mod_cast this
      omega⟩
    refine ⟨_, HS_base L, ⟨by fun_prop, 1, fun τ t => ?_⟩, by simp⟩
    have a : 0 ≤ 1 - exp (-τ) := sub_nonneg.2 (exp_le_one_iff.2 (by linarith))
    beta_reduce
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (pow_nonneg a _), one_mul]
    exact ⟨pow_le_one₀ a (by linarith [exp_pos (-τ)]), pow_le_pow_left₀ a (by linarith [add_one_le_exp (-τ)]) _⟩
  | succ k ih =>
    obtain ⟨h, a, b, c⟩ := ih (by omega)
    have d : (1 : ℝ) - 2 ^ (μ + k) ≠ 0 := sub_ne_zero.2 (one_lt_rpow one_lt_two (by positivity)).ne
    obtain ⟨x, hx⟩ : ∃ x, x = ((1 : ℝ) - 2 ^ (μ + k))⁻¹ := ⟨_, rfl⟩
    have e : (fun τ => (x • (fun τ => h (2 * τ)) + (-(x * 2 ^ (μ + k))) • h) τ - 1) =
        fun τ => x * (h (2 * τ) - 1) + -(x * 2 ^ (μ + k)) * (h τ - 1) := funext fun τ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx]; field_simp; ring
    refine ⟨_, add_mem (HS.smul_mem x (HS_dil a)) (HS.smul_mem (-(x * 2 ^ (μ + k))) a), e ▸ b.dil.lin b _ _, fun i hi => ?_⟩
    have l : μ + i < L := lt_of_le_of_lt (by gcongr; exact_mod_cast (by omega : i ≤ M)) hL
    have i1 := integrableOn_rpow_mul_of_sml b.dil (a := μ + i) (by positivity) l
    have i2 := integrableOn_rpow_mul_of_sml b (a := μ + i) (by positivity) l
    have := mom_comp_two_mul (a := μ + i) (g := fun τ => h τ - 1)
    rw [e, invertedMellinMoment]
    simp only [mul_add, mul_left_comm _ x, mul_left_comm _ (-(x * 2 ^ (μ + k)))]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      ← invertedMellinMoment.eq_1 _ fun τ => h (2 * τ) - 1, this, ← invertedMellinMoment.eq_1 _ fun τ => h τ - 1]
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | z
    · ring
    · simp [c i z]
theorem exp_neg_taylor_remainder_le (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |exp (-x) - ∑ k ∈ Finset.range (M + 1), (-x) ^ k / k.factorial| ≤ (M + 2) * x ^ (M + 1) := by
  rcases le_total x 1 with l | l
  · refine (exp_bound (by rwa [abs_neg, abs_of_nonneg hx]) M.succ_pos).trans ?_
    rw [abs_neg, abs_of_nonneg hx, mul_comm]
    refine mul_le_mul_of_nonneg_right (div_le_self (by positivity) ?_ |>.trans_eq (by push_cast; ring)) (by positivity)
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) M.succ_pos
  · have p : 1 ≤ x ^ (M + 1) := one_le_pow₀ l
    refine (abs_sub _ _).trans ((add_le_add (show _ ≤ x ^ (M + 1) from ?_) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ (x ^ (M + 1)) fun k hk => ?_))).trans_eq (by simp; ring))
    · rw [abs_of_pos (exp_pos _)]; exact (exp_le_one_iff.2 (by linarith)).trans p
    · rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hx, Nat.abs_cast]
      exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)).trans
        (pow_le_pow_right₀ l (Finset.mem_range.1 hk).le)
theorem kill (hμ : 0 < μ) (M : ℕ) : ∃ h ∈ HS, ∃ C, ∀ ε, 0 < ε → |GammaWeightedTransform μ h ε - GammaWeightedTransform μ 1 0| ≤ C * ε ^ (μ + (M + 1 : ℕ)) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (μ + (M + 1 : ℕ))
  obtain ⟨h, a, b, c⟩ := ex_kill hμ (M + 1) hL (M + 1) le_rfl
  obtain ⟨hc, D, hD⟩ := HS_bd a
  have ii : ∀ i ≤ M + 1, IntegrableOn (fun τ => τ ^ (μ + i - 1) * (h (2 * π / τ) - 1)) (Ioi 0) := fun i hi =>
    integrableOn_rpow_mul_of_sml b (by positivity) (lt_of_le_of_lt (by gcongr) hL)
  refine ⟨h, a, (M + 2) * (2 * π) ^ (M + 1) * ∫ τ in Ioi (0 : ℝ), |τ ^ (μ + (M + 1 : ℕ) - 1) * (h (2 * π / τ) - 1)|,
    fun ε e => ?_⟩
  have e1 : GammaWeightedTransform μ h ε - GammaWeightedTransform μ 1 0 = ε ^ μ * ∫ τ in Ioi (0 : ℝ), exp (-(2 * π * ε * τ)) * (τ ^ (μ - 1) * (h (2 * π / τ) - 1)) := by
    have := integral_comp_mul_left_Ioi (fun ρ => gam μ ρ * (h (2 * π * ε / ρ) - 1)) 0 e
    rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi
      (g := fun τ => ε ^ (μ - 1) * (exp (-(2 * π * ε * τ)) * (τ ^ (μ - 1) * (h (2 * π / τ) - 1)))) (fun τ t => by
        have t : 0 < τ := t
        simp only [gam, mul_rpow e.le t.le, show 2 * π * ε / (ε * τ) = 2 * π / τ by field_simp]; simp only [mul_assoc, mul_left_comm]),
      integral_const_mul, rpow_sub_one e.ne', smul_eq_mul, div_eq_mul_inv, mul_right_comm, mul_comm _ ε⁻¹] at this
    rw [mul_left_cancel₀ (inv_ne_zero e.ne') this, GammaWeightedTransform, GammaWeightedTransform, ← integral_sub (integrableOn_gam_mul hμ hc hD e.le) (by simpa [IntegrableOn] using gam_int hμ)]
    simp [mul_sub]
  have z : ∫ τ in Ioi (0 : ℝ), (∑ k ∈ Finset.range (M + 1), (-(2 * π * ε * τ)) ^ k / k.factorial) *
      (τ ^ (μ - 1) * (h (2 * π / τ) - 1)) = 0 ∧ IntegrableOn (fun τ => (∑ k ∈ Finset.range (M + 1),
        (-(2 * π * ε * τ)) ^ k / k.factorial) * (τ ^ (μ - 1) * (h (2 * π / τ) - 1))) (Ioi 0) := by
    have q : EqOn (fun τ => ∑ k ∈ Finset.range (M + 1), (-(2 * π * ε)) ^ k / k.factorial * (τ ^ (μ + k - 1) * (h (2 * π / τ) - 1)))
        (fun τ => (∑ k ∈ Finset.range (M + 1), (-(2 * π * ε * τ)) ^ k / k.factorial) * (τ ^ (μ - 1) * (h (2 * π / τ) - 1)))
        (Ioi 0) := fun τ t => by
      have t : 0 < τ := t
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_sub_right_comm, rpow_add_natCast t.ne', ← neg_mul, mul_pow]; ring
    have w := fun k (hk : k ∈ Finset.range (M + 1)) =>
      (ii k (Finset.mem_range.1 hk).le).const_mul ((-(2 * π * ε)) ^ k / k.factorial)
    refine ⟨?_, IntegrableOn.congr_fun (integrable_finsetSum _ w) q measurableSet_Ioi⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi q, integral_finsetSum _ w]
    exact Finset.sum_eq_zero fun k hk => by
      rw [integral_const_mul]; exact mul_eq_zero_of_right _ (c k (Finset.mem_range.1 hk))
  have i0 : IntegrableOn (fun τ => exp (-(2 * π * ε * τ)) * (τ ^ (μ - 1) * (h (2 * π / τ) - 1))) (Ioi 0) :=
    Integrable.bdd_mul (c := 1) (by simpa [IntegrableOn] using ii 0 (by omega)) (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun τ t => by
        have t : 0 < τ := t
        rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
  have i1 := integral_sub i0 z.2
  rw [z.1, sub_zero] at i1
  rw [e1, ← i1, abs_mul, abs_of_pos (rpow_pos_of_pos e _),
    rpow_add_natCast e.ne', mul_left_comm, mul_right_comm _ _ (ε ^ (M + 1)), ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le ((ii _ le_rfl).abs.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun τ t => ?_))) (rpow_pos_of_pos e _).le
  have t : 0 < τ := t
  rw [← sub_mul, norm_mul, add_sub_right_comm, rpow_add_natCast t.ne', mul_right_comm (τ ^ (μ - 1)), abs_mul _ (τ ^ (M + 1)),
    abs_of_pos (pow_pos t _)]
  refine (mul_le_mul_of_nonneg_right (exp_neg_taylor_remainder_le M (by positivity)) (norm_nonneg _)).trans_eq ?_
  rw [Real.norm_eq_abs]; ring
theorem scaledBesselK_eq_gammaWeightedTransform {y : ℝ} (hy : 0 < y) : ScaledBesselK μ y = (y ^ (-μ) * GammaWeightedTransform μ (fun τ => exp (-τ)) (y ^ 2) : ℝ) := by
  have := integral_comp_mul_left_Ioi (fun ρ => gam μ ρ * exp (-(2 * π * y ^ 2 / ρ))) 0 hy
  rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi
    (g := fun r => y ^ (μ - 1) * (exp (-(2 * π * y * (r + r⁻¹))) * r ^ (μ - 1))) (fun r t => by
      have t : 0 < r := t
      simp only [gam, mul_rpow hy.le t.le]
      rw [mul_right_comm, ← exp_add, show -(2 * π * (y * r)) + -(2 * π * y ^ 2 / (y * r)) = -(2 * π * y * (r + r⁻¹)) by
        field_simp; ring]; ring), integral_const_mul, rpow_sub_one hy.ne', smul_eq_mul, div_eq_mul_inv, mul_right_comm,
    mul_comm _ y⁻¹] at this
  rw [GammaWeightedTransform, ← mul_left_cancel₀ (inv_ne_zero hy.ne') this, rpow_neg hy.le, inv_mul_cancel_left₀ (rpow_pos_of_pos hy _).ne', ScaledBesselK,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun r t => ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt t)]; push_cast; rfl
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open MeasureTheory Set Filter Topology
open LanglandsTunnell.ArchBessel
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
theorem scaledBesselK_eq_besselKernel (μ : ℂ) (y : ℝ) : ScaledBesselK μ y = besselKernel μ (4 * Real.pi * y) := by
  rw [ScaledBesselK, besselKernel]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  show ((Real.exp _ : ℝ) : ℂ) * _ = ((Real.exp _ : ℝ) : ℂ) * _
  congr 3; ring
theorem contDiffOn_besselKernel (n : ℕ) : ∀ ν : ℂ, ContDiffOn ℝ n (fun x : ℝ => besselKernel ν x) (Ioi 0) := by
  induction n with
  | zero =>
    intro ν
    exact contDiffOn_zero.2 fun x hx => (hasDerivAt_besselKernel ν x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro ν
    have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => besselKernel ν x)
      (-(besselKernel (ν - 1) x + besselKernel (ν + 1) x) / 2) x := fun x hx => hasDerivAt_besselKernel ν x hx
    push_cast
    refine (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioi 0)).2 ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f := fun x : ℝ => -(besselKernel (ν - 1) x + besselKernel (ν + 1) x) / 2) ?_ fun x hx => ?_
    · exact (((ih _).add (ih _)).neg).div_const _
    · rw [derivWithin_of_isOpen isOpen_Ioi hx]; exact (hd x hx).deriv
theorem contDiffOn_KB (μ : ℂ) : ContDiffOn ℝ (⊤ : ℕ∞) (ScaledBesselK μ) (Ioi 0) := by
  have e : ScaledBesselK μ = (fun x : ℝ => besselKernel μ x) ∘ fun y : ℝ => 4 * Real.pi * y := funext fun y => scaledBesselK_eq_besselKernel μ y
  rw [e]
  refine contDiffOn_infty.2 fun n => (contDiffOn_besselKernel n μ).comp (contDiff_const.mul contDiff_id).contDiffOn fun y hy => ?_
  show (0 : ℝ) < 4 * Real.pi * y
  exact mul_pos (by positivity) (show (0 : ℝ) < y from hy)
theorem exists_KB_ne_zero (μ : ℂ) : ∃ y, 0 < y ∧ ScaledBesselK μ y ≠ 0 := by
  obtain ⟨x, hx, h⟩ := exists_besselKernel_ne_zero μ
  have p : (0 : ℝ) < 4 * Real.pi := by positivity
  refine ⟨x / (4 * Real.pi), div_pos hx p, ?_⟩
  rwa [scaledBesselK_eq_besselKernel, mul_div_cancel₀ _ p.ne']
theorem KB_neg_index (μ : ℂ) (y : ℝ) : ScaledBesselK (-μ) y = ScaledBesselK μ y := by
  have := integral_comp_rpow_Ioi (fun r : ℝ => (Real.exp (-(2 * Real.pi * y * (r + r⁻¹))) : ℂ) * (r : ℂ) ^ (-μ - 1))
    (p := -1) (by norm_num)
  rw [ScaledBesselK, ScaledBesselK, ← this]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have c : ((r : ℂ)) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : r ^ (-1 : ℝ) = r⁻¹ := Real.rpow_neg_one r
  have h2 : r ^ ((-1 : ℝ) - 1) = (r ^ 2)⁻¹ := by
    rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  simp only [h1, h2, inv_inv, abs_neg, abs_one, one_mul, Complex.real_smul]
  have h3 : ((r⁻¹ : ℝ) : ℂ) ^ (-μ - 1) = (r : ℂ) ^ (μ + 1) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne),
      ← Complex.cpow_neg]
    congr 1; ring
  have h4 : (r : ℂ) ^ (μ + 1) = (r : ℂ) ^ (μ - 1) * (r : ℂ) ^ 2 := by
    rw [show μ + 1 = (μ - 1) + (2 : ℕ) by push_cast; ring, Complex.cpow_add _ _ c, Complex.cpow_natCast]
  rw [h3, h4, add_comm r]
  push_cast
  field_simp
theorem norm_KB_le_integral (μ : ℂ) (y : ℝ) : ‖ScaledBesselK μ y‖ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y * (r + r⁻¹))) * r ^ (μ.re - 1) := by
  rw [ScaledBesselK]
  refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_)
  show ‖_‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp
theorem int_real (μ : ℂ) {y : ℝ} (hy : 0 < y) : IntegrableOn (fun r : ℝ => Real.exp (-(2 * Real.pi * y * (r + r⁻¹))) * r ^ (μ.re - 1)) (Ioi 0) := by
  have h := (integrableOn_exp_neg_mul_add_inv_mul_cpow μ (4 * Real.pi * y) (by positivity)).norm
  refine h.congr ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) => ?_)
  show ‖_‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp only [Complex.sub_re, Complex.one_re]
  congr 2; ring
theorem norm_KB_le_mul_rpow_neg (μ : ℂ) (N : ℕ) : ∃ C, ∀ y, 1 ≤ y → ‖ScaledBesselK μ y‖ ≤ C * y ^ (-(N : ℝ)) := by
  set M := ∫ r in Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * 1 * (r + r⁻¹))) * r ^ (μ.re - 1)
  refine ⟨Real.exp (4 * Real.pi) * N.factorial * M, fun y hy => ?_⟩
  have y0 : 0 < y := by linarith
  have c0 : ∀ r : ℝ, 0 < r → 2 ≤ r + r⁻¹ := fun r hr => by
    have := mul_nonneg (inv_pos.2 hr).le (sq_nonneg (r - 1))
    have e : r⁻¹ * (r - 1) ^ 2 = r - 2 + r⁻¹ := by field_simp; ring
    linarith
  have e1 : Real.exp (-(4 * Real.pi * (y - 1))) ≤ Real.exp (4 * Real.pi) * N.factorial * y ^ (-(N : ℝ)) := by
    have h1 : y ^ N / N.factorial ≤ Real.exp y := Real.pow_div_factorial_le_exp y y0.le N
    have h2 : Real.exp (-(4 * Real.pi * (y - 1))) ≤ Real.exp (4 * Real.pi) * Real.exp (-y) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [Real.pi_gt_three]
    have h3 : Real.exp (-y) ≤ N.factorial * y ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg y0.le, Real.rpow_natCast, Real.exp_neg, ← div_eq_mul_inv]
      have f0 : (0 : ℝ) < N.factorial := by positivity
      have p0 : 0 < y ^ N := by positivity
      rw [inv_le_comm₀ (Real.exp_pos y) (by positivity)]
      rw [inv_div]; exact h1
    calc _ ≤ _ := h2
      _ ≤ Real.exp (4 * Real.pi) * (N.factorial * y ^ (-(N : ℝ))) := by gcongr
      _ = _ := by ring
  have M0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) => by positivity
  calc ‖ScaledBesselK μ y‖ ≤ _ := norm_KB_le_integral μ y
    _ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-(4 * Real.pi * (y - 1))) * (Real.exp (-(2 * Real.pi * 1 * (r + r⁻¹))) * r ^ (μ.re - 1)) := by
        refine setIntegral_mono_on (int_real μ y0) ((int_real μ one_pos).const_mul _) measurableSet_Ioi fun r (hr : 0 < r) => ?_
        rw [← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
        have := c0 r hr
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hy)) (sub_nonneg.2 this)]
    _ = Real.exp (-(4 * Real.pi * (y - 1))) * M := integral_const_mul _ _
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right e1 M0
        calc _ ≤ _ := this
          _ = _ := by ring
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
theorem one_sub_exp_le {x : ℝ} (hx : 0 ≤ x) : 1 - Real.exp (-x) ≤ x := by
  have := Real.add_one_le_exp (-x); linarith
theorem KB_ofReal_eq_integral (μ : ℝ) (y : ℝ) : ScaledBesselK μ y = ((∫ r in Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y * (r + r⁻¹))) * r ^ (μ - 1) : ℝ) : ℂ) := by
  rw [ScaledBesselK, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hr.le]; push_cast; rfl
theorem sub_y (μ : ℝ) {y : ℝ} (hy : 0 < y) : ∫ r in Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y * (r + r⁻¹))) * r ^ (μ - 1) =
    y ^ (-μ) * ∫ s in Ioi (0 : ℝ), s ^ (μ - 1) * Real.exp (-(2 * Real.pi * (s + y ^ 2 / s))) := by
  have h := integral_comp_mul_left_Ioi (fun r : ℝ => Real.exp (-(2 * Real.pi * y * (r + r⁻¹))) * r ^ (μ - 1)) 0 (inv_pos.2 hy)
  rw [mul_zero, inv_inv, smul_eq_mul] at h
  have e : ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y * (y⁻¹ * x + (y⁻¹ * x)⁻¹))) * (y⁻¹ * x) ^ (μ - 1) =
      y ^ (1 - μ) * ∫ s in Ioi (0 : ℝ), s ^ (μ - 1) * Real.exp (-(2 * Real.pi * (s + y ^ 2 / s))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    rw [Real.mul_rpow (inv_pos.2 hy).le hs.le, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_sub]
    have t1 : y * (y⁻¹ * s + (y⁻¹ * s)⁻¹) = s + y ^ 2 / s := by field_simp
    have t2 : 2 * Real.pi * y * (y⁻¹ * s + (y⁻¹ * s)⁻¹) = 2 * Real.pi * (s + y ^ 2 / s) := by rw [mul_assoc (2 * Real.pi) y, t1]
    rw [t2]; ring
  rw [e] at h
  have : y ^ (-μ) = y⁻¹ * y ^ (1 - μ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy]; ring_nf
  rw [this, mul_assoc y⁻¹ (y ^ (1 - μ)), h, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]
theorem scaledBesselK_asymptotic_at_zero (μ : ℝ) (h0 : 0 < μ) (h1 : μ < 1) : ∃ (a : ℂ) (C : ℝ), a ≠ 0 ∧
    ∀ y, 0 < y → y ≤ 1 → ‖ScaledBesselK μ y - a * (y : ℂ) ^ (-(μ : ℂ))‖ ≤ C * y ^ μ := by
  have p2 : (0 : ℝ) < 2 * Real.pi := by positivity
  set A := ∫ s in Ioi (0 : ℝ), s ^ (μ - 1) * Real.exp (-(2 * Real.pi * s)) with hA
  have Aeq : A = (1 / (2 * Real.pi)) ^ μ * Real.Gamma μ := Real.integral_rpow_mul_exp_neg_mul_Ioi h0 p2
  have iA : IntegrableOn (fun s : ℝ => s ^ (μ - 1) * Real.exp (-(2 * Real.pi * s))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := μ - 1) (p := 1) (b := 2 * Real.pi) (by linarith) one_pos p2
    refine this.congr_fun (fun s (hs : 0 < s) => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  refine ⟨(A : ℂ), 1 / μ + 2 * Real.pi / (1 - μ), ?_, fun y hy hy1 => ?_⟩
  · rw [Aeq]; exact_mod_cast (mul_pos (by positivity) (Real.Gamma_pos_of_pos h0)).ne'
  set gJ : ℝ → ℝ := fun s => s ^ (μ - 1) * Real.exp (-(2 * Real.pi * (s + y ^ 2 / s)))
  have gJ0 : ∀ s, 0 < s → 0 ≤ gJ s := fun s hs => by positivity
  have gJle : ∀ s, 0 < s → gJ s ≤ s ^ (μ - 1) * Real.exp (-(2 * Real.pi * s)) := fun s hs => by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : 0 ≤ y ^ 2 / s := by positivity
    nlinarith
  have iJ : IntegrableOn gJ (Ioi 0) := by
    refine iA.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) => ?_)
    · refine ContinuousOn.aestronglyMeasurable (fun s (hs : 0 < s) => ?_) measurableSet_Ioi
      refine ContinuousAt.continuousWithinAt ?_
      have : s ≠ 0 := hs.ne'
      show ContinuousAt (fun s : ℝ => s ^ (μ - 1) * Real.exp (-(2 * Real.pi * (s + y ^ 2 / s)))) s
      exact (Real.continuousAt_rpow_const s (μ - 1) (Or.inl this)).mul (by fun_prop (disch := assumption))
    · rw [Real.norm_eq_abs, abs_of_nonneg (gJ0 s hs)]; exact gJle s hs
  set D : ℝ → ℝ := fun s => s ^ (μ - 1) * Real.exp (-(2 * Real.pi * s)) - gJ s
  have iD : IntegrableOn D (Ioi 0) := iA.sub iJ
  have D0 : ∀ s, 0 < s → 0 ≤ D s := fun s hs => sub_nonneg.2 (gJle s hs)
  have D1 : ∀ s, 0 < s → D s ≤ s ^ (μ - 1) := fun s hs => by
    have := gJ0 s hs
    have : s ^ (μ - 1) * Real.exp (-(2 * Real.pi * s)) ≤ s ^ (μ - 1) := by
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_); nlinarith
    simp only [D]; linarith
  have D2 : ∀ s, 0 < s → D s ≤ 2 * Real.pi * y ^ 2 * s ^ (μ - 2) := fun s hs => by
    have e : D s = s ^ (μ - 1) * Real.exp (-(2 * Real.pi * s)) * (1 - Real.exp (-(2 * Real.pi * y ^ 2 / s))) := by
      have e2 : Real.exp (-(2 * Real.pi * (s + y ^ 2 / s))) = Real.exp (-(2 * Real.pi * s)) * Real.exp (-(2 * Real.pi * y ^ 2 / s)) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [D, gJ]; rw [e2]; ring
    rw [e]
    have b1 := one_sub_exp_le (x := 2 * Real.pi * y ^ 2 / s) (by positivity)
    have b2 : s ^ (μ - 1) * Real.exp (-(2 * Real.pi * s)) ≤ s ^ (μ - 1) := by
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_); nlinarith
    have b3 : 0 ≤ 1 - Real.exp (-(2 * Real.pi * y ^ 2 / s)) := by
      rw [sub_nonneg]; exact Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
    calc _ ≤ s ^ (μ - 1) * (2 * Real.pi * y ^ 2 / s) := mul_le_mul b2 b1 b3 (by positivity)
      _ = _ := by
        rw [show μ - 2 = (μ - 1) - 1 by ring, Real.rpow_sub_one hs.ne' (μ - 1)]; ring
  have y2 : 0 < y ^ 2 := by positivity
  have hsplit : ∫ s in Ioi (0 : ℝ), D s = (∫ s in Ioc 0 (y ^ 2), D s) + ∫ s in Ioi (y ^ 2), D s := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi (iD.mono_set Ioc_subset_Ioi_self)
      (iD.mono_set (Ioi_subset_Ioi y2.le)), Ioc_union_Ioi_eq_Ioi y2.le]
  have i1 : ∫ s in Ioc 0 (y ^ 2), D s ≤ (y ^ 2) ^ μ / μ := by
    have ii : IntegrableOn (fun s : ℝ => s ^ (μ - 1)) (Ioc 0 (y ^ 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le y2.le).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    calc _ ≤ ∫ s in Ioc 0 (y ^ 2), s ^ (μ - 1) :=
          setIntegral_mono_on (iD.mono_set Ioc_subset_Ioi_self) ii measurableSet_Ioc fun s hs => D1 s hs.1
      _ = (y ^ 2) ^ μ / μ := by
        rw [← intervalIntegral.integral_of_le y2.le, integral_rpow (Or.inl (by linarith))]
        rw [sub_add_cancel, Real.zero_rpow h0.ne', sub_zero]
  have i2 : ∫ s in Ioi (y ^ 2), D s ≤ 2 * Real.pi * y ^ 2 * ((y ^ 2) ^ (μ - 1) / (1 - μ)) := by
    have ii : IntegrableOn (fun s : ℝ => s ^ (μ - 2)) (Ioi (y ^ 2)) := integrableOn_Ioi_rpow_of_lt (by linarith) y2
    calc _ ≤ ∫ s in Ioi (y ^ 2), 2 * Real.pi * y ^ 2 * s ^ (μ - 2) :=
          setIntegral_mono_on (iD.mono_set (Ioi_subset_Ioi y2.le)) (ii.const_mul _) measurableSet_Ioi
            fun s (hs : y ^ 2 < s) => D2 s (y2.trans hs)
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) y2]
        rw [show μ - 2 + 1 = μ - 1 by ring, neg_div, ← div_neg, neg_sub]
  have JA : (∫ s in Ioi (0 : ℝ), gJ s) = A - ∫ s in Ioi (0 : ℝ), D s := by
    rw [integral_sub iA iJ]; ring
  have DI0 : 0 ≤ ∫ s in Ioi (0 : ℝ), D s := setIntegral_nonneg measurableSet_Ioi fun s hs => D0 s hs
  have yp : (y ^ 2) ^ μ = y ^ μ * y ^ μ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]; ring_nf
  have yq : y ^ 2 * (y ^ 2) ^ (μ - 1) = (y ^ 2) ^ μ := by
    rw [Real.rpow_sub_one y2.ne']; field_simp
  rw [KB_ofReal_eq_integral, sub_y μ hy, show -(μ : ℂ) = ((-μ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hy.le,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  show |y ^ (-μ) * (∫ s in Ioi (0 : ℝ), gJ s) - A * y ^ (-μ)| ≤ _
  have : y ^ (-μ) * (∫ s in Ioi (0 : ℝ), gJ s) - A * y ^ (-μ) = -(y ^ (-μ) * ∫ s in Ioi (0 : ℝ), D s) := by
    rw [JA]; ring
  rw [this, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) DI0)]
  have ym : y ^ (-μ) * y ^ μ = 1 := by rw [← Real.rpow_add hy]; simp
  calc _ ≤ y ^ (-μ) * ((y ^ 2) ^ μ / μ + 2 * Real.pi * y ^ 2 * ((y ^ 2) ^ (μ - 1) / (1 - μ))) := by
        rw [hsplit]; gcongr
    _ = (1 / μ + 2 * Real.pi / (1 - μ)) * (y ^ (-μ) * y ^ μ) * y ^ μ := by
        rw [show 2 * Real.pi * y ^ 2 * ((y ^ 2) ^ (μ - 1) / (1 - μ)) = 2 * Real.pi * (y ^ 2 * (y ^ 2) ^ (μ - 1)) / (1 - μ) by ring,
          yq, yp]; ring
    _ = _ := by rw [ym, mul_one]
theorem besAs : BesselFunctionProperties := ⟨fun μ y _ => KB_neg_index μ y, contDiffOn_KB, exists_KB_ne_zero, norm_KB_le_mul_rpow_neg, scaledBesselK_asymptotic_at_zero⟩
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer AutomorphicRepresentationsGL
def dgU {𝕜 : Type} [Field 𝕜] (a : Fin 2 → 𝕜) (h : ∀ i, a i ≠ 0) : GL (Fin 2) 𝕜 :=
  ⟨diagonal a, diagonal a⁻¹, by rw [diagonal_mul_diagonal]; simp [h, ← diagonal_one], by
    rw [diagonal_mul_diagonal]; simp [h, ← diagonal_one]⟩
theorem iwasawa_decomposition_fin_two {𝕜 : Type} [RCLike 𝕜] (g : GL (Fin 2) 𝕜) : ∃ u t k : GL (Fin 2) 𝕜, UniT u ∧
    (∃ y : Fin 2 → ℝ, (∀ i, 0 < y i) ∧ t.val = diagonal fun i => (y i : 𝕜)) ∧ k ∈ UnitaryMaximalCompact 𝕜 (Fin 2) ∧ g = u * t * k := by
  obtain ⟨k₀, hk, hb⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_exists_unitary_mul_upperTriangular g
  set b := g * k₀ with hbdef
  have d0 : ∀ i, b.val i i ≠ 0 := fun i e => by
    have := (Matrix.isUnit_iff_isUnit_det _).1 b.isUnit
    rw [Matrix.det_of_upperTriangular hb] at this
    exact (isUnit_iff_ne_zero.1 this) (Finset.prod_eq_zero (Finset.mem_univ i) e)
  have n0 : ∀ i, (‖b.val i i‖ : ℝ) ≠ 0 := fun i => norm_ne_zero_iff.2 (d0 i)
  set y : Fin 2 → ℝ := fun i => ‖b.val i i‖
  set t := dgU (fun i => (y i : 𝕜)) fun i => by simpa [y] using n0 i
  set d := dgU (fun i => b.val i i / (y i : 𝕜)) fun i => div_ne_zero (d0 i) (by simpa [y] using n0 i)
  set u := b * (t * d)⁻¹
  have td : (t * d).val = diagonal fun i => b.val i i := by
    simp only [t, d, dgU, Units.val_mul, diagonal_mul_diagonal]
    congr 1; funext i; field_simp [show (y i : 𝕜) ≠ 0 by simpa [y] using n0 i]
  have dk : d * k₀⁻¹ ∈ UnitaryMaximalCompact 𝕜 (Fin 2) := by
    refine mul_mem (Subgroup.subset_closure ?_) (inv_mem (Subgroup.subset_closure ?_))
    · show (diagonal fun i => b.val i i / (y i : 𝕜))ᴴ * diagonal (fun i => b.val i i / (y i : 𝕜)) = 1
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i
      simp only [Pi.star_apply, y]
      rw [star_div₀, RCLike.star_def, RCLike.conj_ofReal, div_mul_div_comm, RCLike.conj_mul, sq]
      exact div_self (mul_ne_zero (by simpa using n0 i) (by simpa using n0 i))
    · show k₀.valᴴ * k₀.val = 1
      exact mul_eq_one_comm.1 hk
  refine ⟨u, t, d * k₀⁻¹, fun i j hij => ?_, ⟨y, fun i => (norm_pos_iff.2 (d0 i)), rfl⟩, dk, ?_⟩
  · have : u.val = b.val * diagonal (fun i => (b.val i i)⁻¹) := by
      have e : ((t * d)⁻¹ : GL (Fin 2) 𝕜).val = diagonal fun i => (b.val i i)⁻¹ := by
        rw [Matrix.coe_units_inv, td]
        exact Matrix.inv_eq_right_inv (by rw [diagonal_mul_diagonal]; simp [d0, ← diagonal_one])
      rw [Units.val_mul, e]
    rw [this, mul_diagonal]
    rcases lt_or_eq_of_le hij with h | rfl
    · simp [hb h, (ne_of_lt h).symm, one_apply]
    · simp [d0]
  · simp only [u, hbdef]; group
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
variable {K : Type} [Field K] [NumberField K]
theorem iwasawa_archimedean_glTwo (g : ArchimedeanGL₃ K 2) : ∃ (u t k : ArchimedeanGL₃ K 2) (x : RP K → Fin 2 → ℝ) (y : CP K → Fin 2 → ℝ), IsArchimedeanUnitriangular u ∧
    (∀ v i, 0 < x v i) ∧ (∀ v i, 0 < y v i) ∧ (∀ v, (t.1 v).val = diagonal (x v)) ∧
    (∀ v, (t.2 v).val = diagonal fun i => (y v i : ℂ)) ∧ (∀ v, k.1 v ∈ UnitaryMaximalCompact ℝ (Fin 2)) ∧ (∀ v, k.2 v ∈ UnitaryMaximalCompact ℂ (Fin 2)) ∧
    g = u * t * k := by
  choose u1 t1 k1 a1 b1 c1 d1 using fun v => iwasawa_decomposition_fin_two (g.1 v)
  choose u2 t2 k2 a2 b2 c2 d2 using fun v => iwasawa_decomposition_fin_two (g.2 v)
  choose x hx ex using b1
  choose y hy ey using b2
  refine ⟨(u1, u2), (t1, t2), (k1, k2), x, y, ⟨a1, a2⟩, hx, hy, fun v => ?_, ey, c1, c2, Prod.ext (funext d1) (funext d2)⟩
  rw [ex v]; congr 1
theorem genericCharacter_mul {u u' : ArchimedeanGL₃ K 2} (h : IsArchimedeanUnitriangular u) (h' : IsArchimedeanUnitriangular u') : genericUnipotentCharacter (u * u') = genericUnipotentCharacter u * genericUnipotentCharacter u' := by
  simp only [genericUnipotentCharacter]
  rw [← Circle.coe_mul, ← Circle.exp_add]
  congr 2
  simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, superdiagonalSum_mul (h.1 _) (h'.1 _), superdiagonalSum_mul (h.2 _) (h'.2 _),
    Finset.sum_add_distrib, Complex.add_re, mul_add]
  ring
theorem unipotentCharacter_mul₄ (b : Bool) {u u' : ArchimedeanGL₃ K 2} (h : IsArchimedeanUnitriangular u) (h' : IsArchimedeanUnitriangular u') : cb b (u * u') = cb b u * cb b u' := by
  cases b <;> simp [cb, genericCharacter_mul h h']
theorem unipotent_mul_mem {u u' : ArchimedeanGL₃ K 2} (h : IsArchimedeanUnitriangular u) (h' : IsArchimedeanUnitriangular u') : IsArchimedeanUnitriangular (u * u') :=
  ⟨fun w => (h.1 w).mul (h'.1 w), fun w => (h.2 w).mul (h'.2 w)⟩
def archimedeanProductFunction (e : ℕ) (u₁ u₂ : ℂ) (k : ArchimedeanGL₃ K 2) (x : RP K → Fin 2 → ℝ) (y : CP K → Fin 2 → ℝ) : ℂ :=
  (∏ v, (((k.1 v).val.det : ℝ) : ℂ) ^ e * ((x v 0 / x v 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
    ((x v 0 * x v 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) * ScaledBesselK ((u₁ - u₂) / 2) (x v 0 / x v 1 / 2)) *
  ∏ v, ((y v 0 / y v 1 : ℝ) : ℂ) * ((y v 0 * y v 1 : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (y v 0 / y v 1)
theorem archWhittaker_unipotent_mul {e u₁ u₂} {w : ArchimedeanGL₃ K 2 → ℂ} (h : IsArchWhittakerOfType e u₁ u₂ w) {u : ArchimedeanGL₃ K 2} (hu : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K 2) :
    w (u * g) = cb false u * w g := by
  obtain ⟨u', t, k, x, y, a, b, c, d, f, i, j, rfl⟩ := iwasawa_archimedean_glTwo g
  rw [← mul_assoc, ← mul_assoc, h.2 _ t k x y (unipotent_mul_mem hu a) b c d f i j, h.2 _ t k x y a b c d f i j,
    unipotentCharacter_mul₄ false hu a]; ring
theorem isArchWhittakerOfType_unique {e u₁ u₂} {w w' : ArchimedeanGL₃ K 2 → ℂ} (h : IsArchWhittakerOfType e u₁ u₂ w) (h' : IsArchWhittakerOfType e u₁ u₂ w') : w = w' := by
  funext g
  obtain ⟨u, t, k, x, y, a, b, c, d, f, i, j, rfl⟩ := iwasawa_archimedean_glTwo g
  rw [h.2 _ t k x y a b c d f i j, h'.2 _ t k x y a b c d f i j]
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
variable {K : Type} [Field K] [NumberField K]
theorem map_antidiagonal_val {A : Type} [CommRing A] [Nontrivial A] (f : K →+* A) :
    (GeneralLinearGroup.map f (SymplecticTransfer.Jn 2 K)).val = !![0, 1; 1, 0] := by
  refine Matrix.ext fun i j => ?_
  simp only [GeneralLinearGroup.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Jn_val]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev]
theorem antidiagonal_real_place (v : RP K) : ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1.1 v).val = !![0, 1; 1, 0] := map_antidiagonal_val _
theorem antidiagonal_complex_place (v : CP K) : ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1.2 v).val = !![0, 1; 1, 0] := map_antidiagonal_val _
theorem weylElement_mul_scalar_mem_unitary {𝕜 : Type} [RCLike 𝕜] {k : GL (Fin 2) 𝕜} (h : k.val = !![0, 1; 1, 0]) (c : 𝕜) (hc : star c * c = 1) :
    k * GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c (by rintro rfl; simp at hc)) ∈ UnitaryMaximalCompact 𝕜 (Fin 2) := by
  refine Subgroup.subset_closure ?_
  show ((k * _ : GL (Fin 2) 𝕜).val)ᴴ * (k * _ : GL (Fin 2) 𝕜).val = 1
  rw [Units.val_mul, h]; refine Matrix.ext fun i j => ?_
  have hc' : (starRingEnd 𝕜) c * c = 1 := hc
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc', GeneralLinearGroup.scalar, Matrix.scalar_apply]
theorem J_KU' {𝕜 : Type} [RCLike 𝕜] {k : GL (Fin 2) 𝕜} (h : k.val = !![0, 1; 1, 0]) : k ∈ UnitaryMaximalCompact 𝕜 (Fin 2) := by
  refine Subgroup.subset_closure ?_
  show (k.val)ᴴ * k.val = 1
  rw [h]; refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem sc_val {𝕜 : Type} [Field 𝕜] {A : Type} [CommRing A] (f : 𝕜 →+* A) :
    (GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin 2) (-1))).val = !![-1, 0; 0, -1] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.scalar, Matrix.scalar_apply]
theorem archWhittaker_ne_zero_and_neg_one_invariant {e u₁ u₂} {w : ArchimedeanGL₃ K 2 → ℂ} (h : IsArchWhittakerOfType e u₁ u₂ w) : ∃ x0 : ArchimedeanGL₃ K 2,
    w ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1 * x0) ≠ 0 ∧
      w ((rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin 2) (-1))).1 * ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1 * x0)) = w ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1 * x0) := by
  obtain ⟨-, -, kne, -, -⟩ := RankinSelbergTheory.RankinSelbergArchimedeanGL2.besAs
  choose a a0 ha using fun _ : RP K => kne ((u₁ - u₂) / 2)
  choose b b0 hb using fun _ : CP K => kne (u₁ - u₂)
  have a2 : ∀ v, 0 < 2 * a v := fun v => by linarith [a0 v]
  let x0 : ArchimedeanGL₃ K 2 := (fun v => dgU ![1, 2 * a v] (fun i => by fin_cases i <;> simp [(a2 v).ne']),
    fun v => dgU ![1, (b v : ℂ)] (fun i => by fin_cases i <;> simp [(b0 v).ne']))
  let t₁ : ArchimedeanGL₃ K 2 := (fun v => dgU ![2 * a v, 1] (fun i => by fin_cases i <;> simp [(a2 v).ne']),
    fun v => dgU ![(b v : ℂ), 1] (fun i => by fin_cases i <;> simp [(b0 v).ne']))
  set J := (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1
  have hJ1 : ∀ v, (J.1 v).val = !![0, 1; 1, 0] := antidiagonal_real_place
  have hJ2 : ∀ v, (J.2 v).val = !![0, 1; 1, 0] := antidiagonal_complex_place
  have e1 : J * x0 = 1 * t₁ * J := Prod.ext (funext fun v => Units.ext (by
      simp only [Prod.fst_mul, Pi.mul_apply, Units.val_mul, one_mul, Prod.fst_one, Pi.one_apply]
      rw [hJ1]; refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [x0, t₁, dgU, Matrix.mul_apply, Fin.sum_univ_two]))
    (funext fun v => Units.ext (by
      simp only [Prod.snd_mul, Pi.mul_apply, Units.val_mul, one_mul, Prod.snd_one, Pi.one_apply]
      rw [hJ2]; refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [x0, t₁, dgU, Matrix.mul_apply, Fin.sum_univ_two]))
  set Z := (rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin 2) (-1))).1
  have hZ1 : ∀ v, (Z.1 v).val = !![-1, 0; 0, -1] := fun v => sc_val _
  have hZ2 : ∀ v, (Z.2 v).val = !![-1, 0; 0, -1] := fun v => sc_val _
  have e2 : Z * (J * x0) = 1 * t₁ * (J * Z) := by
    rw [e1]
    refine Prod.ext (funext fun v => Units.ext ?_) (funext fun v => Units.ext ?_)
    · simp only [Prod.fst_mul, Pi.mul_apply, Units.val_mul, one_mul, Prod.fst_one, Pi.one_apply]
      rw [hZ1, hJ1]; refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [t₁, dgU, Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Prod.snd_mul, Pi.mul_apply, Units.val_mul, one_mul, Prod.snd_one, Pi.one_apply]
      rw [hZ2, hJ2]; refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [t₁, dgU, Matrix.mul_apply, Fin.sum_univ_two]
  have hJZ1 : ∀ v, ((J * Z).1 v).val = !![0, -1; -1, 0] := fun v => by
    simp only [Prod.fst_mul, Pi.mul_apply, Units.val_mul]; rw [hJ1, hZ1]
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hJZ2 : ∀ v, ((J * Z).2 v).val = !![0, -1; -1, 0] := fun v => by
    simp only [Prod.snd_mul, Pi.mul_apply, Units.val_mul]; rw [hJ2, hZ2]
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have ku : ∀ {𝕜 : Type} [RCLike 𝕜] {k : GL (Fin 2) 𝕜}, k.val = !![0, -1; -1, 0] → k ∈ UnitaryMaximalCompact 𝕜 (Fin 2) := fun {𝕜} _ {k} h' => by
    refine Subgroup.subset_closure ?_
    show (k.val)ᴴ * k.val = 1
    rw [h']; refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have n1 : IsArchimedeanUnitriangular (1 : ArchimedeanGL₃ K 2) := ⟨fun w i j _ => rfl, fun w i j _ => rfl⟩
  let x : RP K → Fin 2 → ℝ := fun v => ![2 * a v, 1]
  let y : CP K → Fin 2 → ℝ := fun v => ![b v, 1]
  have hx : ∀ v i, 0 < x v i := fun v i => by fin_cases i <;> simp [x, a2 v]
  have hy : ∀ v i, 0 < y v i := fun v i => by fin_cases i <;> simp [y, b0 v]
  have t1 : ∀ v, (t₁.1 v).val = diagonal (x v) := fun v => rfl
  have t2 : ∀ v, (t₁.2 v).val = diagonal fun i => (y v i : ℂ) := fun v => by
    show diagonal _ = _; congr 1; funext i; fin_cases i <;> simp [y]
  have c1 : cb false (1 : ArchimedeanGL₃ K 2) = 1 := by simp [cb, genericUnipotentCharacter, supA]
  have d1 : ∀ v, (((J.1 v).val.det : ℝ) : ℂ) = -1 := fun v => by rw [hJ1]; simp [det_fin_two]
  have d2 : ∀ v, ((((J * Z).1 v).val.det : ℝ) : ℂ) = -1 := fun v => by rw [hJZ1]; simp [det_fin_two]
  have w1 := h.2 1 t₁ J x y n1 hx hy t1 t2 (fun v => J_KU' (hJ1 v)) (fun v => J_KU' (hJ2 v))
  have w2 := h.2 1 t₁ (J * Z) x y n1 hx hy t1 t2 (fun v => ku (hJZ1 v)) (fun v => ku (hJZ2 v))
  refine ⟨x0, ?_, ?_⟩
  · rw [e1, w1, c1, one_mul]
    simp only [d1]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => ?_) (Finset.prod_ne_zero_iff.2 fun v _ => ?_)
    · have : x v 0 / x v 1 / 2 = a v := by simp [x]
      rw [this]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_) (ha v)
      · simp [x, Complex.cpow_eq_zero_iff, (a0 v).ne']
      · simp [x, Complex.cpow_eq_zero_iff, (a0 v).ne']
    · have : y v 0 / y v 1 = b v := by simp [y]
      rw [this]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (hb v)
      · simp [(b0 v).ne']
      · simp [y, Complex.cpow_eq_zero_iff, (b0 v).ne']
  · rw [e2, e1, w1, w2]
    simp only [d1, d2]
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open MeasureTheory Set Filter Topology
open LanglandsTunnell.ArchBessel
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open RankinSelbergTheory.RankinSelbergArchimedeanGL2 (scaledBesselK_eq_besselKernel exists_KB_ne_zero norm_KB_le_mul_rpow_neg)
theorem two_der {g g1 g2 : ℝ → ℂ} (h1 : ∀ y, 0 < y → HasDerivAt g (g1 y) y) (h2 : ∀ y, 0 < y → HasDerivAt g1 (g2 y) y) :
    DifferentiableOn ℝ g (Ioi 0) ∧ DifferentiableOn ℝ (deriv g) (Ioi 0) ∧ ∀ y, 0 < y → deriv (deriv g) y = g2 y := by
  have e : ∀ y, 0 < y → deriv g =ᶠ[𝓝 y] g1 := fun y hy => (lt_mem_nhds hy).mono fun x hx => (h1 x hx).deriv
  have d : ∀ y, 0 < y → HasDerivAt (deriv g) (g2 y) y := fun y hy => (h2 y hy).congr_of_eventuallyEq (e y hy)
  exact ⟨fun y hy => (h1 y hy).differentiableAt.differentiableWithinAt, fun y hy => (d y hy).differentiableAt.differentiableWithinAt,
    fun y hy => (d y hy).deriv⟩
def gR (ν : ℂ) (y : ℝ) : ℂ := (Real.sqrt y : ℂ) * ScaledBesselK ν (y / 2)
theorem realWhittakerRadial_eq_besselKernel (ν : ℂ) (y : ℝ) : gR ν y = (Real.sqrt y : ℂ) * besselKernel ν (2 * Real.pi * y) := by
  rw [gR, scaledBesselK_eq_besselKernel]; congr 2; ring
theorem gR_second_order_differential_equation (ν : ℂ) : DifferentiableOn ℝ (gR ν) (Ioi 0) ∧ DifferentiableOn ℝ (deriv (gR ν)) (Ioi 0) ∧
    ∀ y : ℝ, 0 < y → (y : ℂ) ^ 2 * deriv (deriv (gR ν)) y + (1 / 4 - ν ^ 2 + 2 * (Real.pi : ℂ) * ((0 : ℝ) : ℂ) * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * gR ν y = 0 := by
  set b : ℝ → ℂ := fun x => besselKernel ν x with hb
  set B1 : ℝ → ℂ := deriv b with hB1
  set B2 : ℝ → ℂ := fun x => (1 + ν ^ 2 / (x : ℂ) ^ 2) * b x - B1 x / (x : ℂ) with hB2
  have db : ∀ x : ℝ, 0 < x → HasDerivAt b (B1 x) x := fun x hx => by
    have := (hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel ν x hx).1
    rw [hB1, this.deriv]; exact this
  have dB : ∀ x : ℝ, 0 < x → HasDerivAt B1 (B2 x) x := fun x hx =>
    (hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel ν x hx).2
  have π0 := Real.pi_pos
  have lin : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) y := fun y => by
    simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
  have cb : ∀ {h h' : ℝ → ℂ} (y : ℝ), 0 < y → (∀ x : ℝ, 0 < x → HasDerivAt h (h' x) x) →
      HasDerivAt (fun y : ℝ => h (2 * Real.pi * y)) ((2 * Real.pi : ℂ) * h' (2 * Real.pi * y)) y := fun {h h'} y hy d => by
    have := (d (2 * Real.pi * y) (by positivity)).scomp y (lin y)
    exact this.congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
  set r : ℝ → ℂ := fun y => (Real.sqrt y : ℂ)
  set r1 : ℝ → ℂ := fun y => 1 / (2 * r y)
  set r2 : ℝ → ℂ := fun y => -1 / (4 * (y : ℂ) * r y)
  have r0 : ∀ y : ℝ, 0 < y → r y ≠ 0 := fun y hy => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hy).ne'
  have rs : ∀ y : ℝ, 0 < y → r y ^ 2 = y := fun y hy => by
    simp only [r]; rw [← Complex.ofReal_pow, Real.sq_sqrt hy.le]
  have dr : ∀ y : ℝ, 0 < y → HasDerivAt r (r1 y) y := fun y hy => by
    have := (Real.hasDerivAt_sqrt hy.ne').ofReal_comp
    exact this.congr_deriv (by simp only [r1, r]; push_cast; ring)
  have dr1 : ∀ y : ℝ, 0 < y → HasDerivAt r1 (r2 y) y := fun y hy => by
    have := (((dr y hy).const_mul 2).inv (mul_ne_zero two_ne_zero (r0 y hy)))
    refine (this.congr_of_eventuallyEq (.of_forall fun y => by simp [r1])).congr_deriv ?_
    have := r0 y hy; have hs := rs y hy
    have y0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    simp only [r1, r2]
    rw [← hs]; field_simp; ring
  set g1 : ℝ → ℂ := fun y => r1 y * b (2 * Real.pi * y) + r y * ((2 * Real.pi : ℂ) * B1 (2 * Real.pi * y))
  set g2 : ℝ → ℂ := fun y => r2 y * b (2 * Real.pi * y) + r1 y * ((2 * Real.pi : ℂ) * B1 (2 * Real.pi * y)) +
    (r1 y * ((2 * Real.pi : ℂ) * B1 (2 * Real.pi * y)) + r y * ((2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ) * B2 (2 * Real.pi * y))))
  have eg : gR ν = fun y => r y * b (2 * Real.pi * y) := funext fun y => realWhittakerRadial_eq_besselKernel ν y
  have d1 : ∀ y, 0 < y → HasDerivAt (gR ν) (g1 y) y := fun y hy => by
    rw [eg]; exact (dr y hy).mul (cb y hy db)
  have d2 : ∀ y, 0 < y → HasDerivAt g1 (g2 y) y := fun y hy =>
    ((dr1 y hy).mul (cb y hy db)).add ((dr y hy).mul ((cb y hy dB).const_mul _))
  obtain ⟨a1, a2, a3⟩ := two_der d1 d2
  refine ⟨a1, a2, fun y hy => ?_⟩
  rw [a3 y hy, congrFun eg y]
  have := r0 y hy; have hs := rs y hy
  have y0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have p0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 π0.ne'
  simp only [g2, r1, r2, hB2]
  push_cast
  rw [← hs]
  field_simp
  ring
theorem continuousOn_realWhittakerRadial (ν : ℂ) : ContinuousOn (gR ν) (Icc 1 2) :=
  (gR_second_order_differential_equation ν).1.continuousOn.mono fun y hy => lt_of_lt_of_le one_pos hy.1
theorem realWhittakerRadial_polynomial_bound (ν : ℂ) : ∃ C N : ℝ, ∀ y : ℝ, 1 ≤ y → ‖gR ν y‖ ≤ C * y ^ N := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_realWhittakerRadial ν)
  obtain ⟨C, hC⟩ := norm_KB_le_mul_rpow_neg ν 1
  refine ⟨max M |C|, 1, fun y hy => ?_⟩
  rw [Real.rpow_one]
  have y0 : 0 < y := lt_of_lt_of_le one_pos hy
  by_cases h2 : y ≤ 2
  · exact (hM y ⟨hy, h2⟩).trans (le_trans (le_max_left M |C|) (le_mul_of_one_le_right (le_trans (abs_nonneg _) (le_max_right _ _)) hy))
  · replace h2 := not_le.1 h2
    have b := hC (y / 2) (by linarith)
    have s1 : Real.sqrt y ≤ y := by
      rw [Real.sqrt_le_left y0.le]; nlinarith
    have i1 : (y / 2) ^ (-((1 : ℕ) : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have i0 : 0 ≤ (y / 2) ^ (-((1 : ℕ) : ℝ)) := by positivity
    rw [gR, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    calc ‖ScaledBesselK ν (y / 2)‖ * Real.sqrt y ≤ |C| * y := by
          refine mul_le_mul (b.trans ?_) s1 (Real.sqrt_nonneg _) (abs_nonneg _)
          exact (mul_le_mul_of_nonneg_right (le_abs_self C) i0).trans (mul_le_of_le_one_right (abs_nonneg _) i1)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) y0.le
theorem exists_realWhittakerRadial_ne_zero (ν : ℂ) : ∃ y, 0 < y ∧ gR ν y ≠ 0 := by
  obtain ⟨y, hy, h⟩ := exists_KB_ne_zero ν
  refine ⟨2 * y, by positivity, ?_⟩
  rw [gR, mul_div_cancel_left₀ _ two_ne_zero]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') h
theorem slot_fin {ν : ℂ} {f f1 f2 : ℝ → ℂ} (h1 : ∀ τ, HasDerivAt f (f1 τ) τ) (h2 : ∀ τ, HasDerivAt f1 (f2 τ) τ)
    (hode : ∀ τ, 2 * f2 τ - 2 * f1 τ - 2 * ((2 * Real.pi * Real.exp τ : ℝ) : ℂ) ^ 2 * f τ = (2 * ν ^ 2 - 1 / 2) * f τ)
    {B : ℝ} (hB : ∀ τ, ‖f τ‖ ≤ B) : ∃ c, ∀ y, 0 < y → f (Real.log y) = c * gR ν y := by
  set F : ℝ → ℂ := fun y => f (Real.log y)
  set F1 : ℝ → ℂ := fun y => f1 (Real.log y) / y
  set F2 : ℝ → ℂ := fun y => (f2 (Real.log y) - f1 (Real.log y)) / (y : ℂ) ^ 2
  have sc : ∀ {h h' : ℝ → ℂ}, (∀ τ, HasDerivAt h (h' τ) τ) → ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y => h (Real.log y)) (h' (Real.log y) / y) y := fun {h h'} d y hy => by
    have := (d (Real.log y)).scomp y (Real.hasDerivAt_log hy.ne')
    exact this.congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
  have d1 : ∀ y, 0 < y → HasDerivAt F (F1 y) y := sc h1
  have d2 : ∀ y, 0 < y → HasDerivAt F1 (F2 y) y := fun y hy => by
    have y0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    have i : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
    have := (sc h2 y hy).div i y0
    refine this.congr_deriv ?_
    simp only [F2]; field_simp
  obtain ⟨a1, a2, a3⟩ := two_der d1 d2
  obtain ⟨b1, b2, b3⟩ := gR_second_order_differential_equation ν
  have eF : ∀ y : ℝ, 0 < y → (y : ℂ) ^ 2 * deriv (deriv F) y + (1 / 4 - ν ^ 2 + 2 * (Real.pi : ℂ) * ((0 : ℝ) : ℂ) * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * F y = 0 := fun y hy => by
    have y0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    have o := hode (Real.log y)
    rw [Real.exp_log hy] at o
    rw [a3 y hy]
    have e : (y : ℂ) ^ 2 * F2 y = f2 (Real.log y) - f1 (Real.log y) := by simp only [F2]; field_simp
    rw [e]
    simp only [F]
    push_cast at o ⊢
    linear_combination (1 / 2) * o
  obtain ⟨c₁, c₂, hc, hl⟩ := LanglandsTunnell.linearDependent_of_whittaker_equation_of_moderateGrowth ν 0 F (gR ν) a1 a2 eF
    ⟨max B 0, 0, fun y hy => by rw [Real.rpow_zero, mul_one]; exact (hB _).trans (le_max_left _ _)⟩ b1 b2 b3 (realWhittakerRadial_polynomial_bound ν)
  obtain ⟨y₀, hy₀, hg⟩ := exists_realWhittakerRadial_ne_zero ν
  have c0 : c₁ ≠ 0 := fun e => by
    have := hl y₀ hy₀
    rw [e, zero_mul, zero_add] at this
    have c2 : c₂ = 0 := (mul_eq_zero.1 this).resolve_right hg
    exact hc (by rw [e, c2]; rfl)
  refine ⟨-c₂ / c₁, fun y hy => ?_⟩
  have := hl y hy
  simp only [F] at this
  field_simp
  linear_combination this
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂
variable {n : ℕ}
def glV (n : ℕ) : IntertwinerWhittakerLemmas.LG (GL (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) where
  r := Units.coeHom _
  emb := NumberFieldFlath.val_emb
  g := ⊤
  ex X t := (Matrix.isUnit_exp (t • X.1)).unit
  r_ex X t := rfl
  ad _ _ _ := trivial
theorem glV_r_eq_val (g : GL (Fin n) ℂ) : (glV n).r g = g.val := rfl
theorem duW (b : Bool) (W W' : Type) [Fintype W] [Fintype W'] (E : URep (ArchimedeanGL₂ W W' n)) {Λ Λ'}
    (h : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (fun u => if b then genericUnipotentCharacter u else conj (genericUnipotentCharacter u)) E Λ)
    (h' : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (fun u => if b then genericUnipotentCharacter u else conj (genericUnipotentCharacter u)) E Λ') {a0 x0}
    (t : (glL W W' n).Test a0) (h0 : Λ (fun g => a0 ((glL W W' n).r g)) x0 ≠ 0) : ∃ c : ℂ, ∀ a, (glL W W' n).Test a →
      ∀ x, Λ' (fun g => a ((glL W W' n).r g)) x = c * Λ (fun g => a ((glL W W' n).r g)) x := by
  cases b
  swap
  · exact StrongMultiplicityOne₂.du StrongMultiplicityOne₂.uq _ _ n E Λ Λ' h h' a0 x0 t h0
  let d : ArchimedeanGL₂ W W' n := (fun _ => dSign n ℝ, fun _ => dSign n ℂ)
  have k : ∀ u : ArchimedeanGL₂ W W' n, IsArchimedeanUnitriangular u → IsArchimedeanUnitriangular (d⁻¹⁻¹ * u * d⁻¹) ∧
      (if false = true then genericUnipotentCharacter (d⁻¹⁻¹ * u * d⁻¹) else conj (genericUnipotentCharacter (d⁻¹⁻¹ * u * d⁻¹))) = genericUnipotentCharacter u := fun u hu => by
    rw [inv_inv]
    refine ⟨⟨fun w => (hu.1 w).conj_diagonalGL _, fun w => (hu.2 w).conj_diagonalGL _⟩, ?_⟩
    have e1 : ∀ w, supA ((d * u * d⁻¹).1 w).val = -supA (u.1 w).val := fun w => superdiagonalSum_signDiagonal_conj _
    have e2 : ∀ w, supA ((d * u * d⁻¹).2 w).val = -supA (u.2 w).val := fun w => superdiagonalSum_signDiagonal_conj _
    simp only [genericUnipotentCharacter, e1, e2, Bool.false_eq_true, if_false, Complex.neg_re, mul_neg, Finset.sum_neg_distrib, ← neg_add,
      Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.conj_conj]
  have e : ∀ (a : ArchimedeanMatrixAlgebra W W' n → ℂ) g, a ((glL W W' n).r d * (glL W W' n).r (d⁻¹ * g)) = a ((glL W W' n).r g) := fun a g => by
    rw [← map_mul, mul_inv_cancel_left]
  obtain ⟨c, hc⟩ := StrongMultiplicityOne₂.du StrongMultiplicityOne₂.uq _ _ n E _ _ (whittakerFunctional_conj h _ k) (whittakerFunctional_conj h' _ k) _ x0 (test_l t d)
    (fun z => h0 ((congrArg (Λ · x0) (funext (e a0))).symm.trans z))
  refine ⟨c, fun a ta x => ?_⟩
  have := hc _ (test_l ta d) x
  rwa [show (fun g => a ((glL W W' n).r d * (glL W W' n).r (d⁻¹ * g))) = _ from funext (e a)] at this
def qV (n : ℕ) : ArchimedeanGL₂ Empty Unit n ≃ₜ* GL (Fin n) ℂ where
  toFun g := g.2 ()
  invFun h := (isEmptyElim, fun _ => h)
  left_inv g := Prod.ext (funext fun w => isEmptyElim w) rfl
  right_inv h := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply ()).comp continuous_snd
  continuous_invFun := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
theorem compactSupport_comp_homeomorph {G G' : Type} [TopologicalSpace G] [TopologicalSpace G'] {a : G' → ℂ} (h : Cc a) (e : G ≃ₜ G') :
    Cc fun g => a (e g) := ⟨h.1.comp e.continuous, h.2.comp_homeomorph e⟩
theorem wf_iso {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (q : G' ≃ₜ* G)
    {N : G → Prop} {χ : G → ℂ} {E : URep G} {Λ} (h : IsWhittakerFunctionalForm N χ E Λ) :
    IsWhittakerFunctionalForm (fun u => N (q u)) (fun u => χ (q u)) (unitaryPullback E q.toMonoidHom q.continuous q.surjective)
      fun f x => Λ (fun g => f (q.symm g)) x where
  add a b ha hb x := h.add _ _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph) (compactSupport_comp_homeomorph hb q.symm.toHomeomorph) x
  smul c a ha x := h.smul c _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph) x
  add' a ha := h.add' _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph)
  smul' a ha := h.smul' _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph)
  bd K hK := (h.bd _ (hK.image q.continuous)).imp fun C hC a ha hs M hM =>
    hC _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph) (fun g e => ⟨_, hs _ e, q.apply_symm_apply g⟩) M fun g => hM _
  right a ha k x := by
    have := h.right _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph) (q k) x
    have e1 : (fun g => a (q.symm.toHomeomorph (g * q k))) = fun g => a (q.symm g * k) := funext fun g => by
      show a (q.symm (g * q k)) = _; rw [map_mul, q.symm_apply_apply]
    show Λ (fun g => a (q.symm g * k)) x = Λ (fun g => a (q.symm g)) (E.ρ (q k⁻¹) x)
    rw [map_inv, ← e1]; exact this
  left a ha u hu x := by
    have := h.left _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph) (q u) hu x
    have e1 : (fun g => a (q.symm.toHomeomorph ((q u)⁻¹ * g))) = fun g => a (u⁻¹ * q.symm g) := funext fun g => by
      show a (q.symm ((q u)⁻¹ * g)) = _; rw [map_mul, map_inv, q.symm_apply_apply]
    show Λ (fun g => a (u⁻¹ * q.symm g)) x = χ (q u) * Λ (fun g => a (q.symm g)) x
    rw [← e1]; exact this
theorem c1_eq (b : Bool) (u : ArchimedeanGL₂ Empty Unit n) :
    (if b then genericUnipotentCharacter u else conj (genericUnipotentCharacter u)) = c1 b (u.2 ()) := by
  have : (genericUnipotentCharacter u : ℂ) = Complex.exp ((2 * Real.pi * (2 * (supA (u.2 ()).val).re) : ℝ) * Complex.I) := by
    simp [genericUnipotentCharacter, Circle.coe_exp]
  cases b
  · simp only [Bool.false_eq_true, if_false, this, c1, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  · simp only [if_true, this, c1]; congr 1; push_cast; ring
theorem duV (b : Bool) (E : URep (GL (Fin n) ℂ)) {Λ Λ'} (h : IsWhittakerFunctionalForm UniT (c1 b) E Λ) (h' : IsWhittakerFunctionalForm UniT (c1 b) E Λ') {a0 x0}
    (t : (glV n).Test a0) (h0 : Λ (fun g => a0 g.val) x0 ≠ 0) : ∃ c : ℂ, ∀ a, (glV n).Test a →
      ∀ x, Λ' (fun g => a g.val) x = c * Λ (fun g => a g.val) x := by
  have k : ∀ {Λ}, IsWhittakerFunctionalForm UniT (c1 b) E Λ → IsWhittakerFunctionalForm IsArchimedeanUnitriangular (fun u => if b then genericUnipotentCharacter u else conj (genericUnipotentCharacter u))
      (unitaryPullback E (qV n).toMonoidHom (qV n).continuous (qV n).surjective) fun f x => Λ (fun g => f ((qV n).symm g)) x :=
    fun {Λ} h => by
    have := wf_iso (qV n) h
    convert this using 2
    · exact ⟨fun hu => hu.2 (), fun hu => ⟨fun w => isEmptyElim w, fun _ => hu⟩⟩
    · exact c1_eq b _
  have tt : ∀ {a}, (glV n).Test a → (glL Empty Unit n).Test fun M => a (M.2 ()) := fun {a} t =>
    ⟨t.1.comp ((contDiff_apply (𝕜 := ℝ) (E := Matrix (Fin n) (Fin n) ℂ) ()).comp contDiff_snd),
      t.2.comp_homeomorph (qV n).toHomeomorph⟩
  obtain ⟨c, hc⟩ := duW b Empty Unit _ (k h) (k h') (tt t) h0
  exact ⟨c, fun a ta x => hc _ (tt ta) x⟩
end RankinSelbergTheory.WhittakerModels
end
end
