import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.HilbertSpace
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.EulerPoincareTestFunctions
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.TruncatedIntegralLimit
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.HighestWeightScalars
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.Involution
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.ScalarTestFunctionTrace
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
def sIG (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (c : GlobalCochainSpace d δ) : GlobalCochainSpace d δ :=
  (WithLp.equiv 2 _).symm fun p => ∑ q : IxC E n δ, (∏ i, sI (w i) (p i) (q i)) • c q
def IsMul (d : LatticeDatumChoices E n) (F : d.g.H → ℝ) (M : (L2A d).E →L[ℂ] (L2A d).E) : Prop :=
  ∀ v : (L2A d).E, ((M v : (L2A d).E).val : d.g.H → ℂ) =ᵐ[d.g.μ.restrict d.g.D]
    fun x => (F x : ℂ) * (v.val : d.g.H → ℂ) x
def HtOne {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N))
    (B : GC N → CochainMatrix N δ) : Prop :=
  Chain w B ∧ ∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ B A x - A x = dK w 1 h x
def TrId : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) → ∀ (δ : (A0 E n).I → Type) [∀ i, Fintype (δ i)]
  [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (B' B'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i))
  (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (F : d.g.H → ℝ) (I : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E) (Mh : (L2A d).E →L[ℂ] (L2A d).E),
  (∀ i, Ker (w i) (B' i)) → (∀ i, Ker (w i) (B'' i)) → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ →
  (∀ x, 0 ≤ F x) → Measurable F → (∃ C, ∀ x, F x ≤ C) → (∀ γ ∈ d.g.Γ, ∀ x, F (γ * x) = F x) → (∀ x, F (d.g.θ x) = F x) →
  (∃ Ω : Set d.g.H, IsCompact Ω ∧ ∀ x, F x ≠ 0 → ∃ γ ∈ d.g.Γ, γ * x ∈ Ω) →
  SimpleTraceFormula.IsCompositionOperator ∅ d.g.hD d.g.θ I → IsMul d (fun x => Real.sqrt (F x)) Mh →
  ∃ T : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, (∀ c, T c = cwL (IxC E n δ) Mh (sIG d w (cwL (IxC E n δ) I.toContinuousLinearEquiv.toContinuousLinearMap
      ((Finset.univ.sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (B' i) (placeKernelOperator d μ i (B'' i) y))
        (opFin d δ φ (cwL (IxC E n δ) Mh c)))))) ∧
    SimpleTraceFormula.HasTr T (JT d F (tf d (complexPlacesProduct fun i => fk (w i) (kernelConvolution₂ μ (B' i) (B'' i))) (φ ∘ (e0 E (n + 1)).symm)))
def C4 : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (i : M.Y →ₗ[ℂ] _) (I : Module.End ℂ M.Y) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) → UnitaryLift.Unr E →
  TwistedSetting (A0 E n) d.g (symP (n + 1) (A0 E n).I) (cfP l.hw) 1 (fun i g => (l.ξ i g).trace) →
  IsHarm d.g (cfP l.hw) 1 M i I → ∀ (h2 : C.DegreeSupermodularNorthcott) (χ : ℝ → ℝ), C.IsCutoffProfile χ →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∃ 𝒟 : Finset (AutomorphicTensorProduct.Isob E), (∀ B ∈ 𝒟, Adm J l.a B) ∧
  ∀ (V : Finset (Pl E)) (u : Pl E) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ), u ∉ V → (∀ w ∈ V, AutomorphicTensorProduct.Split w) →
    (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → AutomorphicTensorProduct.Split u → TestFn J u φ →
  ∀ P : MvPolynomial (V × Fin (n + 1)) ℂ, (∀ B ∈ 𝒟, evP V P (fun w => AutomorphicTensorProduct.satI B w) = 0) →
  ∀ η : ℝ, 0 < η → ∃ (c : ℝ) (a : ℕ), 0 < c ∧
  ∀ (S Φ' Φ'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (ηS : (A0 E n).I → ℝ),
    (∀ i, SpK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ c (S i) (ηS i)) → (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ' i)) →
    (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ'' i)) →
    ∀ A : ℝ, 0 < A → ∃ (CA C C₂ T₁ : ℝ) (k : ℕ), ∀ (m : ℕ) (T : ℝ), T₁ * (m + 1) ≤ T →
      ‖JT d (TwistedTraceFormula.C.FT h2 χ T) (tf d (complexPlacesProduct fun i => fk (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i))
          (kernelConvolution₂ μ (Φ' i) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i))))
          (hP V (P ^ m) φ)) -
        SimpleTraceFormula.finiteRankTrace₃ (I * SimpleTraceFormula.opR d.g.μf M (hP V (P ^ m) φ ∘ e0 E (n + 1)))‖ ≤
        CA * C ^ m * Real.exp (-(A * T)) + C₂ * (1 + T) ^ k * η ^ m
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
def IsGlobalResolventAtPlace (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (μ : Measure (GC (n + 1))) (i : (A0 E n).I) (R : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) : Prop :=
  ∃ (π : UnitaryContinuousRep (GC (n + 1))) (e : GlobalCochainSpace d δ ≃ₗᵢ[ℂ] CH π (δ i)) (R' : CH π (δ i) →L[ℂ] CH π (δ i)),
    (∀ (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)), (∀ P Q, Integrable (fun x => B x P Q) μ) →
      ∀ c, e (placeKernelOperator d μ i B c) = opF μ π B (e c)) ∧
    (∀ c : GlobalCochainSpace d δ, (∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ p, ∑ q : CochainIndex (n + 1) (δ i), kA (w i) g (p i) q •
      (L2A d).ρ (jP d i g) (c (Function.update p i q)) = c p) ↔ e c ∈ CoK (w i) π) ∧
    IsCentralResolvent (w i) μ π R' ∧ ∀ c, R c = e.symm (R' (e c))
def SpecLoc : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∃ 𝒟 : Finset (AutomorphicTensorProduct.Isob E), (∀ B ∈ 𝒟, Adm J l.a B) ∧
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ (R : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
    (∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) →
  ∀ ε : ℝ, 0 < ε → ∃ (r₁ δ₀ : ℝ), r₁ < 1 ∧ 0 < δ₀ ∧
  ∀ (u : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) (r : (A0 E n).I → ℝ) (t : V × Fin (n + 1) → ℂ),
    u ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) → u ∈ LevelInvariantGlobalCochains d _ J → u ∈ (cuspidalCochains d _)ᗮ → ‖u‖ = 1 →
    (∀ i, r₁ ≤ r i) →
    ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ p, ‖opFin d _ (hkP d J V (MvPolynomial.X p)) u - t p • u‖ ≤ δ₀ →
    ∃ B ∈ 𝒟, ∀ p : V × Fin (n + 1), ‖t p - ev p.1.1 (n + 1) (p.2 + 1) (AutomorphicTensorProduct.satI B p.1.1)‖ ≤ ε
def SpecBdOf : Prop := TwistedTraceFormula.S.JointFunctionalCalculusExists → TwistedTraceFormula.S.PartBd → PlaceIso2 → ResComm → (∀ N, @ResYEx N) → SpecLoc → SpecBd
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
def SpecBd2 : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∃ 𝒟 : Finset (AutomorphicTensorProduct.Isob E), (∀ B ∈ 𝒟, Adm J l.a B) ∧
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ P : MvPolynomial (V × Fin (n + 1)) ℂ, (∀ B ∈ 𝒟, evP V P (fun w => AutomorphicTensorProduct.satI B w) = 0) →
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧
  ∀ (S : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (ηS : (A0 E n).I → ℝ),
    (∀ i, SpK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ c (S i) (ηS i)) → ∃ (a : ℕ) (C : ℝ), ∀ (m : ℕ) (x : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
      x ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) → x ∈ LevelInvariantGlobalCochains d _ J → x ∈ (cuspidalCochains d _)ᗮ →
      ‖(Uop d μ S a (opFin d _ (hkP d J V P)))^[m] x‖ ≤ C * η ^ m * ‖x‖
def C4b : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (i : M.Y →ₗ[ℂ] _) (I : Module.End ℂ M.Y) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) → UnitaryLift.Unr E →
  TwistedSetting (A0 E n) d.g (symP (n + 1) (A0 E n).I) (cfP l.hw) 1 (fun i g => (l.ξ i g).trace) →
  IsHarm d.g (cfP l.hw) 1 M i I → ∀ (h2 : C.DegreeSupermodularNorthcott) (χ : ℝ → ℝ), C.IsCutoffProfile χ →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∃ 𝒟 : Finset (AutomorphicTensorProduct.Isob E), (∀ B ∈ 𝒟, Adm J l.a B) ∧
  ∀ (V : Finset (Pl E)) (u : Pl E) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ), u ∉ V → (∀ w ∈ V, AutomorphicTensorProduct.Split w) →
    (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → AutomorphicTensorProduct.Split u → TestFn J u φ →
  ∀ P : MvPolynomial (V × Fin (n + 1)) ℂ, (∀ B ∈ 𝒟, evP V P (fun w => AutomorphicTensorProduct.satI B w) = 0) →
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧
  ∀ (S Φ' Φ'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (ηS : (A0 E n).I → ℝ),
    (∀ i, SpK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ c (S i) (ηS i)) → (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ' i)) →
    (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ'' i)) → ∃ a : ℕ,
    ∀ A : ℝ, 0 < A → ∃ (CA C C₂ T₁ : ℝ) (k : ℕ), ∀ (m : ℕ) (T : ℝ), T₁ * (m + 1) ≤ T →
      ‖JT d (TwistedTraceFormula.C.FT h2 χ T) (tf d (complexPlacesProduct fun i => fk (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i))
          (kernelConvolution₂ μ (Φ' i) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i))))
          (hP V (P ^ m) φ)) -
        SimpleTraceFormula.finiteRankTrace₃ (I * SimpleTraceFormula.opR d.g.μf M (hP V (P ^ m) φ ∘ e0 E (n + 1)))‖ ≤
        CA * C ^ m * Real.exp (-(A * T)) + C₂ * (1 + T) ^ k * η ^ m
def SpecBdOf2 : Prop := TwistedTraceFormula.S.JointFunctionalCalculusExists → TwistedTraceFormula.S.PartBd → PlaceIso2 → ResComm → (∀ N, @ResYEx N) → SpecLoc → SpecBd2
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
def HilbertSchmidtNormSqLe {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (A : V →L[ℂ] V) (b : ℝ) : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → V), (∀ j ∈ s, ∀ k ∈ s, ⟪e j, e k⟫_ℂ = if j = k then 1 else 0) → ∑ j ∈ s, ‖A (e j)‖ ^ 2 ≤ b
def opB (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (μ : Measure (GC (n + 1)))
    (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (A : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) : Prop :=
  ∀ c, A c = (Finset.univ.sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (B i) y) (opFin d δ φ c)
def TruncatedConvHilbertSchmidtBound : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → ∀ (δ : (A0 E n).I → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
  (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ)
  (h2 : C.DegreeSupermodularNorthcott) (χ : ℝ → ℝ), (∀ i, Ker (w i) (B i)) → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ → C.IsCutoffProfile χ →
  ∃ (C : ℝ) (k : ℕ), ∀ (T : ℝ), 1 ≤ T → ∀ (Mh : (L2A d).E →L[ℂ] (L2A d).E) (A : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ),
    IsMul d (fun x => Real.sqrt (TwistedTraceFormula.C.FT h2 χ T x)) Mh → opB d μ B φ A →
    HilbertSchmidtNormSqLe ((cwL (IxC E n δ) Mh).comp A) (C * (1 + T) ^ k) ∧ HilbertSchmidtNormSqLe (A.comp (cwL (IxC E n δ) Mh)) (C * (1 + T) ^ k)
def IsCuspidalProjection (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] (Pc : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) : Prop :=
  (∀ c, Pc c ∈ cuspidalCochains d δ) ∧ (∀ c ∈ cuspidalCochains d δ, Pc c = c) ∧ ∀ c, c - Pc c ∈ (cuspidalCochains d δ)ᗮ
def CuspDec : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → ∀ (δ : (A0 E n).I → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
  (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ)
  (h2 : C.DegreeSupermodularNorthcott) (χ : ℝ → ℝ) (Pc A : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ), (∀ i, Ker (w i) (B i)) → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ → C.IsCutoffProfile χ →
  IsCuspidalProjection d Pc → opB d μ B φ A → (∃ b, HilbertSchmidtNormSqLe (Pc.comp A) b) ∧
  ∀ Aexp : ℝ, 0 < Aexp → ∃ CA : ℝ, ∀ (T : ℝ), 1 ≤ T → ∀ Mh : (L2A d).E →L[ℂ] (L2A d).E,
    IsMul d (fun x => Real.sqrt (1 - TwistedTraceFormula.C.FT h2 χ T x)) Mh →
    HilbertSchmidtNormSqLe ((Pc.comp A).comp (cwL (IxC E n δ) Mh)) (CA * Real.exp (-(Aexp * T)))
def CuspTr : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (i : M.Y →ₗ[ℂ] _) (I : Module.End ℂ M.Y) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) →
  UnitaryLift.Unr E → TwistedSetting (A0 E n) d.g (symP (n + 1) (A0 E n).I) (cfP l.hw) 1 (fun i g => (l.ξ i g).trace) →
  IsHarm d.g (cfP l.hw) 1 M i I →
  ∀ (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ)
    (Iθ : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E) (Pc A : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _),
    (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (B i)) → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ → SimpleTraceFormula.IsCompositionOperator ∅ d.g.hD d.g.θ Iθ → IsCuspidalProjection d Pc →
    opB d μ B (φ ∘ e0 E (n + 1)) A →
    ∃ T : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _,
      (∀ c, T c = sIG d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (cwL _ Iθ.toContinuousLinearEquiv.toContinuousLinearMap (A (Pc c)))) ∧
      SimpleTraceFormula.HasTr T (SimpleTraceFormula.finiteRankTrace₃ (I * SimpleTraceFormula.opR d.g.μf M (φ ∘ e0 E (n + 1))))
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
def C4G : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure →
  (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) → UnitaryLift.Unr E →
  ∀ (h2 : C.DegreeSupermodularNorthcott) (χ : ℝ → ℝ), C.IsCutoffProfile χ →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∀ (V : Finset (Pl E)) (u : Pl E) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ), u ∉ V → (∀ w ∈ V, AutomorphicTensorProduct.Split w) →
    (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → AutomorphicTensorProduct.Split u → TestFn J u φ →
  ∀ (P : MvPolynomial (V × Fin (n + 1)) ℂ) (c : ℝ) (S Φ' Φ'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (ηS : (A0 E n).I → ℝ) (a : ℕ),
    (∀ i, SpK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ c (S i) (ηS i)) → (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ' i)) →
    (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ'' i)) →
  ∃ (Iθ : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E) (Pc AL AR Lf Ucl G Q : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _)
    (Φs Φr : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (ej : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ),
    SimpleTraceFormula.IsCompositionOperator ∅ d.g.hD d.g.θ Iθ ∧ IsCuspidalProjection d Pc ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ ej ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (φ ∘ e0 E (n + 1)) ∧
    (∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (Φs i)) ∧ (∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (Φ' i)) ∧
    (∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (Φr i)) ∧
    opB d μ Φs ej AL ∧ opB d μ Φr (φ ∘ e0 E (n + 1)) AR ∧ (∀ x y, ⟪Lf x, y⟫_ℂ = ⟪x, AL y⟫_ℂ) ∧
    (∀ x, Ucl x = Uop d μ S a (opFin d _ (hkP d J V P)) x) ∧
    (∀ x, G x = sIG d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (cwL _ Iθ.toContinuousLinearEquiv.toContinuousLinearMap x)) ∧
    (∀ x y, ⟪Q x, Q y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ (∀ x y, ⟪G x, y⟫_ℂ = ⟪x, Q y⟫_ℂ) ∧
    (∀ x, Pc (AR x) = AR (Pc x)) ∧ (∀ x ∈ cuspidalCochains d _, Ucl x ∈ cuspidalCochains d _) ∧
    (∀ x, AR x ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ AR x ∈ LevelInvariantGlobalCochains d _ J) ∧
    (∀ x, x ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) → x ∈ LevelInvariantGlobalCochains d _ J →
      x - Pc x ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ x - Pc x ∈ LevelInvariantGlobalCochains d _ J) ∧
    (∀ m : ℕ, (∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i))) ∧
      SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (hP V (P ^ m) φ ∘ e0 E (n + 1)) ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (hP V (P ^ m) φ) ∧
      (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (kernelConvolution₂ μ (Φ' i) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)))) ∧
      (∀ x, (Finset.univ.sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (Φ' i)
          (placeKernelOperator d μ i (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)) y))
          (opFin d _ (hP V (P ^ m) φ ∘ e0 E (n + 1)) x) = Lf ((Ucl ^ m) (AR x))) ∧
      ∃ Am : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _,
        opB d μ (fun i => kernelConvolution₂ μ (Φ' i) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)))
          (hP V (P ^ m) φ ∘ e0 E (n + 1)) Am ∧ ∀ x, Am (Pc x) = Lf ((Ucl ^ m) (Pc (AR x)))) ∧
    ∀ T : ℝ, 1 ≤ T → (∀ x : d.g.H, 0 ≤ TwistedTraceFormula.C.FT h2 χ T x) ∧ (∀ x : d.g.H, TwistedTraceFormula.C.FT h2 χ T x ≤ 1) ∧
      Measurable (fun x : d.g.H => TwistedTraceFormula.C.FT h2 χ T x) ∧
      (∀ γ ∈ d.g.Γ, ∀ x, TwistedTraceFormula.C.FT h2 χ T (γ * x) = TwistedTraceFormula.C.FT h2 χ T x) ∧
      (∀ x : d.g.H, TwistedTraceFormula.C.FT h2 χ T (d.g.θ x) = TwistedTraceFormula.C.FT h2 χ T x) ∧
      (∃ Ω : Set d.g.H, IsCompact Ω ∧ ∀ x : d.g.H, TwistedTraceFormula.C.FT h2 χ T x ≠ 0 → ∃ γ ∈ d.g.Γ, γ * x ∈ Ω) ∧
      ∃ Mh Mh' : (L2A d).E →L[ℂ] (L2A d).E, IsMul d (fun x => Real.sqrt (TwistedTraceFormula.C.FT h2 χ T x)) Mh ∧
        IsMul d (fun x => Real.sqrt (1 - TwistedTraceFormula.C.FT h2 χ T x)) Mh' ∧
        (∀ x, cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh (cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh x) + cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh' (cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh' x) = x) ∧
        (∀ x y, ⟪cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh (G x), y⟫_ℂ = ⟪x, cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh (Q y)⟫_ℂ) ∧
        (∀ x y, ⟪cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh' (G x), y⟫_ℂ = ⟪x, cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh' (Q y)⟫_ℂ)
def CuspTrW : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (i : M.Y →ₗ[ℂ] _) (I : Module.End ℂ M.Y) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) →
  UnitaryLift.Unr E → TwistedSetting (A0 E n) d.g (symP (n + 1) (A0 E n).I) (cfP l.hw) 1 (fun i g => (l.ξ i g).trace) →
  IsHarm d.g (cfP l.hw) 1 M i I →
  ∀ (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ)
    (Iθ : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E) (Pc A T : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _),
    (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (B i)) → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ → SimpleTraceFormula.IsCompositionOperator ∅ d.g.hD d.g.θ Iθ → IsCuspidalProjection d Pc →
    opB d μ B (φ ∘ e0 E (n + 1)) A →
    (∀ c, T c = sIG d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (cwL _ Iθ.toContinuousLinearEquiv.toContinuousLinearMap (A (Pc c)))) →
    ∀ t, SimpleTraceFormula.HasTr T t → t = SimpleTraceFormula.finiteRankTrace₃ (I * SimpleTraceFormula.opR d.g.μf M (φ ∘ e0 E (n + 1)))
def TraceClassOfHilbertSchmidt : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (L₀ R T L X : V →L[ℂ] V) (a b κ : ℝ), 0 ≤ κ → (∀ x y, ⟪L x, y⟫_ℂ = ⟪x, L₀ y⟫_ℂ) → HilbertSchmidtNormSqLe L₀ a → HilbertSchmidtNormSqLe R b →
  (∀ v, ‖X (R v)‖ ≤ κ * ‖R v‖) → (∀ v, T v = L (X (R v))) →
  ∃ c, SimpleTraceFormula.HasTr T c ∧ ‖c‖ ≤ κ * Real.sqrt a * Real.sqrt b
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.HilbertSchmidtEstimates
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem hs_iso {A Q : V →L[ℂ] V} {b : ℝ} (h : TwistedTraceFormula.HilbertSchmidtNormSqLe A b) (hQ : ∀ x y, ⟪Q x, Q y⟫_ℂ = ⟪x, y⟫_ℂ) :
    TwistedTraceFormula.HilbertSchmidtNormSqLe (A ∘L Q) b := by
  intro s e he
  simpa using h s (fun j => Q (e j)) (fun j hj k hk => by rw [hQ]; exact he j hj k hk)

theorem hs_contr {A K : V →L[ℂ] V} {b : ℝ} (h : TwistedTraceFormula.HilbertSchmidtNormSqLe A b) (hK : ∀ x, ‖K x‖ ≤ ‖x‖) :
    TwistedTraceFormula.HilbertSchmidtNormSqLe (K ∘L A) b := by
  intro s e he
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (h s e he)
  simp only [ContinuousLinearMap.comp_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (hK _) 2

theorem hs_nonneg {A : V →L[ℂ] V} {b : ℝ} (h : TwistedTraceFormula.HilbertSchmidtNormSqLe A b) : 0 ≤ b := by
  simpa using h ∅ (fun _ => 0) (by simp)

theorem core [CompleteSpace V] (hN : SimpleTraceFormula.TraceCalculus) (hH : TraceClassOfHilbertSchmidt) (M M' G Q Lf AL AR U Pc T Am : V →L[ℂ] V) (j t₀ : ℂ)
    (aL b₁ b₀ bc aL' bR' κ₁ κ₂ : ℝ) (hT : SimpleTraceFormula.HasTr T j) (hTx : ∀ x, T x = M (G (Lf (U (AR (M x))))))
    (hZ0 : ∀ Z : V →L[ℂ] V, (∀ c, Z c = G (Am (Pc c))) → ∀ t, SimpleTraceFormula.HasTr Z t → t = t₀)
    (hAm : ∀ x, Am (Pc x) = Lf (U (Pc (AR x))))
    (hMM : ∀ x, M (M x) + M' (M' x) = x) (hLf : ∀ x y, ⟪Lf x, y⟫_ℂ = ⟪x, AL y⟫_ℂ)
    (hG : ∀ x y, ⟪G x, y⟫_ℂ = ⟪x, Q y⟫_ℂ) (hMG : ∀ x y, ⟪M (G x), y⟫_ℂ = ⟪x, M (Q y)⟫_ℂ)
    (hM'G : ∀ x y, ⟪M' (G x), y⟫_ℂ = ⟪x, M' (Q y)⟫_ℂ) (hQ : ∀ x y, ⟪Q x, Q y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hP2 : ∀ x y, ⟪Pc x, y⟫_ℂ = ⟪x, Pc y⟫_ℂ) (hP3 : ∀ x, ‖x - Pc x‖ ≤ ‖x‖)
    (hUP : ∀ x, Pc (U (Pc x)) = U (Pc x))
    (h1 : TwistedTraceFormula.HilbertSchmidtNormSqLe (AL ∘L M) aL) (h2 : TwistedTraceFormula.HilbertSchmidtNormSqLe (AR ∘L M) b₁) (h3 : TwistedTraceFormula.HilbertSchmidtNormSqLe (Pc ∘L AL) b₀)
    (h4 : TwistedTraceFormula.HilbertSchmidtNormSqLe (Pc ∘L AR) bc) (h5 : TwistedTraceFormula.HilbertSchmidtNormSqLe ((Pc ∘L AL) ∘L M') aL') (h6 : TwistedTraceFormula.HilbertSchmidtNormSqLe ((Pc ∘L AR) ∘L M') bR')
    (hκ₂ : 0 ≤ κ₂) (hU2 : ∀ y, ‖U y‖ ≤ κ₂ * ‖y‖) (hκ₁ : 0 ≤ κ₁) (hU1 : ∀ v, ‖U (AR (M v) - Pc (AR (M v)))‖ ≤ κ₁ * ‖AR (M v) - Pc (AR (M v))‖) :
    ‖j - t₀‖ ≤ κ₁ * Real.sqrt aL * Real.sqrt b₁ + κ₂ * Real.sqrt aL' * Real.sqrt bR' := by
  obtain ⟨u1, u2, -, -, -, -, -, u8⟩ := hN V
  obtain ⟨Z, hZdef⟩ : ∃ Z : V →L[ℂ] V, Z = G ∘L Am ∘L Pc := ⟨_, rfl⟩
  have hZ := hZ0 Z (fun c => by rw [hZdef]; rfl)
  have hZx : ∀ x, Z x = G (Lf (Pc (U (Pc (AR x))))) := fun x => by
    rw [hZdef, hUP]; simp only [ContinuousLinearMap.comp_apply]; rw [hAm]
  obtain ⟨t, ht, -⟩ := hH V ((Pc ∘L AL) ∘L Q) (Pc ∘L AR) Z (G ∘L Lf ∘L Pc) U b₀ bc ‖U‖ (norm_nonneg _)
    (fun x y => by simp only [ContinuousLinearMap.comp_apply]; rw [hG, hLf, hP2])
    (hs_iso h3 hQ) h4 (fun v => U.le_opNorm _) (fun v => by simp [hZx])
  have hZt : SimpleTraceFormula.HasTr Z t₀ := hZ t ht ▸ ht
  obtain ⟨c', hc'1, hc'2⟩ := u8 V M M Z t₀ hZt
  obtain ⟨c'', hc''1, hc''2⟩ := u8 V M' M' Z t₀ hZt
  have e3 : ((-1 : ℂ) • (M' ∘L M' ∘L Z) + Z) = M ∘L M ∘L Z := by
    ext x; have := hMM (Z x); simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply]; rw [eq_sub_of_add_eq this]; simp; abel
  have k3 := u1 _ _ _ (e3 ▸ u2 _ _ _ _ (-1) hc''2 hZt) hc'2
  obtain ⟨c₁, hc₁, hb₁⟩ := hH V ((AL ∘L M) ∘L Q) ((ContinuousLinearMap.id ℂ V - Pc) ∘L (AR ∘L M))
    ((-1 : ℂ) • (M ∘L Z ∘L M) + T) (M ∘L G ∘L Lf) U aL b₁ κ₁ hκ₁
    (fun x y => by simp only [ContinuousLinearMap.comp_apply]; rw [hMG, hLf])
    (hs_iso h1 hQ) (hs_contr h2 fun x => by simpa using hP3 x)
    (fun v => by simpa using hU1 v)
    (fun v => by simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
                 rw [hZx, hTx, hUP]; simp only [map_sub]; simp; abel)
  have k4 := u1 _ _ _ hc₁ (u2 _ _ _ _ (-1) hc'1 hT)
  obtain ⟨c₂, hc₂, hb₂⟩ := hH V (((Pc ∘L AL) ∘L M') ∘L Q) ((Pc ∘L AR) ∘L M') (M' ∘L Z ∘L M')
    (M' ∘L G ∘L Lf ∘L Pc) U aL' bR' κ₂ hκ₂
    (fun x y => by simp only [ContinuousLinearMap.comp_apply]; rw [hM'G, hLf, hP2])
    (hs_iso h5 hQ) h6 (fun v => hU2 _) (fun v => by simp [hZx])
  have k5 := u1 _ _ _ hc₂ hc''1
  have : j - t₀ = c₁ - c₂ := by rw [k4, k5, ← k3]; ring
  rw [this]
  exact (norm_sub_le _ _).trans (add_le_add hb₁ hb₂)

theorem inner_projection_symm_of_sub_mem_orthogonal {K : Submodule ℂ V} {Pc : V →L[ℂ] V} (h1 : ∀ c, Pc c ∈ K) (h3 : ∀ c, c - Pc c ∈ Kᗮ) (x y : V) :
    ⟪Pc x, y⟫_ℂ = ⟪x, Pc y⟫_ℂ := by
  have e1 : ⟪Pc x, y⟫_ℂ = ⟪Pc x, Pc y⟫_ℂ + ⟪Pc x, y - Pc y⟫_ℂ := by rw [inner_sub_right]; ring
  have e2 : ⟪x, Pc y⟫_ℂ = ⟪Pc x, Pc y⟫_ℂ + ⟪x - Pc x, Pc y⟫_ℂ := by rw [inner_sub_left]; ring
  rw [e1, e2, Submodule.inner_right_of_mem_orthogonal (h1 x) (h3 y),
    Submodule.inner_left_of_mem_orthogonal (h1 y) (h3 x)]

theorem norm_sub_projection_le {K : Submodule ℂ V} {Pc : V →L[ℂ] V} (h1 : ∀ c, Pc c ∈ K) (h3 : ∀ c, c - Pc c ∈ Kᗮ) (x : V) :
    ‖x - Pc x‖ ≤ ‖x‖ := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Pc x) (x - Pc x)
    (Submodule.inner_right_of_mem_orthogonal (h1 x) (h3 x))
  rw [add_sub_cancel] at h
  nlinarith [norm_nonneg (Pc x), norm_nonneg (x - Pc x), norm_nonneg x]

theorem pow_bd (U : V →L[ℂ] V) (m : ℕ) (y : V) : ‖(U ^ m) y‖ ≤ ‖U‖ ^ m * ‖y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, pow_succ']
    calc ‖U ((U ^ m) y)‖ ≤ ‖U‖ * ‖(U ^ m) y‖ := U.le_opNorm _
      _ ≤ ‖U‖ * (‖U‖ ^ m * ‖y‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖U‖ * ‖U‖ ^ m * ‖y‖ := by ring

theorem sqrt_le_add (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x, sq_nonneg (Real.sqrt x - 1)]

end TwistedTraceFormula.S.HilbertSchmidtEstimates
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S

theorem q4_iter {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (U : V →L[ℂ] V) (f : V → V)
    (h : ∀ x, U x = f x) (m : ℕ) (x : V) : (U ^ m) x = f^[m] x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, h, Function.iterate_succ_apply']

theorem q4_pow_mem {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {K : Submodule ℂ V} {U : V →L[ℂ] V}
    (h : ∀ x ∈ K, U x ∈ K) (m : ℕ) : ∀ x ∈ K, (U ^ m) x ∈ K := by
  induction m with
  | zero => intro x hx; simpa using hx
  | succ m ih => intro x hx; rw [pow_succ', ContinuousLinearMap.mul_apply]; exact h _ (ih x hx)

theorem q4_num (C CL CR η T : ℝ) (kL kR m : ℕ) (hη : 0 < η) (hT : 1 ≤ T) (a b : ℝ) (ha : a = CL * (1 + T) ^ kL)
    (hb : b = CR * (1 + T) ^ kR) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    |C| * η ^ m * Real.sqrt a * Real.sqrt b ≤ |C| * (|CL * CR| + 1) * (1 + T) ^ (kL + kR) * η ^ m := by
  have h1 : Real.sqrt a * Real.sqrt b ≤ (|CL * CR| + 1) * (1 + T) ^ (kL + kR) := by
    rw [← Real.sqrt_mul ha0]
    have hs : (1 : ℝ) ≤ (1 + T) ^ (kL + kR) := one_le_pow₀ (by linarith)
    have hab : a * b ≤ |CL * CR| * (1 + T) ^ (kL + kR) := by
      rw [ha, hb, pow_add]
      have : CL * (1 + T) ^ kL * (CR * (1 + T) ^ kR) = (CL * CR) * ((1 + T) ^ kL * (1 + T) ^ kR) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    calc Real.sqrt (a * b) ≤ a * b + 1 := HilbertSchmidtEstimates.sqrt_le_add _ (mul_nonneg ha0 hb0)
      _ ≤ |CL * CR| * (1 + T) ^ (kL + kR) + (1 + T) ^ (kL + kR) := by linarith
      _ = _ := by ring
  have : |C| * η ^ m * Real.sqrt a * Real.sqrt b = (|C| * η ^ m) * (Real.sqrt a * Real.sqrt b) := by ring
  rw [this]
  calc (|C| * η ^ m) * (Real.sqrt a * Real.sqrt b) ≤ (|C| * η ^ m) * ((|CL * CR| + 1) * (1 + T) ^ (kL + kR)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

theorem q4_exp (K CAL CAR A T : ℝ) (hK : 0 ≤ K) (hA : 0 < A) (hT : 1 ≤ T) (a b : ℝ) (ha : a = CAL * Real.exp (-(1 * T)))
    (hb : b = CAR * Real.exp (-(2 * A * T))) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    K * Real.sqrt a * Real.sqrt b ≤ Real.sqrt |CAL| * Real.sqrt |CAR| * K * Real.exp (-(A * T)) := by
  have e1 : Real.sqrt a ≤ Real.sqrt |CAL| := by
    apply Real.sqrt_le_sqrt
    rw [ha]
    calc CAL * Real.exp (-(1 * T)) ≤ |CAL| * Real.exp (-(1 * T)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ |CAL| * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) (abs_nonneg _)
      _ = |CAL| := mul_one _
  have e2 : Real.sqrt b ≤ Real.sqrt |CAR| * Real.exp (-(A * T)) := by
    have : Real.exp (-(A * T)) = Real.sqrt (Real.exp (-(2 * A * T))) := by
      rw [show -(2 * A * T) = -(A * T) + -(A * T) by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [this, ← Real.sqrt_mul (abs_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [hb]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  calc K * Real.sqrt a * Real.sqrt b ≤ K * Real.sqrt |CAL| * (Real.sqrt |CAR| * Real.exp (-(A * T))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e1 hK) e2 (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

theorem cg_complete {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type)
    [∀ i, Fintype (δ i)] : CompleteSpace (GlobalCochainSpace d δ) := inferInstance

set_option maxHeartbeats 3200000 in
theorem c4b_of (hTr : TrId) (hSB : SpecBd2) (hHS : TruncatedConvHilbertSchmidtBound) (hCD : CuspDec) (hCT : CuspTrW) (hN : SimpleTraceFormula.TraceCalculus)
    (hH : TraceClassOfHilbertSchmidt) (hG : C4G) : C4b := by
  intro E _ _ n d l M i I μ hμ hprod hU hSet hHarm h2 χ hχ J hJ
  haveI hcs := cg_complete d (fun i => Fin (l.d i) × Fin (l.d i))
  obtain ⟨𝒟, h𝒟, hSB1⟩ := hSB E n d l μ hμ hU J hJ
  refine ⟨𝒟, h𝒟, fun V u φ huV hsp hJV hu hφ P hPv η hη => ?_⟩
  obtain ⟨c, hc, hSB2⟩ := hSB1 V hsp hJV P hPv η hη
  refine ⟨c, hc, fun S Φ' Φ'' ηS hS hΦ' hΦ'' => ?_⟩
  obtain ⟨a, C, hC⟩ := hSB2 S ηS hS
  refine ⟨a, fun A hA => ?_⟩
  obtain ⟨Iθ, Pc, AL, AR, Lf, Ucl, G, Q, Φs, Φr, ej, hI, hPc, hej, hφ0, hKs, hK', hKr, hAL, hAR, hLf, hUcl, hGx,
    hQ, hGQ, hPA, hUc, hran, hsub, hm, hFT⟩ :=
    hG E n d l μ hμ hprod hU h2 χ hχ J hJ V u φ huV hsp hJV hu hφ P c S Φ' Φ'' ηS a hS hΦ' hΦ''
  obtain ⟨CL, kL, hL⟩ := hHS E n d μ hμ (fun i => Fin (l.d i) × Fin (l.d i)) (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i))
    Φs ej h2 χ hKs hej hχ
  obtain ⟨CR, kR, hR⟩ := hHS E n d μ hμ (fun i => Fin (l.d i) × Fin (l.d i)) (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i))
    Φr (φ ∘ e0 E (n + 1)) h2 χ hKr hφ0 hχ
  obtain ⟨⟨b₀, hb₀⟩, hdL⟩ := hCD E n d μ hμ (fun i => Fin (l.d i) × Fin (l.d i)) (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i))
    Φs ej h2 χ Pc AL hKs hej hχ hPc hAL
  obtain ⟨⟨bc, hbc⟩, hdR⟩ := hCD E n d μ hμ (fun i => Fin (l.d i) × Fin (l.d i)) (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i))
    Φr (φ ∘ e0 E (n + 1)) h2 χ Pc AR hKr hφ0 hχ hPc hAR
  obtain ⟨CAL, hCAL⟩ := hdL 1 one_pos
  obtain ⟨CAR, hCAR⟩ := hdR (2 * A) (by linarith)
  refine ⟨Real.sqrt |CAL| * Real.sqrt |CAR|, ‖Ucl‖, |C| * (|CL * CR| + 1), 1, kL + kR, fun m T hmT => ?_⟩
  have hT1 : 1 ≤ T := by have : (0 : ℝ) ≤ m := m.cast_nonneg; nlinarith
  obtain ⟨hF0, hF1, hFm, hFΓ, hFθ, hFΩ, Mh, Mh', hMh, hMh', hMM, hMG, hM'G⟩ := hFT T hT1
  obtain ⟨hK''m, hLm, hLm', hHtm, hfold, Am, hAm, hAmx⟩ := hm m
  have hMh2 : IsMul d (fun x => Real.sqrt ((fun x => TwistedTraceFormula.C.FT h2 χ T x) x)) Mh := hMh
  have h0 := hTr E n d μ hμ hprod (fun i => Fin (l.d i) × Fin (l.d i)) (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i))
    Φ' (fun i => kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)) (hP V (P ^ m) φ ∘ e0 E (n + 1))
    (fun x => TwistedTraceFormula.C.FT h2 χ T x) Iθ Mh hK' hK''m hLm hF0 hFm ⟨1, hF1⟩ hFΓ hFθ hFΩ hI hMh2
  obtain ⟨T0, hT0x, hT0⟩ := h0
  have he : (hP V (P ^ m) φ ∘ e0 E (n + 1)) ∘ (e0 E (n + 1)).symm = hP V (P ^ m) φ := by funext x; simp
  rw [he] at hT0
  have hUP : ∀ x, Pc ((Ucl ^ m) (Pc x)) = (Ucl ^ m) (Pc x) := fun x => hPc.2.1 _ (q4_pow_mem hUc m _ (hPc.1 x))
  have hZ := hCT E n d l M i I μ hμ hprod hU hSet hHarm
    (fun i => kernelConvolution₂ μ (Φ' i) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)))
    (hP V (P ^ m) φ) Iθ Pc Am
  have hTx : ∀ x, T0 x = cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh
      (G (Lf ((Ucl ^ m) (AR (cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh x))))) := fun x => by
    rw [hT0x, hfold, hGx (Lf ((Ucl ^ m) (AR (cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh x))))]
  have key := HilbertSchmidtEstimates.core (V := GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) hN hH
    (cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh) (cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) Mh') G Q Lf AL AR (Ucl ^ m) Pc T0 Am
    (JT d (TwistedTraceFormula.C.FT h2 χ T) (tf d (complexPlacesProduct fun i => fk (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (kernelConvolution₂ μ (Φ' i) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)))) (hP V (P ^ m) φ)))
    (SimpleTraceFormula.finiteRankTrace₃ (I * SimpleTraceFormula.opR d.g.μf M (hP V (P ^ m) φ ∘ e0 E (n + 1))))
    (CL * (1 + T) ^ kL) (CR * (1 + T) ^ kR) b₀ bc (CAL * Real.exp (-(1 * T))) (CAR * Real.exp (-(2 * A * T)))
    (|C| * η ^ m) (‖Ucl‖ ^ m) hT0 hTx
    (fun Z hZc t ht => hZ Z hHtm hLm' hI hPc hAm (fun x => (hZc x).trans (hGx _)) t ht) hAmx hMM hLf hGQ hMG hM'G hQ
    (HilbertSchmidtEstimates.inner_projection_symm_of_sub_mem_orthogonal hPc.1 hPc.2.2) (HilbertSchmidtEstimates.norm_sub_projection_le hPc.1 hPc.2.2) hUP
    (hL T hT1 Mh AL hMh hAL).2 (hR T hT1 Mh AR hMh hAR).2 hb₀ hbc (hCAL T hT1 Mh' hMh') (hCAR T hT1 Mh' hMh')
    (by positivity) (HilbertSchmidtEstimates.pow_bd Ucl m) (by positivity) (fun v => by
      have hx := hsub _ (hran (cwL _ Mh v)).1 (hran (cwL _ Mh v)).2
      have h := hC m _ hx.1 hx.2 (hPc.2.2 _)
      rw [q4_iter Ucl _ hUcl m]
      calc _ ≤ C * η ^ m * _ := h
        _ ≤ |C| * η ^ m * _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (norm_nonneg _))
  refine key.trans ?_
  rw [add_comm]
  exact add_le_add
    (q4_exp _ CAL CAR A T (by positivity) hA hT1 _ _ rfl rfl (HilbertSchmidtEstimates.hs_nonneg (hCAL T hT1 Mh' hMh'))
      (HilbertSchmidtEstimates.hs_nonneg (hCAR T hT1 Mh' hMh')))
    (q4_num C CL CR η T kL kR m hη hT1 _ _ rfl rfl (HilbertSchmidtEstimates.hs_nonneg (hL T hT1 Mh AL hMh hAL).2)
      (HilbertSchmidtEstimates.hs_nonneg (hR T hT1 Mh AR hMh hAR).2))

end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
namespace S
def L2ArchimedeanRestriction (d : LatticeDatumChoices E n) : UnitaryContinuousRep (A0 E n).ArchimedeanGLProduct := restrictUnitaryRep (L2A d) (UnitaryBaseChange.Glob.j1 d.g)
  ((UnitaryBaseChange.Glob.e d.g).symm.continuous.comp (continuous_id.prodMk continuous_const))
def aB {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i))
    (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (x : (A0 E n).ArchimedeanGLProduct) : ℂ := ∏ i, fk (w i) (B i) (x i)
def IsCuspidalProjection₂ (d : LatticeDatumChoices E n) (P : (L2A d).E →L[ℂ] (L2A d).E) : Prop :=
  (∀ v, P v ∈ cuspidalL2Submodule d) ∧ (∀ v ∈ cuspidalL2Submodule d, P v = v) ∧ ∀ v, v - P v ∈ (cuspidalL2Submodule d)ᗮ
end S
def CuspIso : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n),
  ∃ J : d.g.π.E →ₗᵢ[ℂ] (L2A d).E, (∀ v, v ∈ cuspidalL2Submodule d ↔ ∃ u, J u = v) ∧
    (∀ x u, J (d.g.π.ρ x u) = (L2A d).ρ x (J u)) ∧
    ∀ (I₀ : d.g.π.E ≃ₗᵢ[ℂ] d.g.π.E) (Iθ : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E),
      SimpleTraceFormula.IsCompositionOperator d.g.𝒩 d.g.hD d.g.θ I₀ → SimpleTraceFormula.IsCompositionOperator ∅ d.g.hD d.g.θ Iθ → ∀ u, J (I₀ u) = Iθ (J u)
def StrRed : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) →
    d.μG (Set.univ.pi s) = ∏ i, μ (s i)) →
  ∀ (δ : (A0 E n).I → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i))
  (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (Iθ : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E)
  (Pc A T : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (P0 : (L2A d).E →L[ℂ] (L2A d).E) (t : ℂ),
  (∀ i, Ker (w i) (B i)) → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ → SimpleTraceFormula.IsCompositionOperator ∅ d.g.hD d.g.θ Iθ → IsCuspidalProjection d Pc → S.IsCuspidalProjection₂ d P0 → opB d μ B φ A →
  (∀ c, T c = sIG d w (cwL _ Iθ.toContinuousLinearEquiv.toContinuousLinearMap (A (Pc c)))) → SimpleTraceFormula.HasTr T t →
  haveI := d.lgH; SimpleTraceFormula.HasTr (Iθ.toContinuousLinearEquiv.toContinuousLinearMap ∘L SimpleTraceFormula.Op (S.L2ArchimedeanRestriction d) d.μG (S.aB w B) ∘L
    SimpleTraceFormula.Op (L2f d) d.μf φ ∘L P0) t
def CuspTr' : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (i : M.Y →ₗ[ℂ] _) (I : Module.End ℂ M.Y) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) →
  UnitaryLift.Unr E → TwistedSetting (A0 E n) d.g (symP (n + 1) (A0 E n).I) (cfP l.hw) 1 (fun i g => (l.ξ i g).trace) →
  IsHarm d.g (cfP l.hw) 1 M i I →
  ∀ (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ)
    (Iθ : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E) (Pc A : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _),
    (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (B i)) → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ → SimpleTraceFormula.IsCompositionOperator ∅ d.g.hD d.g.θ Iθ → IsCuspidalProjection d Pc →
    opB d μ B (φ ∘ e0 E (n + 1)) A →
    ∀ T : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _,
      (∀ c, T c = sIG d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (cwL _ Iθ.toContinuousLinearEquiv.toContinuousLinearMap (A (Pc c)))) →
      ∀ t, SimpleTraceFormula.HasTr T t → t = SimpleTraceFormula.finiteRankTrace₃ (I * SimpleTraceFormula.opR d.g.μf M (φ ∘ e0 E (n + 1)))
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
section tr
variable {E1 E2 : Type} [NormedAddCommGroup E1] [InnerProductSpace ℂ E1] [CompleteSpace E1]
  [NormedAddCommGroup E2] [InnerProductSpace ℂ E2] [CompleteSpace E2]
theorem adj_J (J : E1 →ₗᵢ[ℂ] E2) (u : E1) :
    ContinuousLinearMap.adjoint J.toContinuousLinearMap (J u) = u := by
  refine ext_inner_right ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact J.inner_map_map u v
theorem trJ (N : SimpleTraceFormula.TraceCalculus) (J : E1 →ₗᵢ[ℂ] E2) (X P : E2 →L[ℂ] E2) (Y : E1 →L[ℂ] E1) (hP : ∀ v, ∃ u, P v = J u)
    (hXP : ∀ v, X v = X (P v)) (hXJ : ∀ u, X (J u) = J (Y u)) {t : ℂ} (h : SimpleTraceFormula.HasTr X t) : SimpleTraceFormula.HasTr Y t := by
  obtain ⟨huniq, -, -, -, -, -, -, hlast⟩ := N E2
  obtain ⟨c', h1, h2⟩ := hlast E1 J.toContinuousLinearMap (ContinuousLinearMap.adjoint J.toContinuousLinearMap) X t h
  have e1 : ContinuousLinearMap.adjoint J.toContinuousLinearMap ∘L X ∘L J.toContinuousLinearMap = Y := by
    ext u; simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [hXJ, adj_J]
  have e2 : J.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint J.toContinuousLinearMap ∘L X = X := by
    ext v; simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    obtain ⟨u, hu⟩ := hP v
    rw [hXP, hu, hXJ, adj_J]
  rw [e1] at h1; rw [e2] at h2
  rwa [huniq _ _ _ h h2]
end tr
section op
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H]
theorem op_J (π π' : LocalHarmonicAnalysis.UnitaryContinuousRep H) (J : π.E →ₗᵢ[ℂ] π'.E) (hJ : ∀ x u, J (π.ρ x u) = π'.ρ x (J u)) (μ : Measure H)
    (α : H → ℂ) (u : π.E) : J (SimpleTraceFormula.Op π μ α u) = SimpleTraceFormula.Op π' μ α (J u) := by
  by_cases h : Integrable α μ
  · simp only [SimpleTraceFormula.Op, dif_pos h]
    show J (∫ x, α x • π.ρ x u ∂μ) = ∫ x, α x • π'.ρ x (J u) ∂μ
    have := J.toContinuousLinearMap.integral_comp_comm (π.op_int h u)
    simp only [LinearIsometry.coe_toContinuousLinearMap] at this
    rw [← this]; simp [hJ]
  · simp [SimpleTraceFormula.Op, dif_neg h]
end op
end TwistedTraceFormula.S
end
end
section
open scoped InnerProductSpace ENNReal
open Filter Topology
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace HilbertSchmidtTransfer
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem hs_fin (A : V →L[ℂ] V) {b : ℝ} (hA : HilbertSchmidtNormSqLe A b) {ι : Type} (e : ι → V) (he : Orthonormal ℂ e)
    (t : Finset ι) : ∑ i ∈ t, ‖A (e i)‖ ^ 2 ≤ b := by
  classical
  obtain ⟨φ, hφ⟩ := exists_injective_nat t
  let e' : ℕ → V := Function.extend φ (fun x : t => e x.1) 0
  have he' : ∀ x : t, e' (φ x) = e x.1 := fun x => hφ.extend_apply _ _ x
  have key := hA (Finset.univ.image φ) e' (by
    intro j hj k hk
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hk
    rw [he', he', orthonormal_iff_ite.1 he x.1 y.1]
    by_cases h : x = y
    · subst h; simp
    · have h1 : x.1 ≠ y.1 := fun h' => h (Subtype.ext h')
      have h2 : φ x ≠ φ y := fun h' => h (hφ h')
      simp [h1, h2])
  rw [Finset.sum_image (fun x _ y _ h => hφ h)] at key
  simp only [he'] at key
  rw [← Finset.sum_coe_sort t (fun i => ‖A (e i)‖ ^ 2)]
  exact key

theorem parseval [CompleteSpace V] {ι : Type} (e : HilbertBasis ι ℂ V) (x : V) :
    HasSum (fun i => ‖⟪e i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := e.hasSum_inner_mul_inner x x
  have h2 : (fun i => ⟪x, e i⟫_ℂ * ⟪e i, x⟫_ℂ) = fun i => ((‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext i
    rw [← inner_conj_symm x (e i), RCLike.conj_mul]
    simp
  rw [h2, inner_self_eq_norm_sq_to_K] at h
  have h3 : ((‖x‖ : ℂ) ^ 2) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by simp
  erw [h3] at h
  exact Complex.hasSum_ofReal.1 h

theorem adj_fin [CompleteSpace V] {ι : Type} (e : HilbertBasis ι ℂ V) (A : V →L[ℂ] V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : Finset ι, ∑ i ∈ t, ‖A (e i)‖ ^ 2 ≤ b) (t : Finset ι) :
    ∑ i ∈ t, ‖ContinuousLinearMap.adjoint A (e i)‖ ^ 2 ≤ b := by
  set B := ContinuousLinearMap.adjoint A
  have s0 : Summable fun i => ‖A (e i)‖ ^ 2 := summable_of_sum_le (fun _ => by positivity) h
  have t0 : ∑' i, ‖A (e i)‖ ^ 2 ≤ b := s0.tsum_le_of_sum_le h
  let p : ι → ι → ℝ≥0∞ := fun i j => ENNReal.ofReal (‖⟪e j, A (e i)⟫_ℂ‖ ^ 2)
  have p1 : ∀ i, ∑' j, p i j = ENNReal.ofReal (‖A (e i)‖ ^ 2) := fun i => by
    have := parseval e (A (e i))
    rw [← this.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) this.summable]
  have p2 : ∀ j, ∑' i, p i j = ENNReal.ofReal (‖B (e j)‖ ^ 2) := fun j => by
    have := parseval e (B (e j))
    rw [← this.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) this.summable]
    refine tsum_congr fun i => ?_
    have : ‖⟪e j, A (e i)⟫_ℂ‖ = ‖⟪e i, B (e j)⟫_ℂ‖ := by
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
    simp only [p, this]
  have tot : ∑' j, ENNReal.ofReal (‖B (e j)‖ ^ 2) ≤ ENNReal.ofReal b := by
    simp only [← p2]
    rw [ENNReal.tsum_comm]
    simp only [p1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) s0]
    exact ENNReal.ofReal_le_ofReal t0
  have fin : ENNReal.ofReal (∑ i ∈ t, ‖B (e i)‖ ^ 2) ≤ ENNReal.ofReal b := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    exact (ENNReal.sum_le_tsum t).trans tot
  exact (ENNReal.ofReal_le_ofReal_iff hb).1 fin

theorem transfer {ι M : Type} [AddCommMonoid M] [TopologicalSpace M] {s : Set ι} {φ : s → ℕ}
    (hφ : Function.Injective φ) {F : ι → M} {F' : ℕ → M} (h1 : ∀ x : s, F' (φ x) = F x)
    (h0 : ∀ n, n ∉ Set.range φ → F' n = 0) (hs : ∀ i, i ∉ s → F i = 0) {c : M} (h : HasSum F c) :
    HasSum F' c := by
  refine (hφ.hasSum_iff h0).1 ?_
  have e1 : F' ∘ φ = F ∘ ((↑) : s → ι) := funext h1
  rw [e1]
  refine (Subtype.val_injective.hasSum_iff ?_).2 h
  intro i hi
  exact hs i (by simpa using hi)

theorem hasTr_of [CompleteSpace V] {ι : Type} (u w : ι → V) (T : V →L[ℂ] V) {a b : ℝ}
    (hu : ∀ t : Finset ι, ∑ i ∈ t, ‖u i‖ ^ 2 ≤ a) (hw : ∀ t : Finset ι, ∑ i ∈ t, ‖w i‖ ^ 2 ≤ b)
    (hT : ∀ v, HasSum (fun i => ⟪w i, v⟫_ℂ • u i) (T v)) :
    ∃ c, SimpleTraceFormula.HasTr T c ∧ ‖c‖ ≤ Real.sqrt a * Real.sqrt b := by
  classical
  have su : Summable fun i => ‖u i‖ ^ 2 := summable_of_sum_le (fun _ => by positivity) hu
  have sw : Summable fun i => ‖w i‖ ^ 2 := summable_of_sum_le (fun _ => by positivity) hw
  have sc : Summable fun i => ⟪w i, u i⟫_ℂ := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (su.add sw))
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (w i) (u i)
    nlinarith [sq_nonneg (‖w i‖ - ‖u i‖), sq_nonneg (‖w i‖ + ‖u i‖)]
  have bound : ‖∑' i, ⟪w i, u i⟫_ℂ‖ ≤ Real.sqrt a * Real.sqrt b := by
    refine le_of_tendsto ((continuous_norm.tendsto _).comp sc.hasSum) (Eventually.of_forall fun t => ?_)
    calc ‖∑ i ∈ t, ⟪w i, u i⟫_ℂ‖ ≤ ∑ i ∈ t, ‖u i‖ * ‖w i‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [mul_comm]; exact norm_inner_le_norm _ _)
      _ ≤ Real.sqrt (∑ i ∈ t, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ t, ‖w i‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (hu t)) (Real.sqrt_le_sqrt (hw t)) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
  refine ⟨_, ?_, bound⟩
  let s : Set ι := (Function.support fun i => ‖u i‖ ^ 2) ∪ Function.support fun i => ‖w i‖ ^ 2
  have cs : s.Countable := su.countable_support.union sw.countable_support
  have : Countable s := cs.to_subtype
  obtain ⟨φ, hφ⟩ := exists_injective_nat s
  let u' : ℕ → V := Function.extend φ (fun x : s => u x.1) 0
  let w' : ℕ → V := Function.extend φ (fun x : s => w x.1) 0
  have hu1 : ∀ x : s, u' (φ x) = u x.1 := fun x => hφ.extend_apply _ _ x
  have hw1 : ∀ x : s, w' (φ x) = w x.1 := fun x => hφ.extend_apply _ _ x
  have hu0 : ∀ n, n ∉ Set.range φ → u' n = 0 := fun n hn => by
    simp only [u']; rw [Function.extend_apply' _ _ _ (by simpa using hn)]; rfl
  have hw0 : ∀ n, n ∉ Set.range φ → w' n = 0 := fun n hn => by
    simp only [w']; rw [Function.extend_apply' _ _ _ (by simpa using hn)]; rfl
  have us : ∀ i, i ∉ s → u i = 0 := fun i hi => by
    by_contra h; exact hi (Or.inl (by simpa [Function.mem_support] using h))
  have ws : ∀ i, i ∉ s → w i = 0 := fun i hi => by
    by_contra h; exact hi (Or.inr (by simpa [Function.mem_support] using h))
  refine ⟨u', w', ?_, ?_, fun v => ?_, ?_⟩
  · exact (transfer hφ (F := fun i => ‖u i‖ ^ 2) (fun x => by simp [hu1])
      (fun n hn => by simp [hu0 n hn]) (fun i hi => by simp [us i hi]) su.hasSum).summable
  · exact (transfer hφ (F := fun i => ‖w i‖ ^ 2) (fun x => by simp [hw1])
      (fun n hn => by simp [hw0 n hn]) (fun i hi => by simp [ws i hi]) sw.hasSum).summable
  · exact transfer hφ (F := fun i => ⟪w i, v⟫_ℂ • u i) (fun x => by simp [hu1, hw1])
      (fun n hn => by simp [hu0 n hn]) (fun i hi => by simp [us i hi]) (hT v)
  · exact transfer hφ (F := fun i => ⟪w i, u i⟫_ℂ) (fun x => by simp [hu1, hw1])
      (fun n hn => by simp [hu0 n hn]) (fun i hi => by simp [us i hi]) sc.hasSum

end HilbertSchmidtTransfer

theorem traceClassOfHilbertSchmidt_holds : TraceClassOfHilbertSchmidt := by
  intro V _ _ _ L₀ R T L X a b κ hκ hL ha hb hX hT
  obtain ⟨w0, e, he⟩ := exists_hilbertBasis ℂ V
  have ha0 : 0 ≤ a := by simpa using ha ∅ (fun _ => 0) (by simp)
  have hb0 : 0 ≤ b := by simpa using hb ∅ (fun _ => 0) (by simp)
  have hLadj : L = ContinuousLinearMap.adjoint L₀ := (ContinuousLinearMap.eq_adjoint_iff L L₀).2 hL
  have on : Orthonormal ℂ e := e.orthonormal
  have hu : ∀ t, ∑ i ∈ t, ‖L (e i)‖ ^ 2 ≤ a := by
    rw [hLadj]; exact HilbertSchmidtTransfer.adj_fin e L₀ ha0 (HilbertSchmidtTransfer.hs_fin L₀ ha e on)
  set S : V →L[ℂ] V := X.comp R with hS
  have hS0 : ∀ t, ∑ i ∈ t, ‖S (e i)‖ ^ 2 ≤ κ ^ 2 * b := fun t => by
    have h1 : ∑ i ∈ t, ‖S (e i)‖ ^ 2 ≤ ∑ i ∈ t, κ ^ 2 * ‖R (e i)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hX _) 2
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (HilbertSchmidtTransfer.hs_fin R hb e on t) (sq_nonneg κ))
  have hw := HilbertSchmidtTransfer.adj_fin e S (mul_nonneg (sq_nonneg κ) hb0) hS0
  obtain ⟨c, hc, hcb⟩ := HilbertSchmidtTransfer.hasTr_of (fun i => L (e i)) (fun i => ContinuousLinearMap.adjoint S (e i)) T hu hw
    (fun v => by
      have h1 := L.hasSum (e.hasSum_repr (S v))
      have h2 : T v = L (S v) := hT v
      have h3 : (fun i => ⟪ContinuousLinearMap.adjoint S (e i), v⟫_ℂ • L (e i)) =
          fun i => L (e.repr (S v) i • e i) := by
        funext i
        rw [map_smul, e.repr_apply_apply, ContinuousLinearMap.adjoint_inner_left]
      rw [h2, h3]
      exact h1)
  refine ⟨c, hc, hcb.trans_eq ?_⟩
  rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]
  ring

end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
namespace S
theorem cuspTrW_of (h : CuspTr') : CuspTrW := by
  intro E _ _ n d l M i I μ hμ hprod hU hSet hHarm B φ Iθ Pc A T hB hφ hI hPc hA hT
  exact h E n d l M i I μ hμ hprod hU hSet hHarm B φ Iθ Pc A hB hφ hI hPc hA T hT
end S
end TwistedTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula
def SpecOf : Prop := C1 → AbsAsm → MeasFac → HeckeBd → C.TruncatedIntegralHomotopyEstimateCompact → C.TruncatedIntegralAsymptConstOneRate → C.TruncationEqOneOnCompact →
  (∀ N, C.LocLem' (N := N)) → (∀ N, C.ConstantTermIsLevelData (N := N)) → (∀ N, C.ConstantTermsCompose (N := N)) → (∀ N, C.DivJ' (N := N)) →
  (∀ N, EulerPoincareHomotopy (N := N)) → (∀ N, ChainMapKernelAlgebra (N := N)) → (∀ N, L1Conv (N := N)) → (∀ N, SPk (N := N)) → GelfandInvariantHighestWeight → C4b →
  C.DegreeSupermodularNorthcott → (∃ χ, C.IsCutoffProfile χ) →
  (∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ), UnitaryTraceFormula.GeoAt (A0 E n) ∧ EllipticOrbitsProperAt (A0 E n) ∧ FinAt (A0 E n)) →
  EulerPoincareLefschetz → TwistedTraceIdentityCMField
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N S
attribute [local instance] complexPlaceLinearOrder
theorem cuspIso : CuspIso := fun E _ _ n d =>
  ⟨UnitaryTraceFormula.InvolutionCommutation.J d.g.hD, fun v => UnitaryTraceFormula.InvolutionCommutation.J_mem d.g.hD v, fun x u => UnitaryTraceFormula.InvolutionCommutation.J_ρ d.g.hD x u,
    fun I₀ Iθ h₀ hθ u => UnitaryTraceFormula.InvolutionCommutation.J_θ d.g.hD d.g.aut I₀ Iθ h₀ hθ u⟩
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.InvariantMultiplierCommutation
open UnitaryBaseChange UnitaryTraceFormula LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N TwistedTraceFormula TwistedTraceFormula.S
attribute [local instance] complexPlaceLinearOrder
def InvariantTwistIntertwinerIdentity : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n),
  ∃ Iθ : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E, SimpleTraceFormula.IsCompositionOperator ∅ d.g.hD d.g.θ Iθ ∧
    ∀ (F : d.g.H → ℝ) (M : (L2A d).E →L[ℂ] (L2A d).E), Measurable F → (∀ x, F (d.g.θ x) = F x) →
      (∀ γ ∈ d.g.Γ, ∀ x, F (γ * x) = F x) → IsMul d F M → ∀ v, M (Iθ v) = Iθ (M v)
theorem twistingIsometryFacts' : InvariantTwistIntertwinerIdentity := fun E _ _ n d =>
  (SimpleTraceFormula.SimpleTraceFormulaKernel.exI d.g.hD (aut_empty_of_aut d.g.aut)).imp fun I hI =>
    ⟨hI, fun F M _ hθ hΓ hM v => comm d.g.hD (aut_empty_of_aut d.g.aut) hI hM hθ hΓ v⟩
end UnitaryTraceFormula.InvariantMultiplierCommutation
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula SymplecticTransfer EisensteinContinuation.N S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
namespace S
open UnitaryBaseChange.HarmonicModuleAction
theorem hasTrace_of_intertwine_triple_comp {E1 E2 : Type} [NormedAddCommGroup E1] [InnerProductSpace ℂ E1] [CompleteSpace E1]
    [NormedAddCommGroup E2] [InnerProductSpace ℂ E2] [CompleteSpace E2] (J : E1 →ₗᵢ[ℂ] E2)
    (A1 A2 A3 P : E2 →L[ℂ] E2) (Y1 Y2 Y3 Y : E1 →L[ℂ] E1) (hP : ∀ v, ∃ u, P v = J u) (hPJ : ∀ u, P (J u) = J u)
    (h1 : ∀ u, A1 (J u) = J (Y1 u)) (h2 : ∀ u, A2 (J u) = J (Y2 u)) (h3 : ∀ u, A3 (J u) = J (Y3 u))
    (hY : ∀ u, Y1 (Y2 (Y3 u)) = Y u) {t : ℂ} (h : SimpleTraceFormula.HasTr (A1 ∘L A2 ∘L A3 ∘L P) t) : SimpleTraceFormula.HasTr Y t := by
  refine trJ SimpleTraceFormula.traceCalculus_holds J _ P Y hP (fun v => ?_) (fun u => ?_) h
  · obtain ⟨u, hu⟩ := hP v
    simp only [ContinuousLinearMap.comp_apply, hu, hPJ]
  · simp only [ContinuousLinearMap.comp_apply, hPJ, h3, h2, h1, hY]
theorem op_J' {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (π π' : LocalHarmonicAnalysis.UnitaryContinuousRep H)
    (J : π.E →ₗᵢ[ℂ] π'.E) (hJ : ∀ x u, J (π.ρ x u) = π'.ρ x (J u)) (μ : Measure H) {α : H → ℂ}
    (h : Integrable α μ) (u : π.E) : J (π.op μ h u) = SimpleTraceFormula.Op π' μ α (J u) := by
  rw [← op_J π π' J hJ μ α u, SimpleTraceFormula.Op, dif_pos h]
theorem M0_one {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Group Gf] [TopologicalSpace Gf]
    [MeasurableSpace Gf] (g : Glob G Gf) (I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E) (z : g.π.E) : M0 1 I₀ z = I₀ z := by
  show I₀ ((g.π.ρ (g.j1 1)) z) = I₀ z
  rw [map_one, map_one]; rfl
set_option maxHeartbeats 800000 in
theorem trCusp (d : LatticeDatumChoices E n) (J : d.g.π.E →ₗᵢ[ℂ] (L2A d).E) (hJr : ∀ v, v ∈ cuspidalL2Submodule d ↔ ∃ u, J u = v)
    (hJe : ∀ x u, J (d.g.π.ρ x u) = (L2A d).ρ x (J u)) (I₀ : d.g.π.E ≃ₗᵢ[ℂ] d.g.π.E)
    (Iθ : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E) (hJI : ∀ u, J (I₀ u) = Iθ (J u)) (a : (A0 E n).ArchimedeanGLProduct → ℂ)
    (hφi : Integrable a d.g.μG) (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) (P0 : (L2A d).E →L[ℂ] (L2A d).E)
    (hP0 : IsCuspidalProjection₂ d P0) {t : ℂ} :
    haveI := d.lgH; haveI := d.lgF; SimpleTraceFormula.HasTr (Iθ.toContinuousLinearEquiv.toContinuousLinearMap ∘L SimpleTraceFormula.Op (L2ArchimedeanRestriction d) d.μG a ∘L
      SimpleTraceFormula.Op (L2f d) d.μf φ ∘L P0) t → SimpleTraceFormula.HasTr ((M0 1 I₀ ∘L SecondFactorIntegratedOperator d.g φ) ∘L d.g.π1.op d.g.μG hφi) t := by
  haveI := d.lgH; haveI := d.lgF
  intro h
  have hM : ∀ z, M0 1 I₀ z = I₀ z := M0_one d.g I₀
  refine hasTrace_of_intertwine_triple_comp J Iθ.toContinuousLinearEquiv.toContinuousLinearMap (SimpleTraceFormula.Op (L2ArchimedeanRestriction d) d.μG a) (SimpleTraceFormula.Op (L2f d) d.μf φ) P0 I₀.toContinuousLinearEquiv.toContinuousLinearMap (d.g.π1.op d.g.μG hφi) (SecondFactorIntegratedOperator d.g φ) ((M0 1 I₀ ∘L SecondFactorIntegratedOperator d.g φ) ∘L d.g.π1.op d.g.μG hφi)
    (fun v => by obtain ⟨u, hu⟩ := (hJr _).1 (hP0.1 v); exact ⟨u, hu.symm⟩)
    (fun u => hP0.2.1 _ ((hJr _).2 ⟨u, rfl⟩)) (fun u => (hJI u).symm) (fun u => ?_)
    (fun u => (op_J (d.g.π.comp d.g.j2 (cont_j2 d.g)) (L2f d) J (fun x u => hJe _ u) d.μf φ u).symm) (fun u => ?_) h
  · exact (op_J' d.g.π1 (L2ArchimedeanRestriction d) J (fun x u => hJe _ u) d.g.μG hφi u).symm
  · show I₀ (d.g.π1.op d.g.μG hφi (SecondFactorIntegratedOperator d.g φ u)) = M0 1 I₀ (SecondFactorIntegratedOperator d.g φ (d.g.π1.op d.g.μG hφi u))
    exact (congrArg I₀ (op_comm_Bf d.g hφi (fint d.g hf) u)).trans (hM _).symm
end S
end TwistedTraceFormula
end
end
