import Gln.Functoriality.TensorProducts.Statements.IntermediateStatements
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.ConeSections
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.StripBounds
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.J
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open UnitaryWhittaker.SectionKernelFamily (LL Fa Fl)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
section defs
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
abbrev RightConvolutionAction₂ (ν : Measure (ArchimedeanGL₃ K m)) (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) (f : ArchimedeanGL₃ K m → ℂ) : ArchimedeanGL₃ K m → ℂ := RightConvolution₃ ν (fun x => a (rI x)) f
def IsBlockSection (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ) (c : Par K m) (f : ArchimedeanGL₃ K m → ℂ) : Prop :=
  Sect e l (bp k c) f ∧ Blk k f
def IsMaximalCompactFinite (f : ArchimedeanGL₃ K m → ℂ) : Prop := IsRightTranslationFinite (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)) f
def IsKFiniteBlockSection (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ) (c : Par K m) (f : ArchimedeanGL₃ K m → ℂ) : Prop :=
  IsBlockSection e l k c f ∧ IsMaximalCompactFinite f
def Inv (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) : Prop := ∀ κ ∈ ArchimedeanMaximalCompactGL K m, ∀ M, a (rI κ⁻¹ * M * rI κ) = a M
def Law {ι : Type} [Fintype ι] (M : ArchimedeanGL₃ K m → ι → ι → ℂ) (h : ι → ArchimedeanGL₃ K m → ℂ) : Prop :=
  ∀ κ ∈ ArchimedeanMaximalCompactGL K m, ∀ i g, h i (g * κ) = ∑ j, M κ i j * h j g
abbrev FlatTwist₂ (k : RP K → Fin m → ℕ) (c c' : Par K m) (f : ArchimedeanGL₃ K m → ℂ) : ArchimedeanGL₃ K m → ℂ := Fl f (bp k c) (bp k c')
def Exp (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ) (c : Par K m) (X : Par K m → ArchimedeanGL₃ K m → ℂ) : Prop :=
  ∃ (s : ℕ) (η : Fin s → ArchimedeanGL₃ K m → ℂ) (q : Fin s → Par K m → ℂ), (∀ j, IsKFiniteBlockSection e l k c (η j) ∧ Differentiable ℂ (q j)) ∧
    ∀ c' g, X c' g = ∑ j, q j c' * FlatTwist₂ k c c' (η j) g
structure Raw (W0 : Par K m → ArchimedeanGL₃ K m → ℂ) : Prop where
  hd : ∀ g, Differentiable ℂ fun μ => W0 μ g
  hm : ∀ μ, Measurable (W0 μ)
  hb : ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖W0 μ g‖ ≤ C * ht g ^ N
structure Nrm (k : RP K → Fin m → ℕ) (Θ J₀ Je : Par K m → ℂ) (c₁ : Par K m) : Prop where
  th : Differentiable ℂ Θ
  j0 : DifferentiableOn ℂ J₀ (BlockParameterCone₂ (0 : RP K → Fin m → ℕ))
  je : DifferentiableOn ℂ Je (BlockParameterCone₂ k)
  ej : ∀ c', bp k c' ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ) → Je c' = J₀ (bp k c')
  c1 : bp k c₁ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)
  t1 : Θ (bp k c₁) ≠ 0
  j1 : J₀ (bp k c₁) ≠ 0
def Lead (lN : Measure (ArchUnipotent K m)) (ν : Measure (ArchimedeanGL₃ K m)) (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ)
    (c : Par K m) (W : ArchimedeanGL₃ K m → ℂ) : Prop :=
  ∃ (Vv : ℂ → ArchimedeanGL₃ K m → ℂ) (r : ℕ) (t : ℂ) (V : Par K m → ArchimedeanGL₃ K m → ℂ) (O : Set (Par K m)) (cs : Par K m),
    UnitaryWhittaker.ArchimedeanZetaAssembly.FT Vv ∧ Vv 0 = W ∧ t ≠ 0 ∧ EntireWhittakerFamily₂ lN ν e l 0 V ∧ (∀ (τ : ℂ) g, V (bp k (c + τ • (cs - c))) g = τ ^ r * t * Vv τ g) ∧
    IsOpen O ∧ cs ∈ O ∧ (∀ c' ∈ O, ∀ i, (∀ w, |((cn k c').1 w i).re| < 1 / 8) ∧ ∀ w, |(c'.2 w i).re| < 1 / 8) ∧ ∀ c' ∈ O, HasSharpGauge₃ (cn k c') (V (bp k c'))
end defs
def ForAllArchimedeanData₂ (P : ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), (RP K → Fin m → ℕ) → (CP K → Fin m → ℤ) → (RP K → Fin m → ℕ) →
    Par K m → Measure (ArchUnipotent K m) → Measure (ArchimedeanGL₃ K m) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) e l k c (lN : Measure (ArchUnipotent K m)) (ν : Measure (ArchimedeanGL₃ K m)),
    lN.IsHaarMeasure → ν.IsHaarMeasure → IsDiscreteSeriesBlockData k → BlockParityCondition e k → P K m e l k c lN ν
def ArchimedeanTheoremForLeadingTerms : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) e l (k : RP K → Fin (n + 1) → ℕ) (c : Par K (n + 1))
  (lN : Measure (ArchUnipotent K (n + 1))) (ν : Measure (ArchimedeanGL₃ K (n + 1))) (𝒲 : Set (ArchimedeanGL₃ K (n + 1) → ℂ)), 0 < n → lN.IsHaarMeasure → ν.IsHaarMeasure →
  IsDiscreteSeriesBlockData k → BlockParityCondition e k → (∀ W ∈ 𝒲, ∃ W₀ x, Lead lN ν e l k c W₀ ∧ W = fun g => W₀ (eI K (n + 1) * g * x)) → ArchT e l k c 𝒲
def NormalisedKernelFamiliesExist : Prop := ForAllArchimedeanData₂ fun K _ _ m e l k c lN ν => 0 < m → ∃ Θ J₀ Je c₁, Nrm k Θ J₀ Je c₁ ∧ (∃ f, IsBlockSection e l k c₁ f ∧ Jac lN f ≠ 0) ∧
  ∀ a F, (LL K m).Test a → Fa F → (∀ μ, Sect e l μ (F μ)) → ∃ W0, Raw W0 ∧
    ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), ∀ g, W0 μ g * J₀ μ = Θ μ * Jac lN (RightConvolutionAction₂ ν a (F μ)) g
def WfG : Prop := ForAllArchimedeanData₂ fun K _ _ m e l k c lN ν => ∀ Θ J₀ Je c₁ (A W0 : Par K m → ArchimedeanGL₃ K m → ℂ) b, Nrm k Θ J₀ Je c₁ → Fa A →
  (∀ μ, Sect e l μ (A μ)) → (∀ c', Blk k (A (bp k c'))) → Raw W0 →
  (∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), ∀ g, W0 μ g * J₀ μ = Θ μ * Jac lN (A μ) g) → (LL K m).Test b →
  EntireWhittakerFamily₂ lN ν e l 0 (fun μ => RightConvolutionAction₂ ν b (W0 μ)) ∧ (∀ c' ∈ BlockParameterCone₂ k, Je c' ≠ 0 → HasSharpGauge₃ (cn k c') (RightConvolutionAction₂ ν b (W0 (bp k c')))) ∧
  ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), ∀ g, RightConvolutionAction₂ ν b (W0 μ) g * J₀ μ = Θ μ * Jac lN (RightConvolutionAction₂ ν b (A μ)) g
def InvariantApproximateIdentitiesExist : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (ν : Measure (ArchimedeanGL₃ K m)), ν.IsHaarMeasure →
  ∀ (I : Type) [Finite I] (f : I → ArchimedeanGL₃ K m → ℂ) (δ : ℝ), (∀ i, Continuous (f i)) → 0 < δ →
  ∃ a, (LL K m).Test a ∧ Inv a ∧ ∀ i, ‖RightConvolutionAction₂ ν a (f i) 1 - f i 1‖ ≤ δ
def SectionTuplesFiniteDim : Prop := ForAllArchimedeanData₂ fun K _ _ m e l k c lN ν =>
  (∀ (ι : Type) [Fintype ι] (M : ArchimedeanGL₃ K m → ι → ι → ℂ), ∃ (s : ℕ) (η : Fin s → ι → ArchimedeanGL₃ K m → ℂ) (p : Fin s → (ι → ℂ) →L[ℂ] ℂ),
    (∀ j, Law M (η j) ∧ ∀ i, IsKFiniteBlockSection e l k c (η j i)) ∧ (∀ j j', p j (fun i => η j' i 1) = if j = j' then 1 else 0) ∧
    ∀ h, Law M h → (∀ i, IsBlockSection e l k c (h i)) → ∀ i g, h i g = ∑ j, p j (fun i => h i 1) * η j i g) ∧
  ∀ f, IsKFiniteBlockSection e l k c f → ∃ (s : ℕ) (M : ArchimedeanGL₃ K m → Fin s → Fin s → ℂ) (h : Fin s → ArchimedeanGL₃ K m → ℂ) (x : Fin s → ℂ),
    Law M h ∧ (∀ i, IsKFiniteBlockSection e l k c (h i)) ∧ ∀ g, f g = ∑ i, x i * h i g
def RepEx : Prop := ForAllArchimedeanData₂ fun K _ _ m e l k c lN ν => ∀ f, IsKFiniteBlockSection e l k c f → ∃ (D : Par K m → ℂ) (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) (F : Par K m → ArchimedeanGL₃ K m → ℂ),
  Differentiable ℂ D ∧ D c ≠ 0 ∧ (LL K m).Test a ∧ Inv a ∧ Fa F ∧ (∀ μ, Sect e l μ (F μ)) ∧ (∀ c', Blk k (F (bp k c'))) ∧
  IsKFiniteBlockSection e l k c (RightConvolutionAction₂ ν a (F (bp k c))) ∧ ∀ c' g, RightConvolutionAction₂ ν a (RightConvolutionAction₂ ν a (F (bp k c'))) g = D c' * FlatTwist₂ k c c' f g
def FlatFamilyFiniteDimExpansion : Prop := ForAllArchimedeanData₂ fun K _ _ m e l k c lN ν => ∀ f a, IsKFiniteBlockSection e l k c f → (LL K m).Test a → Inv a →
  Exp e l k c (fun c' => RightConvolutionAction₂ ν a (FlatTwist₂ k c c' f)) ∧ ∀ X, Exp e l k c fun c' => RightConvolutionAction₂ ν ((LL K m).dv X 0 a) (FlatTwist₂ k c c' f)
def KfNz : Prop := ForAllArchimedeanData₂ fun K _ _ m e l k c lN ν => bp k c ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ) → ∀ f, IsBlockSection e l k c f → Jac lN f ≠ 0 →
  ∃ f', IsKFiniteBlockSection e l k c f' ∧ Jac lN f' ≠ 0
def JacquetLeadingTermExists : Prop := ForAllArchimedeanData₂ fun K _ _ m e l k c lN ν => 0 < m → ∃ J : (ArchimedeanGL₃ K m → ℂ) →ₗ[ℂ] (ArchimedeanGL₃ K m → ℂ), (∃ f, IsKFiniteBlockSection e l k c f ∧ J f ≠ 0) ∧
  ∀ f, IsKFiniteBlockSection e l k c f → Lead lN ν e l k c (J f) ∧ (∀ κ ∈ ArchimedeanMaximalCompactGL K m, J (SymplecticTransfer.rt κ f) = SymplecticTransfer.rt κ (J f)) ∧
    ∀ X : (LL K m).g, ∃ f', (∀ g, HasDerivAt (fun t => f (g * (LL K m).ex X t)) (f' g) 0) ∧
      ∀ g, HasDerivAt (fun t => J f (g * (LL K m).ex X t)) (J f' g) 0
def RealLocalBlockModule {m : ℕ} (e k : Fin m → ℕ) (u : Fin m → ℂ) : Set (GL (Fin m) ℝ → ℂ) :=
  {f | f ∈ principalSeriesKFinite (fun i => chR (e i) (u i)) ∧ ∀ i j : Fin m, 0 < k i → j.val = i.val + 1 → AutomorphicRepresentationsGL.Loc.Four i j (k i) f}
def StdLoc : Prop := ∀ (m : ℕ) (e k : Fin m → ℕ) (c : Fin m → ℂ), UnitaryWhittaker.GammaStripBound.HasDisjointPairBlocksAt k →
  (∀ i j : Fin m, 0 < k i → j.val = i.val + 1 → (e i + e j + k i + 1) % 2 = 0) → (Antitone fun i => (c (st k i)).re) →
  ArchimedeanWeilGroup.IsStandardRealParameter (fun M => M = RealLocalBlockModule e k (UnitaryWhittaker.GammaStripBound.bq k c)) (blockRealParameter e k c)
def Split : Prop := ForAllArchimedeanData₂ fun K _ _ m e l k c lN ν =>
  ∀ (P : RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)) (Q : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ)),
  (∀ w, (P w).carrier = RealLocalBlockModule (e w) (k w) ((bp k c).1 w)) → (∀ w, (Q w).carrier = principalSeriesKFinite fun i => chC (l w i) (c.2 w i)) →
  ∀ f, f ∈ ArchimedeanTensorSubmodule P Q ↔ IsKFiniteBlockSection e l k c f
def ExpansionsOfApproximateIdentities : Prop := InvariantApproximateIdentitiesExist → SectionTuplesFiniteDim → RepEx ∧ FlatFamilyFiniteDimExpansion
def JacquetLeadingTermOfKernelFamilies : Prop := NormalisedKernelFamiliesExist → WfG → RepEx → FlatFamilyFiniteDimExpansion → KfNz → JacquetLeadingTermExists
def SplittingOfFiniteDimExpansion : Prop := RepEx → Split
def JacquetStandardMapOfLeadingTerm : Prop := ArchimedeanTheoremForLeadingTerms → JacquetLeadingTermExists → StdLoc → Split → JacquetMapOnStandardModule
end FontaineMazurTheory.J
