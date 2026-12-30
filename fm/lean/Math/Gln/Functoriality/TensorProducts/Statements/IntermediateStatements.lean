import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ConjugateFields
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Basic
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.BlockUnipotent
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreFinite
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Descent
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.FrobeniusReciprocity
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.MonicPolynomialFactors
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Gln.Functoriality.TensorProducts.Statements.TensorProducts
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam HasLocallyUniformModerateGrowth GLFiniteAdeles)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open BaseChangeAndInduction (CD ccM lch UH MeromorphicEq)
open AutomorphicTensorProduct (ψv)
open TotallyRealFunctoriality (WhittakerFamily TpA)
open ArchimedeanWhittakerTheory.R (IsDiscreteSeriesBlockData bp cn cZ Str)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC invArchLFactorOfParameters ArchEntireContinuation IAb NiceX CriticalStripHolomorphy)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule HasSubquotientSatakeParameter StdAt AtI famC InIndI)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
section arch
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def archimedeanPureTensor (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (g : ArchimedeanGL₃ K m) : ℂ := (∏ w, f w (g.1 w)) * ∏ w, f' w (g.2 w)
def ArchimedeanTensorSubmodule (P : RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)) (Q : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ)) : Submodule ℂ (ArchimedeanGL₃ K m → ℂ) :=
  Submodule.span ℂ {F | ∃ f f', (∀ w, f w ∈ P w) ∧ (∀ w, f' w ∈ Q w) ∧ F = archimedeanPureTensor f f'}
def Der {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin m) 𝕜 →* RamanujanSelberg.GK K m) (X : Matrix (Fin m) (Fin m) 𝕜) (W W' : ArchimedeanGL₃ K m → ℂ) : Prop :=
  ∀ g, HasDerivAt (fun t : ℝ => W (g * (j (matrixExpGL X t)).1)) (W' g) 0
structure JMap (M : Submodule ℂ (ArchimedeanGL₃ K m → ℂ)) (𝒲 : Set (ArchimedeanGL₃ K m → ℂ)) (J : (ArchimedeanGL₃ K m → ℂ) →ₗ[ℂ] (ArchimedeanGL₃ K m → ℂ)) : Prop where
  mem : ∀ F ∈ M, J F ∈ 𝒲
  kk : ∀ F ∈ M, ∀ κ ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K m, J (rt κ F) = rt κ (J F)
  lie : AtI (K := K) (n := m) fun _ _ j => ∀ X, ∀ F ∈ M, Der j X (J F) (J (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F))
  ne : ∃ F ∈ M, J F ≠ 0
def Ord (k : RP K → Fin m → ℕ) (c : ArchimedeanWhittakerTheory.Par K m) : Prop :=
  (∀ w, Antitone fun i => ((cn k c).1 w i).re) ∧ ∀ w, Antitone fun i => (c.2 w i).re
def HasSmallRealParts (b : ℝ) (k : RP K → Fin m → ℕ) (c : ArchimedeanWhittakerTheory.Par K m) : Prop := ∀ i, (∀ w, |((cn k c).1 w i).re| < b) ∧ ∀ w, |(c.2 w i).re| < b
def ArchT (e : RP K → Fin (n + 1) → ℕ) (l : CP K → Fin (n + 1) → ℤ) (k : RP K → Fin (n + 1) → ℕ) (c : ArchimedeanWhittakerTheory.Par K (n + 1))
    (𝒲 : Set (ArchimedeanGL₃ K (n + 1) → ℂ)) : Prop := ∀ ρ : Cusp K (Fin n), ρ.Unitary →
  ∃ (e' : RP K → Fin n → ℕ) (l' : CP K → Fin n → ℤ) (k' : RP K → Fin n → ℕ) (c' : ArchimedeanWhittakerTheory.Par K n) (a a' : ℂ → ℂ), IsDiscreteSeriesBlockData k' ∧ BlockParityCondition e' k' ∧
  (∀ v, ρ.parR v = blockRealParameter (e' v) (k' v) (c'.1 v)) ∧ (∀ v, ρ.parC v = prC (l' v) (c'.2 v)) ∧
  MeromorphicEq (fun s => a s / a' s) (ArchimedeanWhittakerTheory.TateGammaProduct e l (bp k c) e' l' (bp k' c')) ∧ ArchEntireContinuation 𝒲 ρ a a' ∧ Differentiable ℂ a ∧ Differentiable ℂ a' ∧
  (∀ s, Str 0 ⊤ s (cn k c) (cn k' c') → a s ≠ 0) ∧ (∀ s, Str ⊥ 1 s (cn k c) (cn k' c') → a' s ≠ 0) ∧
  ∀ s, analyticOrderAt a s = analyticOrderAt
    (invArchLFactorOfParameters (fun w => blockRealParameter (e w) (k w) (c.1 w)) ρ.parR (fun w => prC (l w) (c.2 w)) ρ.parC) s
end arch
section fin
variable {k : Fld} [NumberField k] {n N : ℕ}
structure StandardModuleDatum (S : Finset (AutomorphicTensorProduct.Pl k)) (N : ℕ) where
  φ : CD S N
  β : ∀ v : AutomorphicTensorProduct.Pl k, SymplecticTransfer.Blocks N
  Δ : ∀ (v : AutomorphicTensorProduct.Pl k) (i : Fin (β v).r), Rp (GLv ((β v).B i) v)
  lt : ∀ v ∉ S, IsLanglandsType (β v) (Δ v)
  cls : ∀ v ∉ S, φ.D v = Finset.univ.val.map fun i => cl (x := ptV k v) (Δ v i)
variable {S : Finset (AutomorphicTensorProduct.Pl k)}
def StandardModuleDatum.LocalStandardModule (d : StandardModuleDatum S N) (v : AutomorphicTensorProduct.Pl k) : Rp (GLv (Fin N) v) := parabolicProduct (d.β v) (d.Δ v)
def StandardModuleDatum.P (d : StandardModuleDatum S N) : LocalFunctionSpaces S N := fun v => Submodule.span ℂ (Wh (d.LocalStandardModule v.1) (ψv v.1))
def StandardModuleDatum.par (d : StandardModuleDatum S N) (v : AutomorphicTensorProduct.Pl k) : WeilDeligneTheory.Par (ptV k v) := ∑ i, rec' (ptV k v) _ (d.Δ v i)
structure ConverseTheoremStandardData (k : Fld) [NumberField k] (n : ℕ) where
  S : Finset (AutomorphicTensorProduct.Pl k)
  t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n
  d : StandardModuleDatum S (n + 1)
  ω : Hecke k
  𝒲 : Set (ArchimedeanGL₃ k (n + 1) → ℂ)
  x₀ : ℝ
  hn : 2 ≤ n
  ne : S.Nonempty
  uh : UH ω
  cc : ∀ v ∉ S, ccM ((d.φ.D v).bind supp) = lch ω v
  fam : WhittakerFamily ω 𝒲
  nice : NiceX t d.φ 𝒲 x₀
structure EquivariantAutomorphicBilinearMap (S : Finset (AutomorphicTensorProduct.Pl k)) (𝒲 : Set (ArchimedeanGL₃ k N → ℂ)) (P : LocalFunctionSpaces S N)
    (T : (ArchimedeanGL₃ k N → ℂ) → (GLFiniteAdeles k N → ℂ) →ₗ[ℂ] Fa k N) : Prop where
  add : ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, W + W' ∈ 𝒲 → ∀ ξ ∈ Pif P, T (W + W') ξ = T W ξ + T W' ξ
  smul : ∀ (c : ℂ), ∀ W ∈ 𝒲, c • W ∈ 𝒲 → ∀ ξ ∈ Pif P, T (c • W) ξ = c • T W ξ
  au : ∀ W ∈ 𝒲, ∀ ξ ∈ Pif P, RankinSelbergTheory.Au (T W ξ) ∧ HasLocallyUniformModerateGrowth (T W ξ) ∧ ∃ U : Subgroup (GF k N), IsOpen (U : Set (GF k N)) ∧ RankinSelbergTheory.Fix U (T W ξ)
  inf : ∀ W ∈ 𝒲, ∀ ξ ∈ Pif P, ∀ x, T (rt x W) ξ = rt ((x, 1) : RamanujanSelberg.GK k N) (T W ξ)
  fin : ∀ W ∈ 𝒲, ∀ ξ ∈ Pif P, ∀ h ∈ FiniteAdelicGLAwayFrom S N, T W (rt h ξ) = rt ((1, h) : RamanujanSelberg.GK k N) (T W ξ)
  der : AtI (K := k) (n := N) fun _ _ j => ∀ X, ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, Der j X W W' → ∀ ξ ∈ Pif P, ∀ g,
    HasDerivAt (fun t : ℝ => T W ξ (g * j (matrixExpGL X t))) (T W' ξ g) 0
  ne : ∀ W ∈ 𝒲, W ≠ 0 → ∃ ξ ∈ Pif P, T W ξ ≠ 0
def HasOff (S : Finset (AutomorphicTensorProduct.Pl k)) (W V : Submodule ℂ (Fa k N)) (ψ : TotallyRealAndCMFunctoriality.Fam k) : Prop :=
  (∀ v ∉ S, ∃ ρ : Rp (GLv (Fin N) v), ρ.Good ∧ IsSubquotientLocalComponent W V v ρ.π ∧ rec' (ptV k v) _ ρ = ψ.fin v) ∧ ∀ w, StdAt W V w ψ.re ψ.co
end fin
def StandardModuleConverseTheorem : Prop := SupercuspidalCorrespondenceExists → AutomorphicTensorProduct.In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : ConverseTheoremStandardData k n), LocFam D.d.P ∧ ∃ T, EquivariantAutomorphicBilinearMap D.S D.𝒲 D.d.P T
def JacquetMapOnStandardModule : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) e l (k : RP K → Fin (n + 1) → ℕ) (c : ArchimedeanWhittakerTheory.Par K (n + 1))
  (ω : Hecke K), 0 < n → ArchimedeanWhittakerTheory.UHe ω → IsDiscreteSeriesBlockData k → BlockParityCondition e k → Ord k c →
  (∀ z : IdeleGroup₃ K, (ω.χ (z.1, 1) : ℂ) = cZ e l (bp k c) z) →
  ∃ (P : RP K → Submodule ℂ (GL (Fin (n + 1)) ℝ → ℂ)) (Q : CP K → Submodule ℂ (GL (Fin (n + 1)) ℂ → ℂ)) (𝒲 : _) (J : _),
    (∀ w, IsStandardRealParameter (fun M => M = (P w).carrier) (blockRealParameter (e w) (k w) (c.1 w))) ∧ (∀ w, IsStandardComplexParameter (fun M => M = (Q w).carrier) (prC (l w) (c.2 w))) ∧
    WhittakerFamily (n := n) ω 𝒲 ∧ JMap (ArchimedeanTensorSubmodule P Q) 𝒲 J ∧ ArchT e l k c 𝒲
def BlkEx : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (re : RP K → RealParameter₃) (co : CP K → ComplexParameter₄) (b : ℝ),
  (∀ w, SymmetricPowerDeduction.Loc.parameterDim (l := WeilDeligneTheory.locR) (re w) = m ∧ ∀ a ∈ re w, |a.2| < b) → (∀ w, (co w).card = m ∧ ∀ a ∈ co w, |a.2.re| < b) →
  ∃ (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ) (c : ArchimedeanWhittakerTheory.Par K m), IsDiscreteSeriesBlockData k ∧ BlockParityCondition e k ∧ Ord k c ∧ HasSmallRealParts b k c ∧
    (∀ w, re w = blockRealParameter (e w) (k w) (c.1 w)) ∧ ∀ w, co w = prC (l w) (c.2 w)
def TensorDatumIsNice : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → BlkEx → ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → CriticalStripHolomorphy k → ∀ (n n' N : ℕ) (π : Cusp k (Fin n)) (π' : Cusp k (Fin n'))
  (ψ : TotallyRealAndCMFunctoriality.Fam k) (u : AutomorphicTensorProduct.Pl k), 2 ≤ n → 2 ≤ n' → n * n' = N + 1 → π.Unitary → π'.Unitary → AdmissibleField.In.IsTensorFamily₂ (famC π) (famC π') ψ →
  (π.loc u).Sph → (π'.loc u).Sph →
  ∃ (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u N) (d : StandardModuleDatum {u} (N + 1)) (ω : Hecke k) (e l kk : _) (c : ArchimedeanWhittakerTheory.Par k (N + 1)), UH ω ∧
    (∀ v ∉ ({u} : Finset _), ccM ((d.φ.D v).bind supp) = lch ω v ∧ d.par v = ψ.fin v) ∧ IsDiscreteSeriesBlockData kk ∧ BlockParityCondition e kk ∧ Ord kk c ∧
    (∀ w, ψ.re w = blockRealParameter (e w) (kk w) (c.1 w)) ∧ (∀ w, ψ.co w = prC (l w) (c.2 w)) ∧
    (∀ z : IdeleGroup₃ k, (ω.χ (z.1, 1) : ℂ) = cZ e l (bp kk c) z) ∧ ∀ 𝒲, ArchT e l kk c 𝒲 → ∃ x₀, NiceX t d.φ 𝒲 x₀
def ExactU : Prop := SupercuspidalCorrespondenceExists → ∀ (k : Fld) [NumberField k] (N : ℕ) (S : Finset (AutomorphicTensorProduct.Pl k)) (d : StandardModuleDatum S N) 𝒲 T
  (P : RP k → Submodule ℂ (GL (Fin N) ℝ → ℂ)) (Q : CP k → Submodule ℂ (GL (Fin N) ℂ → ℂ)) J (ψ : TotallyRealAndCMFunctoriality.Fam k), 0 < N →
  LocFam d.P → EquivariantAutomorphicBilinearMap S 𝒲 d.P T → JMap (ArchimedeanTensorSubmodule P Q) 𝒲 J → (∀ w, IsStandardRealParameter (fun M => M = (P w).carrier) (ψ.re w)) → (∀ w, IsStandardComplexParameter (fun M => M = (Q w).carrier) (ψ.co w)) →
  (∀ v ∉ S, d.par v = ψ.fin v) → ∃ W V : Submodule ℂ (Fa k N), IsRep W V ∧ HasOff S W V ψ
def SphericalComponentReplacement : Prop := InducedModule.ForAllCuspidalTuples fun K _ _ r m h π => ∀ u V₀ V₁, (∀ i, ((π i).loc u).Sph) → IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI π f) →
  ∃ V₀' V₁', IsIrreducibleAdelicSubquotient V₀' V₁' ∧ (∀ f ∈ V₁', InIndI π f) ∧ HasSubquotientSatakeParameter V₀' V₁' u (∑ i, RamanujanSelberg.satR (π i) u) ∧
    (∀ v, v ≠ u → ∀ σ : Rp (GLv (Fin (∑ i, m i)) v), σ.Good → IsSubquotientLocalComponent V₀ V₁ v σ.π → IsSubquotientLocalComponent V₀' V₁' v σ.π) ∧
    InducedModule.AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∀ P : Submodule ℂ (GL (Fin (∑ i, m i)) 𝕜 → ℂ), IsGK P → SubquotientReceivesModule V₀ V₁ (J _) P → SubquotientReceivesModule V₀' V₁' (J _) P
def TowerPoleOrdersAllFields : Prop := ∀ (k : Fld) [NumberField k], CriticalStripHolomorphy k
end FontaineMazurTheory
