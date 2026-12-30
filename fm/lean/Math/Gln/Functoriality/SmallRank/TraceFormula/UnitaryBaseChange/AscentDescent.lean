import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
abbrev Fr.pull {w : Pl E} (hw : w ∉ Z.SB) (σ : Rp (GLv (Fin (2 * n + 1)) w)) : Rp (LocalisedAlgebra 𝔅 w)ˣ := ⟨σ.Y, σ.π.comp (Z.gl hw)⟩
def matrixRepOnFin {G : Type} [Group G] {d : ℕ} (r : G →* Mat d ℂ) : Rp G :=
  ⟨Fin d → ℂ, (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d)).toMulEquiv.toMonoidHom.comp r⟩
def IsJacquetLanglandsSupercuspidal {w : Pl E} (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) (σ : Rp (GLv (Fin (2 * n + 1)) w)) : Prop := AutomorphicRepresentationsGL.SC σ ∧
  ∃ (d : ℕ) (r : (LocalisedAlgebra 𝔅 w)ˣ →* Mat d ℂ), AutomorphicRepresentationsGL.IsIsomorphicRep ρ (matrixRepOnFin r) ∧ SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ
abbrev EmbeddingWeights (E : Type) [Field E] (n : ℕ) := (E →+* ℂ) → Fin (2 * n + 1) → ℤ
def HasCuspFormFiniteComponents (M : Rp (FiniteAdelicUnits₃ E 𝔅)) (N : Submodule ℂ M.Y) (Pi : Cusp E (Fin (2 * n + 1))) : Prop :=
  (∀ w hw, IsUnitsLocalComponent M N w (Z.pull hw (Pi.loc w))) ∧ ∀ w ∈ Z.SB, ∀ ρ σ, IsUnitsLocalComponent M N w ρ → IsJacquetLanglandsSupercuspidal (n := n) ρ σ → Pi.IsLoc w σ
def ThSt (M : Rp (FiniteAdelicUnits₃ E 𝔅)) (N : Submodule ℂ M.Y) (k : Module.End ℂ M.Y) : Prop :=
  ∀ y ∈ N, k y ∈ N ∧ ∀ x, k (M.π x y) = M.π (star x)⁻¹ (k y)
def Coh (a : EmbeddingWeights E n) (Pi : Cusp E (Fin (2 * n + 1))) : Prop := Pi.Unitary ∧ IsConjugateSelfDual₂ Pi ∧ Pi.Wt a
structure UnitsSideCuspidalDecomposition (a : EmbeddingWeights E n) (M : Rp (FiniteAdelicUnits₃ E 𝔅)) (I : Module.End ℂ M.Y) (m : ℕ) (s : Matrix (Fin m) (Fin m) ℂ) : Prop where
  ss : s * s = 1
  up : ∀ N, IsIrreducibleSubrepresentation M N → (∃ k, ThSt M N k ∧ ∃ y ∈ N, k y ≠ 0) →
    (Z.SB = ∅ ∨ ∃ w ∈ Z.SB, ∃ ρ σ, IsUnitsLocalComponent M N w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ) → ∃ Pi, Coh a Pi ∧ HasCuspFormFiniteComponents Z M N Pi
  down : ∀ Pi, Coh a Pi → (∀ w ∈ Z.SB, AutomorphicRepresentationsGL.SC (Pi.loc w)) → 0 < m → ∃ (N : Submodule ℂ M.Y) (k : Module.End ℂ M.Y)
    (e : Fin m → M.Y →ₗ[ℂ] M.Y), IsIrreducibleSubrepresentation M N ∧ HasCuspFormFiniteComponents Z M N Pi ∧ (∀ w ∈ Z.SB, ∃ ρ, IsUnitsLocalComponent M N w ρ ∧ IsJacquetLanglandsSupercuspidal ρ (Pi.loc w)) ∧
    ThSt M N k ∧ (∀ y ∈ N, k (k y) = y) ∧ (∀ i x, ∀ y ∈ N, e i (M.π x y) = M.π x (e i y)) ∧
    (∀ y : Fin m → M.Y, (∀ i, y i ∈ N) → ∑ i, e i (y i) = 0 → y = 0) ∧
    (∀ j, ∀ y ∈ N, I (e j y) = ∑ i, s i j • e i (k y)) ∧
    ∀ N', IsIrreducibleSubrepresentation M N' → HasCuspFormFiniteComponents Z M N' Pi → (Z.SB = ∅ ∨ ∃ w ∈ Z.SB, ∃ ρ σ, IsUnitsLocalComponent M N' w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ) →
      N' ≤ ⨆ i, N.map (e i)
  zero : m = 0 → ∀ N Pi, IsIrreducibleSubrepresentation M N → Coh a Pi → HasCuspFormFiniteComponents Z M N Pi → ¬ ∀ w ∈ Z.SB, ∃ ρ, IsUnitsLocalComponent M N w ρ ∧ IsJacquetLanglandsSupercuspidal ρ (Pi.loc w)
structure IsBaseChangeOfConstituent (a : EmbeddingWeights E n) (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) (Pi : Cusp E (Fin (2 * n + 1))) : Prop where
  coh : Coh a Pi
  split : ∀ w hw, cP w ≠ w → IsSplitLocalComponent₂ M N w (Z.pull hw (Pi.loc w))
  div : ∀ w ∈ Z.SB, ∀ ρ σ, IsSplitLocalComponent₂ M N w ρ → IsJacquetLanglandsSupercuspidal (n := n) ρ σ → Pi.IsLoc w σ
  unr : ∀ v (hv : ¬ Split v) σ, IsInertLocalComponent Z M N hv σ → AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) → ∃ z, AutomorphicComparison.IsSubquotientRep (Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v z)) σ ∧
    ∀ α, AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms (uEig z) → AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v).1) α
  exp : ∀ v (hv : ¬ Split v) σ, IsInertLocalComponent Z M N hv σ → ∀ θ, UnitaryLift.HasJacquetExponentsBoundedBy (Pi.loc (chosenPlaceAbove₂ v).1) θ → ∀ i lam, 1 ≤ i → i ≤ n →
    UnitaryLift.IsJacquetModuleEigenvalue σ (UnitaryLift.contractedUnipotentRadical (UnitaryLift.omV (chosenPlaceAbove₂ v) n i)) (UnitaryLift.mG (UnitaryLift.tA (UnitaryLift.omV (chosenPlaceAbove₂ v) n i))) lam →
    ‖lam‖ ≤ UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) * SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 ^ (i * θ)
def ScOn (c : Finset (Pl E)) (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) : Prop :=
  ∀ w ∈ c, ∃ hw σ, AutomorphicRepresentationsGL.SC σ ∧ IsSplitLocalComponent₂ M N w (Z.pull hw σ)
def IsSplitOrLocallySupercuspidal (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) : Prop := Z.SB = ∅ ∨ ∃ w ∈ Z.SB, ∃ ρ σ, IsSplitLocalComponent₂ M N w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ
def TyA (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) : Prop := ∀ w ∈ Z.SB, ∃ ρ σ, IsSplitLocalComponent₂ M N w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ
def IsSphericalAtNonsplitPlaces (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) : Prop :=
  ∀ v (hv : ¬ Split v), ∃ σ, IsInertLocalComponent Z M N hv σ ∧ AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v)
def IdAll (c : Finset (Pl E)) (MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (MH : Rp (FiniteAdelicUnits₃ E 𝔅)) (I : Module.End ℂ MH.Y) (a₀ : ℂ) : Prop :=
  (∀ w ∈ c, cP w ≠ w ∧ cP w ∉ c ∧ w ∉ Z.SB) ∧ ∀ (W : UnitaryTraceComparison.Half E) u, (c : Set (Pl E)) ⊆ W.W → Ident Z W (okT u c) MG MH I a₀
def ForallUnitaryBaseChangeData (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅) (c : Finset (Pl E)) (a : EmbeddingWeights E n) (MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅))
    (MH : Rp (FiniteAdelicUnits₃ E 𝔅)), ℂ → ℂ → Prop) : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) c a MG MH I a₀ m s,
    UnitaryLift.Unr E → 1 ≤ n → IdAll Z c MG MH I a₀ → UnitsSideCuspidalDecomposition Z a MH I m s → P E n 𝔅 Z c a MG MH a₀ s.trace
def InertSatakeParameterShape : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (a : EmbeddingWeights E n) (Pi : Cusp E (Fin (2 * n + 1)))
  (v : V E), UnitaryLift.Unr E → ¬ Split v → Coh a Pi → (Pi.loc (chosenPlaceAbove₂ v).1).Sph → ∃ z, Neg z ∧ AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v).1) (uEig z)
def LocalGlobalInputs₂ : Prop := Soft ∧ AdelicMatchingOfLocalMatching ∧ InertPointwiseMatching ∧ InertHeckeMultiplicativity ∧ UnitarySphericalHeckeStatement ∧ KHs ∧ InertDoubleCosetStatement ∧ GenEigenspaceTraceIdentity ∧ FiniteLevelAscent ∧ BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne ∧ BaseChangeAndInduction.Glob ∧ SimpleTraceFormula.LocalJacquetLanglandsTransfer ∧ GenericUnramifiedUnlinked ∧ InertSatakeParameterShape ∧
  SimpleTraceFormula.SupercuspidalCoefficients ∧ SimpleTraceFormula.IwahoriDoubleCosetTrace ∧ SimpleTraceFormula.WeylConeCharacterIndependence
def AbstractAscent : Prop := LocalGlobalInputs₂ → ForallUnitaryBaseChangeData fun _ _ _ _ _ _ _ _ _ _ _ Z c a MG _ _ _ => ∀ N, IsIrreducibleSubrepresentation MG N → ScOn Z c MG N → IsSplitOrLocallySupercuspidal Z MG N →
  ∃ Pi, IsBaseChangeOfConstituent Z a MG N Pi
def AbstractDescentMultiplicity : Prop := LocalGlobalInputs₂ → AbstractAscent → ForallUnitaryBaseChangeData fun E _ _ _ n _ _ _ _ _ _ Z c a MG _ a₀ l =>
  ((∃ N, IsIrreducibleSubrepresentation MG N ∧ ScOn Z c MG N ∧ TyA Z MG N) → l ≠ 0) ∧
  (l ≠ 0 → ∀ Pi, Coh a Pi → (∀ w ∈ Z.SB ∪ c, AutomorphicRepresentationsGL.SC (Pi.loc w)) → (∀ w, cP w = w → (Pi.loc w).Sph) →
    ∃ N, IsIrreducibleSubrepresentation MG N ∧ IsBaseChangeOfConstituent Z a MG N Pi ∧ IsSphericalAtNonsplitPlaces Z MG N ∧ ∀ w ∈ Z.SB, ∃ ρ, IsSplitLocalComponent₂ MG N w ρ ∧ IsJacquetLanglandsSupercuspidal ρ (Pi.loc w)) ∧
  ∀ N, IsIrreducibleSubrepresentation MG N → ScOn Z c MG N → TyA Z MG N → IsSphericalAtNonsplitPlaces Z MG N → ∀ (r : ℕ) (e : Fin r → MG.Y →ₗ[ℂ] MG.Y),
    (∀ i x, ∀ y ∈ N, e i (MG.π x y) = MG.π x (e i y)) → (∀ y : Fin r → MG.Y, (∀ i, y i ∈ N) → ∑ i, e i (y i) = 0 → y = 0) →
    ‖a₀‖ * r ≤ ‖l‖
variable (A : Arc (E := E) 𝔅 (2 * n + 1))
structure AlgebraicWeight where
  a : EmbeddingWeights E n
  anti : ∀ τ, Antitone (a τ)
  cj : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev
  d : A.I → ℕ
  ξ : ∀ i, GL (Fin (2 * n + 1)) ℂ →* Mat (d i) ℂ
  hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a (A.φ i)) (ξ i)
variable {A}
def AlgebraicWeight.χ (l : AlgebraicWeight A) := A.chi fun i g => (l.ξ i g).trace
def AlgebraicWeight.ρ (l : AlgebraicWeight A) : UnitarySubgroupOfUnits 𝔅 →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ :=
  DefiniteUnitaryGroup.piHom fun i => (l.ξ i).comp ((A.gl i).comp (UnitarySubgroupOfUnits 𝔅).subtype)
def TrH (l : AlgebraicWeight A) (c : Finset (Pl E)) (M : Rp (FiniteAdelicUnits₃ E 𝔅)) (I : Module.End ℂ M.Y) : Prop := IsSmoothAdmissibleUnitarisable M ∧ I * I = 1 ∧
  (∀ x, I * M.π x = M.π (star x)⁻¹ * I) ∧ ∀ μ : Measure (FiniteAdelicUnits₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant ∧
    ∀ (W : UnitaryTraceComparison.Half E) u (L : FrameLevel₂ Z) (τ : LevelTestFunction L W), okT u c L τ → SimpleTraceFormula.finiteRankTrace₃ (I * SimpleTraceFormula.opR μ M τ.φ) = 2 * A.TwistedGeometricSum μ l.χ τ.φ
def TrG (l : AlgebraicWeight A) (c : Finset (Pl E)) (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (ε : ℂ) : Prop := IsSmoothAdmissibleUnitarisable M ∧
  ∀ μ : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant ∧
    ∀ (W : UnitaryTraceComparison.Half E) u (L : FrameLevel₂ Z) (τ : LevelTestFunction L W), okT u c L τ → SimpleTraceFormula.trR μ M (fun g => τ.f g.1) = ε * A.UnitaryGeometricSum μ l.χ τ.f
def IsAlgebraicAutomorphicSpace (l : AlgebraicWeight A) (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ)) : Prop := Function.Injective i ∧
  (∀ F, F ∈ LinearMap.range i ↔ (∀ γ g, F (rationalUnitaryInclusion γ * g) = l.ρ γ *ᵥ F g) ∧
    ∃ U : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅), IsOpen (U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) ∧ ∀ u ∈ U, ∀ g, F (g * u) = F g) ∧
  ∀ x y g, i (M.π x y) g = i y (g * x)
def AllK (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)), Fr E n 𝔅 → AlgebraicWeight A → Prop) : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (l : AlgebraicWeight A),
    UnitaryLift.Unr E → 1 ≤ n → P E n 𝔅 A Z l
def Case (A : Arc (E := E) 𝔅 (2 * n + 1)) (c : Finset (Pl E)) : Prop := (Nonempty (MatFr A Z) ∧ c.Nonempty) ∨
  ((∀ x : 𝔅, x ≠ 0 → IsUnit x) ∧ Z.SB.Nonempty ∧ ∀ i p, A.sg i p = 1)
def UnitsCuspidalMultiplicityBound : Prop := AllK fun _ _ _ _ n _ _ _ _ _ _ A Z l => ∃ M I m s, UnitsSideCuspidalDecomposition Z l.a M I m s ∧
  (l.a = 0 → m ≤ 2 ^ ((2 * n + 1) * Fintype.card A.I)) ∧ ∀ c, Case Z A c → TrH Z l c M I
def DefiniteGroupTraceIdentity : Prop := AllK fun _ _ _ _ _ _ _ _ _ _ _ A Z l => (∀ i p, A.sg i p = 1) → ∃ M i, IsAlgebraicAutomorphicSpace l M i ∧
  ∀ c, Case Z A c → TrG Z l c M 1
def TwistedTraceIdentity : Prop := Count → AdelicMatchingOfLocalMatching → InertPointwiseMatching → Soft → AllK fun _ _ _ _ n _ _ _ _ _ _ A Z l => A.Land → ∀ c MG MH I ε, ε * ε = 1 →
  (∀ w ∈ c, cP w ≠ w ∧ cP w ∉ c ∧ w ∉ Z.SB) → TrG Z l c MG ε → TrH Z l c MH I →
  IdAll Z c MG MH I (ε * 2 ^ ((2 * n + 1) * Fintype.card A.I) / ∏ i, ((2 * n + 1).choose (A.p i) : ℂ))
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
def RegularVanishing : Prop := Soft → AdelicMatchingOfLocalMatching → InertPointwiseMatching → EllipticOrbitsProper → SimpleTraceFormula.SupercuspidalCoefficients → AllF fun E _ _ _ n 𝔅 _ _ _ _ _ A Z =>
  ∀ (W : UnitaryTraceComparison.Half E) u c (L : FrameLevel₂ Z) (τ : LevelTestFunction L W), okT u c L τ → Case Z A c →
  (∀ (b : 𝔅ˣ) (x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅), τ.φ (star x * rat (E := E) b * x) ≠ 0 → IsRegularSemisimpleUnit (E := E) (2 * n + 1) (twistedNorm₂ b)) ∧
  (∀ (b : UnitarySubgroupOfUnits 𝔅) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), τ.f (x⁻¹ * rationalUnitaryInclusion (E := E) b * x).1 ≠ 0 → IsRegularSemisimpleUnit (E := E) (2 * n + 1) b.1) ∧
  (∀ μ : Measure (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant → ∀ b : 𝔅ˣ, IsRegularSemisimpleUnit (E := E) (2 * n + 1) (twistedNorm₂ b) →
    A.EllI (twistedNorm₂ b) → ¬ A.Good (twistedNorm₂ b) → discreteQuotientIntegral ((twC b).map rat) μ (fun x => τ.φ (star x * rat (E := E) b * x)) = 0) ∧
  ∀ μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant → ∀ b : UnitarySubgroupOfUnits 𝔅, IsRegularSemisimpleUnit (E := E) (2 * n + 1) b.1 →
    A.EllI b.1 → ¬ A.Good b.1 →
    discreteQuotientIntegral ((Subgroup.centralizer {b}).map rationalUnitaryInclusion) μ (fun x => τ.f (x⁻¹ * rationalUnitaryInclusion (E := E) b * x).1) = 0
section abs
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ]
  (g : Glob G Gf) {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
def part {Y : Type} [AddCommGroup Y] [Module ℂ Y] (i : Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (Z : Submodule ℂ g.π.E) :
    Submodule ℂ Y := (Submodule.pi Set.univ fun _ => Z).comap i
def IsArchComponent (X : SymplecticTransfer.URep G) (Z : Submodule ℂ g.π.E) : Prop := ∃ T ∈ BoundedIntertwiners X g.π g.j1, T ≠ 0 ∧ ∀ u, T u ∈ Z
def FlathDecompositionAt : Prop := LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis Gf → w.I * w.I = 1 → ∀ s₀ θf, g.Th S s₀ θf → ∀ M i I, IsHarm g w s₀ M i I →
  (∀ Z, g.π.IrrSub Z → ∃ X, IsArchComponent g X Z ∧ ∀ X', IsArchComponent g X' Z → UEq X X') ∧
  (∀ N, IsIrreducibleSubrepresentation M N → ∃ Z, g.π.IrrSub Z ∧ ∃ e : Module.End ℂ M.Y, (∀ y ∈ N, e y ∈ part g i Z ∧ (e y = 0 → y = 0) ∧
    ∀ x, e (M.π x y) = M.π x (e y))) ∧
  ∀ X : SymplecticTransfer.URep G, ∃ (m : ℕ) (s : Matrix (Fin m) (Fin m) ℂ), s * s = 1 ∧
    (0 < m → FiniteDimensional ℂ (w.RelativeLieCochains (ur X)) ∧ m = Module.finrank ℂ (w.RelativeLieCochains (ur X))) ∧
    ∀ Z, g.π.IrrSub Z → IsArchComponent g X Z → (∀ I₀, IsCompositionOperator g.𝒩 g.hD g.θ I₀ → ∀ z ∈ Z, I₀ z ∈ Z) → (m = 0 → part g i Z = ⊥) ∧
      (0 < m → ∃ (N : Submodule ℂ M.Y) (k : Module.End ℂ M.Y) (e : Fin m → M.Y →ₗ[ℂ] M.Y), IsIrreducibleSubrepresentation M N ∧
        (∀ y ∈ N, k y ∈ N ∧ k (k y) = y ∧ ∀ x, k (M.π x y) = M.π (θf x) (k y)) ∧
        (∀ j x, ∀ y ∈ N, e j (M.π x y) = M.π x (e j y)) ∧
        (∀ y : Fin m → M.Y, (∀ j, y j ∈ N) → ∑ j, e j (y j) = 0 → y = 0) ∧
        (∀ j, ∀ y ∈ N, I (e j y) = ∑ j', s j' j • e j' (k y)) ∧ part g i Z = ⨆ j, N.map (e j))
end abs
def FiniteLevelHarmonicStatement : Prop := ∀ (G A ι κ Gf δ : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [LG G] [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ]
  [DecidableEq κ] [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ]
  (g : Glob G Gf) (S : Sym G A ι κ) (w : S.CoefficientSystem δ), FlathDecompositionAt g w
def UnitaryGroupSideStatement : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k0 : ℕ, ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E], UnitaryLift.Unr E →
  ∀ (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ), (∀ w, k0 ≤ k w) →
  ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : Algebra E 𝔅) (_ : StarRing 𝔅) (_ : StarModule E 𝔅) (_ : FiniteDimensional E 𝔅)
    (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (q : MatFr A Z) (l : AlgebraicWeight A) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (ε : ℂ), ε * ε = 1 ∧
    (∀ w : AutomorphicRepresentationsGL.CP E, (AutomorphicRepresentationsGL.ms fun i => -((l.a w.1.embedding i : ℂ) + AutomorphicRepresentationsGL.rhoB _ i)) = AutomorphicRepresentationsGL.ms (UnitaryLift.apL n (a w) (k w))) ∧
    (∀ c : Finset (Pl E), c.Nonempty → TrG Z l c M ε) ∧
    ∀ (κ : ℝ) (ψ : UnitaryLift.UnramifiedTraceCharacter E) (σ0 : UnitaryLift.Sigma0 ψ n κ), (∀ w, UnitaryWhittaker.InfChar (σ0.re w) fun i => UnitaryLift.apL n (a w) (k w) (ixE n i)) →
    ∀ σ 𝒲 z, UnitaryLift.InT m σ0 σ 𝒲 z → ∃ N, IsIrreducibleSubrepresentation M N ∧
      (∀ v, Split v → ∀ (w : Ov v) hw, ∃ ρ, UnitaryLift.IsIsomorphicViaPlace w (𝒲 v) ρ ∧ IsSplitLocalComponent₂ M N w.1 (Z.pull hw ρ)) ∧
      ∀ v (hv : ¬ Split v) (h : SymplecticTransfer.IsRightInvariantSpace (𝒲 v)), IsInertLocalComponent Z M N hv (AutomorphicComparison.invariantSubrepresentation (𝒲 v) h)
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split LocalOddUnitary)
open AutomorphicComparison (Rp)
noncomputable section
namespace UnitaryBaseChange
def LocalComponentProperty : Prop := Soft → AllF fun E _ _ _ n 𝔅 _ _ _ _ _ _ Z =>
  (∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N →
    (∀ w, cP w ≠ w → (∃ ρ, IsSplitLocalComponent₂ M N w ρ ∧ SymplecticTransfer.Admis ρ.π) ∧ ∀ ρ ρ', IsSplitLocalComponent₂ M N w ρ → IsSplitLocalComponent₂ M N w ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') ∧
    ∀ v (hv : ¬ Split v), (∃ σ, IsInertLocalComponent Z M N hv σ ∧ SymplecticTransfer.Admis σ.π) ∧
      ∀ σ σ', IsInertLocalComponent Z M N hv σ → IsInertLocalComponent Z M N hv σ' → AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') ∧
  ∀ (M : Rp (FiniteAdelicUnits₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N →
    ∀ w, (∃ ρ, IsUnitsLocalComponent M N w ρ ∧ SymplecticTransfer.Admis ρ.π) ∧ ∀ ρ ρ', IsUnitsLocalComponent M N w ρ → IsUnitsLocalComponent M N w ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'
end UnitaryBaseChange
end
end
