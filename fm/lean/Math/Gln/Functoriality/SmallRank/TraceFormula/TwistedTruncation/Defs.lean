import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.SiegelSets
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.BoundedEntries
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.PluckerVector
section
open NumberField Matrix Module MeasureTheory
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
variable {N : ℕ}
def isBlockDiagonalFor {R : Type} [Zero R] (I : Finset ℕ) (x : Matrix (Fin N) (Fin N) R) : Prop := ∀ a b, bk I a ≠ bk I b → x a b = 0
def isBlockUpperTriangularFor {R : Type} [Zero R] (I : Finset ℕ) (x : Matrix (Fin N) (Fin N) R) : Prop := ∀ a b, bk I b < bk I a → x a b = 0
def isBlockUnipotentFor {R : Type} [Zero R] [One R] (I : Finset ℕ) (x : Matrix (Fin N) (Fin N) R) : Prop :=
  isBlockUpperTriangularFor I x ∧ ∀ a b, bk I a = bk I b → x a b = if a = b then 1 else 0
abbrev AdelicGeneralLinear (E : Type) [Field E] [NumberField E] (N : ℕ) := AutomorphicRepresentationsGL.GA E (Fin N)
variable {E : Type} [Field E] [NumberField E]
def HoldsAtAllPlaces (P : ∀ {R : Type} [Zero R] [One R], Matrix (Fin N) (Fin N) R → Prop) (x : AdelicGeneralLinear E N) : Prop :=
  (∀ w, P (x.1.1 w).val) ∧ (∀ w, P (x.1.2 w).val) ∧ P x.2.val
variable (E)
def AdelicLevi₂ (I : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) := Subgroup.closure {x | HoldsAtAllPlaces (fun x => isBlockDiagonalFor I x) x}
def AdelicParabolic₃ (I : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) := Subgroup.closure {x | HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I x) x}
def AdelicUnipotentRadical₂ (I : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) := Subgroup.closure {x | HoldsAtAllPlaces (fun x => isBlockUnipotentFor I x) x}
def RationalLevi (I : Finset ℕ) : Subgroup (GL (Fin N) E) := Subgroup.closure {γ | isBlockDiagonalFor I γ.val}
def RationalParabolic₃ (I : Finset ℕ) : Subgroup (GL (Fin N) E) := Subgroup.closure {γ | isBlockUpperTriangularFor I γ.val}
def RationalUnipotentRadical (I : Finset ℕ) : Subgroup (GL (Fin N) E) := Subgroup.closure {γ | isBlockUnipotentFor I γ.val}
def sc2 (k : ℤ) : AdelicGeneralLinear E N := ((fun _ => (Units.mk0 (2 : ℝ) two_ne_zero) ^ k • 1, fun _ => (Units.mk0 (2 : ℂ) two_ne_zero) ^ k • 1), 1)
def RationalLeviTwoPowerGroup (I : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) :=
  Subgroup.closure ((AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin N) '' ((RationalLevi E (N := N) I : Subgroup (GL (Fin N) E)) : Set (GL (Fin N) E))) ∪ Set.range (sc2 E (N := N)))
def LeviMaximalCompact₃ (I : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) := AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N ⊓ AdelicLevi₂ E I
variable {E}
section cm
variable [IsCMField E]
def leviTwistedKernel (I : Finset ℕ) (h : AdelicGeneralLinear E N → ℂ) (β : AdelicGeneralLinear E N) : ℂ :=
  ∑' p : (RationalLevi E (N := N) I) × ℤ, h ((thJ β)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * β)
end cm
structure ProductTestFunction₄ (E : Type) [Field E] [NumberField E] (N : ℕ) where
  fi : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ → ℂ
  ff : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ
def ProductTestFunction₄.fn (t : ProductTestFunction₄ E N) (y : AdelicGeneralLinear E N) : ℂ := (∏ w, t.fi w (y.1.2 w)) * t.ff y.2
def halfPolygonVector (h : DegreeSupermodularNorthcott) (x : AdelicGeneralLinear E N) (i : Fin (N / 2)) : ℝ := pol h x (i + 1) + pol h x (N - (i + 1))
structure IsCutoffProfile (χ : ℝ → ℝ) : Prop where
  sm : ContDiff ℝ (⊤ : ℕ∞) χ
  one : ∀ t ≤ 0, χ t = 1
  zero : ∀ t, 1 / 2 ≤ t → χ t = 0
  anti : Antitone χ
def FT (h : DegreeSupermodularNorthcott) (χ : ℝ → ℝ) (T : ℝ) (x : AdelicGeneralLinear E N) : ℝ :=
  ∏ i : Fin (N / 2), χ (halfPolygonVector h x i / T - ((i : ℝ) + 1) * ((N : ℝ) - (i + 1)))
def FdW {G : Type} [Group G] [MeasurableSpace G] (Γ : Subgroup G) (α : G → ℝ) : Prop :=
  Measurable α ∧ (∀ m, 0 ≤ α m) ∧ ∀ m, HasSum (fun γ : Γ => α (γ.1 * m)) 1
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
def SupportedInLipBall {E : Type} [Field E] [NumberField E] {N : ℕ} (h : AdelicGeneralLinear E N → ℂ) (R : ℝ) : Prop :=
  ∀ z, h z ≠ 0 → lip z ≤ R ∧ lip z⁻¹ ≤ R
def PolygonSymmetryOfKernelSupport : Prop := DegreeInvariance → DegreeDuality → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (h2 : DegreeSupermodularNorthcott)
  (h : AdelicGeneralLinear E N → ℂ) (R : ℝ) (x : AdelicGeneralLinear E N) (γ : GL (Fin N) E) (k : ℤ), 0 ≤ R → SupportedInLipBall h R →
  h ((thJ x)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E k * x) ≠ 0 →
  (∀ j, 1 ≤ j → j < N → |pol h2 x (N - j) - pol h2 x j| ≤ 2 * R * j) ∧
  (∀ j, 1 ≤ j → j < N → (adelicDegreeFunction h2 x).gap j - 4 * R * j ≤ (adelicDegreeFunction h2 x).gap (N - j)) ∧
  ∀ j (W W' : Submodule E (Fin N → E)), 1 ≤ j → j < N → 6 * R * j < (adelicDegreeFunction h2 x).gap j →
    finrank E W = j → deg x W = (adelicDegreeFunction h2 x).p j → finrank E W' = N - j → deg x W' = (adelicDegreeFunction h2 x).p (N - j) →
    W.map (Matrix.toLin' γ.val) = antidiagonalPerp W'
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
def standardFlagPolygonIndicator (h2 : DegreeSupermodularNorthcott) (I : Finset ℕ) (m : AdelicGeneralLinear E N) : ℝ :=
  open Classical in if ∀ j ∈ I, deg m (standardFlagSubspace E N j) = (adelicDegreeFunction h2 m).p j then 1 else 0
variable (E) in
def RationalParabolicLeviTwoPowerGroup (I I' : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) := Subgroup.closure
  ((AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin N) '' ((RationalParabolic₃ E (N := N) I' ⊓ RationalLevi E I : Subgroup (GL (Fin N) E)) : Set (GL (Fin N) E))) ∪ Set.range (sc2 E (N := N)))
def IwP (I I' : Finset ℕ) (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N) : Prop :=
  ∀ m ∈ AdelicLevi₂ E (N := N) I, ∃ k ∈ LeviMaximalCompact₃ E (N := N) I, β m = m * k⁻¹ ∧ β m ∈ AdelicParabolic₃ E I'
variable (E N) in
abbrev AdelicLeviType (I : Finset ℕ) := ↥(AdelicLevi₂ E (N := N) I)
variable (E N) in
abbrev AdelicRelativeUnipotent (I I' : Finset ℕ) := ↥(AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I)
section cm
variable [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)]
def LevelIntegral (I : Finset ℕ) (μ : Measure (AdelicLeviType E N I)) (α : AdelicLeviType E N I → ℝ) (g : AdelicGeneralLinear E N → ℝ) (h : AdelicGeneralLinear E N → ℂ)
    (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N) : ℂ := ∫ m, ((α m * g m : ℝ) : ℂ) * leviTwistedKernel I h (β m) ∂μ
def cTh (I I' : Finset ℕ) (ν : Measure (AdelicRelativeUnipotent E N I I')) (h : AdelicGeneralLinear E N → ℂ) (y : AdelicGeneralLinear E N) : ℂ := ∫ n, h (y * n) ∂ν
end cm
def lq (i : ℕ) (Z : Matrix (Fin N) (Fin N) ℂ) : ℂ := 2 * ((∑ a : Fin N, if (a : ℕ) < i then Z a a else 0) +
  (∑ a : Fin N, if (a : ℕ) < N - i then Z a a else 0) - Z.trace)
open Classical in
def ProductTestFunction₄.upd (t : ProductTestFunction₄ E N) (w : AutomorphicRepresentationsGL.CP E) (f : GL (Fin N) ℂ → ℂ) : ProductTestFunction₄ E N := ⟨Function.update t.fi w f, t.ff⟩
structure Reg (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (r : ℕ) (B : ℝ) (t : ProductTestFunction₄ E N) : Prop where
  sm : ∀ w, SmK (fun y => (Matrix.of fun (_ _ : Unit) => t.fi w y : Matrix Unit Unit ℂ))
  cs : ∀ w, HasCompactSupport (t.fi w)
  bdi : ∀ w, DerivativeSupNorm r (t.fi w) ≤ B
  inv : ∀ j ∈ J, ∀ y, t.ff (j * y) = t.ff y ∧ t.ff (y * j) = t.ff y
  finite_compactSupport : HasCompactSupport t.ff
  finite_bound₂ : ∀ y, ‖t.ff y‖ ≤ B
def TwistedConjCompactLeviInvariant [IsCMField E] (I : Finset ℕ) (h : AdelicGeneralLinear E N → ℂ) : Prop := ∀ k ∈ LeviMaximalCompact₃ E (N := N) I, ∀ y, h ((thJ k)⁻¹ * y * k) = h y
def LeviIntegrationByParts₂ : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → PolygonSymmetryOfKernelSupport → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] (I : Finset ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))), IsThetaStableBreakSet N I → IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) →
  IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → ∃ C T1 : ℝ, ∀ (r : ℕ) (R B : ℝ) (w : AutomorphicRepresentationsGL.CP E) (ψ : GC N → Matrix (Fin N) (Fin N) ℂ)
  (t : ProductTestFunction₄ E N) (G : (Fin (N / 2) → ℝ) → ℝ) (T : ℝ) (μ : Measure (AdelicLeviType E N I)) (α : AdelicLeviType E N I → ℝ)
  (αQ : ℕ → AdelicLeviType E N I → ℝ) (β : ℕ → AdelicGeneralLinear E N → AdelicGeneralLinear E N), 1 ≤ R → 1 ≤ r → T1 * R ≤ T → μ.IsHaarMeasure →
  Fld I ψ R r B → Reg J r B (t.upd w 0) → SupportedInLipBall t.fn R → TwistedConjCompactLeviInvariant I t.fn →
  (∀ m : GC N, inM I (m : Matrix (Fin N) (Fin N) ℂ) → t.fi w m = dv ψ m) →
  ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
  (∀ m ∈ AdelicLevi₂ E (N := N) I, G (halfPolygonVector h2 m) ≠ 0 → standardFlagPolygonIndicator h2 I m = 1 → ∀ j ∈ I, T ≤ (adelicDegreeFunction h2 m).gap j) →
  (∀ m ∈ AdelicLevi₂ E (N := N) I, ∀ i : Fin (N / 2), fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) ≠ 0 →
    T ≤ (adelicDegreeFunction h2 m).gap ((i : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((i : ℕ) + 1))) →
  FdW ((RationalLeviTwoPowerGroup E (N := N) I).subgroupOf (AdelicLevi₂ E I)) α →
  (∀ i, FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) I (I ∪ {i, N - i})).subgroupOf (AdelicLevi₂ E I)) (αQ i)) →
  (∀ i, IwP I (I ∪ {i, N - i}) (β i)) →
  LevelIntegral I μ α (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I m) t.fn id =
    -∑ i : Fin (N / 2), if (i : ℕ) + 1 ∈ I then 0 else
      LevelIntegral I μ (αQ (i + 1)) (fun m => fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) * standardFlagPolygonIndicator h2 (I ∪ {(i : ℕ) + 1, N - (i + 1)}) m)
        (t.upd w fun y => lq ((i : ℕ) + 1) (ψ y)).fn (β ((i : ℕ) + 1))
def BreakUnfolding : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → PolygonSymmetryOfKernelSupport → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] (I I' : Finset ℕ) (i : ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))), IsThetaStableBreakSet N I → i ∉ I → 1 ≤ i → 2 * i ≤ N →
  I' = I ∪ {i, N - i} → IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) →
  ∀ (μ : Measure (AdelicLeviType E N I)) (μ' : Measure (AdelicLeviType E N I')) (ν : Measure (AdelicRelativeUnipotent E N I I')) (αQ : AdelicLeviType E N I → ℝ) (α' : AdelicLeviType E N I' → ℝ),
  μ.IsHaarMeasure → μ'.IsHaarMeasure → ν.IsHaarMeasure →
  FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E I)) αQ → FdW ((RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E I')) α' →
  ∃ (c₀ : ℂ) (C T1 : ℝ), ∀ A : ℝ, ∃ (r : ℕ) (CA : ℝ), ∀ (R B : ℝ) (t : ProductTestFunction₄ E N) (G : (Fin (N / 2) → ℝ) → ℝ) (T : ℝ)
  (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N), 1 ≤ R → 1 ≤ B → T1 * R ≤ T → Reg J r B t → SupportedInLipBall t.fn R → TwistedConjCompactLeviInvariant I' t.fn →
  (∀ y, |G y| ≤ 1) → HasCompactSupport G → IwP I I' β →
  (∀ m ∈ AdelicLevi₂ E (N := N) I, G (halfPolygonVector h2 m) ≠ 0 → T ≤ (adelicDegreeFunction h2 m).gap i + (adelicDegreeFunction h2 m).gap (N - i)) →
  ‖LevelIntegral I μ αQ (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I' m) t.fn β -
    c₀ * LevelIntegral I' μ' α' (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I' m) (cTh I I' ν t.fn) id‖ ≤
      CA * Real.exp (C * R) * B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-A * T)
end C
end TwistedTraceFormula
end
end
section
open MeasureTheory Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
def ExistsFundamentalWeight : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G), Countable Γ →
  (∀ Q : Set G, IsCompact Q → (Q ∩ Γ).Finite) → ∃ α : G → ℝ, FdW Γ α ∧ ∀ m, α m = 0 ∨ α m = 1
def WeightedIntegralIndependence : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) (μ : Measure G), Countable Γ →
  μ.IsHaarMeasure → ∀ (α α' : G → ℝ) (F : G → ℂ), Measurable α → Measurable α' → (∀ m, 0 ≤ α m) → (∀ m, 0 ≤ α' m) →
  (∀ᵐ m ∂μ, HasSum (fun γ : Γ => α (γ.1 * m)) 1) → (∀ᵐ m ∂μ, HasSum (fun γ : Γ => α' (γ.1 * m)) 1) →
  (∀ γ ∈ Γ, ∀ m, F (γ * m) = F m) → Integrable (fun m => (α m : ℂ) * F m) μ →
    Integrable (fun m => (α' m : ℂ) * F m) μ ∧ ∫ m, (α m : ℂ) * F m ∂μ = ∫ m, (α' m : ℂ) * F m ∂μ
def WeightOfFundamentalDomain : Prop := ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (Γ : Subgroup G)
  (μ : Measure G), Countable Γ → ∀ D : Set G, IsFundamentalDomain Γ D μ → MeasurableSet D →
  ∀ᵐ m ∂μ, HasSum (fun γ : Γ => D.indicator (fun _ => (1 : ℝ)) (γ.1 * m)) 1
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
def PolynomialLatticeCount : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] (μ : Measure (AdelicLeviType E N ∅)) (α : AdelicLeviType E N ∅ → ℝ) (χ : ℝ → ℝ) (U : Set (AdelicGeneralLinear E N)),
  μ.IsHaarMeasure → FdW ((RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E ∅)) α → IsCutoffProfile χ → IsCompact U →
  ∃ C : ℝ, ∃ k : ℕ, ∀ T : ℝ, 1 ≤ T →
    ∫ x, α x * FT h2 χ T (x : AdelicGeneralLinear E N) * (∑' γ : RationalLeviTwoPowerGroup E (N := N) ∅, U.indicator (fun _ => (1 : ℝ)) ((x : AdelicGeneralLinear E N)⁻¹ * γ * x)) ∂μ ≤
      C * (1 + T) ^ k
end C
end TwistedTraceFormula
end
end
section
open MeasureTheory Topology Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainWeight

theorem hasSum_ind {G : Type} [Group G] (Γ : Subgroup G) (D : Set G) (m : G)
    (h : ∃! γ : Γ, γ.1 * m ∈ D) : HasSum (fun γ : Γ => D.indicator (fun _ => (1 : ℝ)) (γ.1 * m)) 1 := by
  obtain ⟨g, hg, hu⟩ := h
  have := hasSum_single (f := fun γ : Γ => D.indicator (fun _ => (1 : ℝ)) (γ.1 * m)) g
    (fun b hb => Set.indicator_of_notMem (fun hm => hb (hu b hm)) _)
  simpa [Set.indicator_of_mem hg] using this

theorem exists_nhd {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (Γ : Subgroup G)
    (hfin : ∀ Q : Set G, IsCompact Q → (Q ∩ Γ).Finite) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, ∀ γ : Γ, a * b⁻¹ = γ.1 → γ = 1 := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  have hF : (((K ∩ Γ) \ {1} : Set G)).Finite := (hfin K hK).subset sdiff_subset
  have hU : K ∩ ((K ∩ Γ) \ {1} : Set G)ᶜ ∈ 𝓝 (1 : G) :=
    Filter.inter_mem hK1 (hF.isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨V, hV, hVs⟩ := exists_nhds_split_inv hU
  refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV, ?_⟩
  intro a ha b hb γ hγ
  have := hVs a (interior_subset ha) b (interior_subset hb)
  rw [div_eq_mul_inv, hγ] at this
  apply Subtype.ext
  by_contra hne
  exact this.2 ⟨⟨this.1, γ.2⟩, hne⟩

theorem _root_.TwistedTraceFormula.C.fdw : WeightOfFundamentalDomain := by
  intro G _ _ _ _ Γ μ hc D hD hm
  have h2 : ∀ᵐ m ∂μ, ∀ a b : Γ, a ≠ b → ¬ (a.1 * m ∈ D ∧ b.1 * m ∈ D) := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    rw [ae_all_iff]; intro hab
    have h3 : μ (a⁻¹ • D ∩ b⁻¹ • D) = 0 := hD.aedisjoint (fun h => hab (inv_injective h))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with m hm hh
    exact hm ⟨Set.mem_inv_smul_set_iff.2 hh.1, Set.mem_inv_smul_set_iff.2 hh.2⟩
  filter_upwards [hD.ae_covers, h2] with m hc' h
  obtain ⟨g, hg⟩ := hc'
  refine hasSum_ind Γ D m ⟨g, hg, fun y hy => ?_⟩
  by_contra hne
  exact h y g hne ⟨hy, hg⟩

theorem _root_.TwistedTraceFormula.C.existsFundamentalWeight_holds : ExistsFundamentalWeight := by
  intro G _ _ _ _ _ _ _ _ Γ hc hfin
  obtain ⟨V, hVo, h1V, hV⟩ := exists_nhd Γ hfin
  let W : G → Set G := fun x => (fun y => y * x⁻¹) ⁻¹' V
  have hWo : ∀ x, IsOpen (W x) := fun x => hVo.preimage (continuous_id.mul continuous_const)
  have hWx : ∀ x, x ∈ W x := fun x => by simpa [W] using h1V
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.countable_cover_nhds (fun x => (hWo x).mem_nhds (hWx x))
  have hsn : s.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    subst hn
    have : (1 : G) ∈ (univ : Set G) := mem_univ _
    rw [← hs] at this
    simp at this
  obtain ⟨x, rfl⟩ := hsc.exists_eq_range hsn
  have hcov : ∀ m, ∃ n, m ∈ W (x n) := fun m => by
    have : m ∈ ⋃ y ∈ range x, W y := hs ▸ mem_univ m
    simpa using this
  let D : Set G := {m | ∃ n, m ∈ W (x n) ∧ ∀ k < n, ∀ γ : Γ, γ.1 * m ∉ W (x k)}
  have hD : MeasurableSet D := by
    have : D = ⋃ n, (W (x n) ∩ ⋂ k, ⋂ _ : k < n, ⋂ γ : Γ, ((fun m => γ.1 * m) ⁻¹' W (x k))ᶜ) := by
      ext m; simp [D]
    rw [this]
    exact MeasurableSet.iUnion fun n => (hWo _).measurableSet.inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun γ =>
        ((hWo _).preimage (continuous_const.mul continuous_id)).measurableSet.compl)
  refine ⟨D.indicator (fun _ => (1 : ℝ)), ⟨measurable_const.indicator hD,
    fun m => indicator_nonneg (fun _ _ => zero_le_one) m, fun m => hasSum_ind Γ D m ?_⟩, fun m => ?_⟩
  · classical
    have hP : ∃ n, ∃ γ : Γ, γ.1 * m ∈ W (x n) := by
      obtain ⟨n, hn⟩ := hcov m
      exact ⟨n, 1, by simpa using hn⟩
    obtain ⟨g, hg⟩ := Nat.find_spec hP
    have hmin : ∀ k < Nat.find hP, ∀ γ : Γ, γ.1 * m ∉ W (x k) := fun k hk γ hγ =>
      Nat.find_min hP hk ⟨γ, hγ⟩
    refine ⟨g, ⟨Nat.find hP, hg, fun k hk γ hγ => hmin k hk (γ * g) ?_⟩, ?_⟩
    · simpa [mul_assoc] using hγ
    · rintro y ⟨n, hn, hy⟩
      have h1 : n = Nat.find hP := by
        apply le_antisymm
        · by_contra hlt
          have hlt' : Nat.find hP < n := not_le.1 hlt
          refine hy _ hlt' (g * y⁻¹) ?_
          simpa [mul_assoc] using hg
        · exact Nat.find_min' hP ⟨y, hn⟩
      subst h1
      have := hV _ hn _ hg (y * g⁻¹) (by simp [mul_assoc])
      exact mul_inv_eq_one.1 this
  · by_cases h : m ∈ D
    · right; simp [h]
    · left; simp [h]

section weights
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (Γ : Subgroup G)
  (μ : Measure G) [μ.IsMulLeftInvariant] [Countable Γ]

theorem lint_expand (a a' h : G → ℝ≥0∞) (ha : AEMeasurable (fun m => a m * h m) μ)
    (ha' : Measurable a') (hs : ∀ᵐ m ∂μ, ∑' γ : Γ, a' (γ.1 * m) = 1) :
    ∫⁻ m, a m * h m ∂μ = ∑' γ : Γ, ∫⁻ m, a m * h m * a' (γ.1 * m) ∂μ := by
  have hm : ∀ γ : Γ, AEMeasurable (fun m => a m * h m * a' (γ.1 * m)) μ := fun γ =>
    ha.mul (ha'.comp (measurable_const_mul γ.1)).aemeasurable
  rw [← lintegral_tsum hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hs] with m hm
  rw [ENNReal.tsum_mul_left, hm, mul_one]

theorem lint_swap (a a' h : G → ℝ≥0∞) (hinv : ∀ γ : Γ, ∀ m, h (γ.1 * m) = h m) :
    ∑' γ : Γ, ∫⁻ m, a m * h m * a' (γ.1 * m) ∂μ = ∑' γ : Γ, ∫⁻ m, a' m * h m * a (γ.1 * m) ∂μ := by
  rw [← (Equiv.inv Γ).tsum_eq (fun γ : Γ => ∫⁻ m, a' m * h m * a (γ.1 * m) ∂μ)]
  refine tsum_congr fun γ => ?_
  refine Eq.trans ?_ (lintegral_mul_left_eq_self (μ := μ)
    (fun m => a' m * h m * a (((Equiv.inv Γ) γ).1 * m)) γ.1)
  refine lintegral_congr fun m => ?_
  simp [hinv, mul_comm, mul_left_comm]

theorem int_swap (α α' : G → ℝ) (F : G → ℂ) (hinv : ∀ γ : Γ, ∀ m, F (γ.1 * m) = F m) :
    ∑' γ : Γ, ∫ m, (α m : ℂ) * F m * (α' (γ.1 * m) : ℂ) ∂μ =
      ∑' γ : Γ, ∫ m, (α' m : ℂ) * F m * (α (γ.1 * m) : ℂ) ∂μ := by
  rw [← (Equiv.inv Γ).tsum_eq (fun γ : Γ => ∫ m, (α' m : ℂ) * F m * (α (γ.1 * m) : ℂ) ∂μ)]
  refine tsum_congr fun γ => ?_
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ := μ)
    (fun m => (α' m : ℂ) * F m * (α (((Equiv.inv Γ) γ).1 * m) : ℂ)) γ.1)
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  simp [hinv, mul_comm, mul_left_comm]

theorem int_expand (α α' : G → ℝ) (F : G → ℂ)
    (hs : ∀ᵐ m ∂μ, HasSum (fun γ : Γ => α' (γ.1 * m)) 1)
    (hm : ∀ γ : Γ, AEStronglyMeasurable (fun m => (α m : ℂ) * F m * (α' (γ.1 * m) : ℂ)) μ)
    (hfin : ∑' γ : Γ, ∫⁻ m, ‖(α m : ℂ) * F m * (α' (γ.1 * m) : ℂ)‖ₑ ∂μ ≠ ∞) :
    ∫ m, (α m : ℂ) * F m ∂μ = ∑' γ : Γ, ∫ m, (α m : ℂ) * F m * (α' (γ.1 * m) : ℂ) ∂μ := by
  rw [← integral_tsum hm hfin]
  refine integral_congr_ae ?_
  filter_upwards [hs] with m hm'
  have h1 : HasSum (fun γ : Γ => (α' (γ.1 * m) : ℂ)) 1 := by
    simpa using (Complex.hasSum_ofReal.2 hm')
  simpa using (h1.mul_left ((α m : ℂ) * F m)).tsum_eq.symm

theorem aestronglyMeasurable_of_weight_mul (α : G → ℝ) (F : G → ℂ) (hs : ∀ᵐ m ∂μ, HasSum (fun γ : Γ => α (γ.1 * m)) 1)
    (hinv : ∀ γ : Γ, ∀ m, F (γ.1 * m) = F m)
    (hi : AEStronglyMeasurable (fun m => (α m : ℂ) * F m) μ) : AEStronglyMeasurable F μ := by
  have ht : ∀ γ : Γ, AEStronglyMeasurable (fun m => (α (γ.1 * m) : ℂ) * F m) μ := fun γ => by
    have := hi.comp_quasiMeasurePreserving (measurePreserving_mul_left μ γ.1).quasiMeasurePreserving
    simpa [Function.comp_def, hinv] using this
  refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset Γ))
    (f := fun s m => ∑ γ ∈ s, (α (γ.1 * m) : ℂ) * F m)
    (fun s => Finset.aestronglyMeasurable_fun_sum _ fun γ _ => ht γ) ?_
  filter_upwards [hs] with m hm
  have h1 : HasSum (fun γ : Γ => (α (γ.1 * m) : ℂ) * F m) (1 * F m) :=
    (by simpa using Complex.hasSum_ofReal.2 hm : HasSum (fun γ : Γ => (α (γ.1 * m) : ℂ)) 1).mul_right _
  simpa only [HasSum, SummationFilter.unconditional_filter, one_mul] using h1

theorem enorm_ofReal_complex_of_nonneg (x : ℝ) (hx : 0 ≤ x) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm]; simp [abs_of_nonneg hx]

theorem ae_tsum_ofReal_eq_one (α : G → ℝ) (h0 : ∀ m, 0 ≤ α m) (hs : ∀ᵐ m ∂μ, HasSum (fun γ : Γ => α (γ.1 * m)) 1) :
    ∀ᵐ m ∂μ, ∑' γ : Γ, ENNReal.ofReal (α (γ.1 * m)) = 1 := by
  filter_upwards [hs] with m hm
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun γ => h0 _) hm.summable, hm.tsum_eq]
  simp

end weights

theorem _root_.TwistedTraceFormula.C.weightedIntegralIndependence_holds : WeightedIntegralIndependence := by
  intro G _ _ _ _ _ _ _ _ Γ μ hc hμ α α' F hα hα' h0 h0' hs hs' hinv hint
  have := hc
  have hinv' : ∀ γ : Γ, ∀ m, F (γ.1 * m) = F m := fun γ m => hinv γ.1 γ.2 m
  have hF : AEStronglyMeasurable F μ := aestronglyMeasurable_of_weight_mul Γ μ α F hs hinv' hint.1
  let a : G → ℝ≥0∞ := fun m => ENNReal.ofReal (α m)
  let a' : G → ℝ≥0∞ := fun m => ENNReal.ofReal (α' m)
  let h : G → ℝ≥0∞ := fun m => ‖F m‖ₑ
  have hh : AEMeasurable h μ := hF.enorm
  have ham : Measurable a := hα.ennreal_ofReal
  have ham' : Measurable a' := hα'.ennreal_ofReal
  have hhinv : ∀ γ : Γ, ∀ m, h (γ.1 * m) = h m := fun γ m => by simp only [h, hinv']
  have e1 := lint_expand Γ μ a a' h (ham.aemeasurable.mul hh) ham' (ae_tsum_ofReal_eq_one Γ μ α' h0' hs')
  have e2 := lint_expand Γ μ a' a h (ham'.aemeasurable.mul hh) ham (ae_tsum_ofReal_eq_one Γ μ α h0 hs)
  have e3 := lint_swap Γ μ a a' h hhinv
  have hn : ∀ (β : G → ℝ) (hb : ∀ m, 0 ≤ β m) m, ‖(β m : ℂ) * F m‖ₑ = ENNReal.ofReal (β m) * h m :=
    fun β hb m => by rw [enorm_mul, enorm_ofReal_complex_of_nonneg _ (hb m)]
  have hfa : ∫⁻ m, a m * h m ∂μ < ∞ := by
    have := hint.2
    simpa only [HasFiniteIntegral, hn α h0] using this
  have hfa' : ∫⁻ m, a' m * h m ∂μ < ∞ := by rw [e2, ← e3, ← e1]; exact hfa
  have hcm : ∀ {β : G → ℝ}, Measurable β → AEStronglyMeasurable (fun m => (β m : ℂ)) μ := fun hb =>
    (Complex.measurable_ofReal.comp hb).aestronglyMeasurable
  have hcg : ∀ {β : G → ℝ}, Measurable β → ∀ γ : Γ, AEStronglyMeasurable (fun m => (β (γ.1 * m) : ℂ)) μ :=
    fun hb γ => (Complex.measurable_ofReal.comp (hb.comp (measurable_const_mul γ.1))).aestronglyMeasurable
  refine ⟨⟨(hcm hα').mul hF, ?_⟩, ?_⟩
  · simpa only [HasFiniteIntegral, hn α' h0'] using hfa'
  have hu : ∀ (β β' : G → ℝ) (hb : ∀ m, 0 ≤ β m) (hb' : ∀ m, 0 ≤ β' m) (γ : Γ) m,
      ‖(β m : ℂ) * F m * (β' (γ.1 * m) : ℂ)‖ₑ = ENNReal.ofReal (β m) * h m * ENNReal.ofReal (β' (γ.1 * m)) :=
    fun β β' hb hb' γ m => by rw [enorm_mul, hn β hb, enorm_ofReal_complex_of_nonneg _ (hb' _)]
  rw [int_expand Γ μ α α' F hs' (fun γ => ((hcm hα).mul hF).mul (hcg hα' γ)) ?_,
    int_expand Γ μ α' α F hs (fun γ => ((hcm hα').mul hF).mul (hcg hα γ)) ?_]
  · exact int_swap Γ μ α α' F hinv'
  · simp only [hu α' α h0' h0]
    rw [← e2]; exact hfa'.ne
  · simp only [hu α α' h0 h0']
    rw [← e1]; exact hfa.ne

end FundamentalDomainWeight
end C
end TwistedTraceFormula
end
end
section
open Matrix Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cv
open LocalHarmonicAnalysis.FlathNumberField Ch
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem Psi_ne {β : Type} [Fintype β] [DecidableEq β] {n : β → ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Type} [CommRing A] (e : (Σ b, Fin (n b)) ≃ ι) (g : ∀ b, GL (Fin (n b)) A) {a c : ι}
    (h : (e.symm a).1 ≠ (e.symm c).1) : (Psi e g).val a c = 0 := by
  obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨d, j⟩, rfl⟩ := e.surjective c
  exact blockDiagReindex_apply_of_ne e _ (by simpa using h) i j

theorem Psi_aT {β : Type} [Fintype β] [DecidableEq β] {n : β → ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : (Σ b, Fin (n b)) ≃ ι) (t : ∀ b, Fin (n b) → ℝ) :
    Psi e (fun b => (aT (t b) : GL (Fin (n b)) (AdeleRingProduct K))) =
      (aT (fun a => t (e.symm a).1 (e.symm a).2) : GL ι (AdeleRingProduct K)) := by
  refine Units.ext (Matrix.ext fun a c => ?_)
  obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨d, j⟩, rfl⟩ := e.surjective c
  show (Psi e _).val _ _ = (Matrix.diagonal fun i => eA _) _ _
  by_cases h : b = d
  · subst h
    rw [Psi_val, bM_apply_same_block]
    show (Matrix.diagonal fun i => eA _) _ _ = _
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      rw [Equiv.symm_apply_apply]
    · have : e ⟨b, i⟩ ≠ e ⟨b, j⟩ := fun q => hij (by simpa using e.injective q)
      simp [hij, this]
  · have : e ⟨b, i⟩ ≠ e ⟨d, j⟩ := fun q => h (by simpa using congrArg Sigma.fst (e.injective q))
    rw [Psi_val, blockDiagReindex_apply_of_ne _ _ h, Matrix.diagonal_apply_ne _ this]

theorem exists_e {β : Type} [Fintype β] [DecidableEq β] (f : Fin N → β) :
    ∃ (n : β → ℕ) (e : (Σ b, Fin (n b)) ≃ Fin N), ∀ a, (e.symm a).1 = f a := by
  refine ⟨fun b => Fintype.card {a // f a = b},
    (Equiv.sigmaCongrRight fun b => (Fintype.equivFin _).symm).trans (Equiv.sigmaFiberEquiv f), fun a => ?_⟩
  rfl

theorem siegel_reduction_blockDiagonal (K : Type) [Field K] [NumberField K] (N : ℕ) (I : Finset ℕ) :
    ∃ S : Set (GL (Fin N) (AdeleRingProduct K)), IsCompact S ∧ ∀ g : GL (Fin N) (AdeleRingProduct K), isBlockDiagonalFor I g.val → isBlockDiagonalFor I (g⁻¹).val →
      ∃ (γ : GL (Fin N) K) (t : Fin N → ℝ), ∃ z ∈ S, isBlockDiagonalFor I γ.val ∧ GeneralLinearGroup.map (φK K) γ * g = aT t * z := by
  let f : Fin N → Fin (I.card + 1) := fun a => ⟨bk I a, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  obtain ⟨n, e, he⟩ := exists_e f
  have hf : ∀ a c, (e.symm a).1 ≠ (e.symm c).1 → bk I a ≠ bk I c := fun a c h q => h (by
    rw [he, he]; exact Fin.ext q)
  have hf' : ∀ a c, bk I a ≠ bk I c → (e.symm a).1 ≠ (e.symm c).1 := fun a c h q => h (by
    rw [he, he] at q; exact congrArg Fin.val q)
  have hb : ∀ b, ∃ (S : Set (GL (Fin (n b)) (AdeleRingProduct K))), IsCompact S ∧ ∀ g : GL (Fin (n b)) (AdeleRingProduct K),
      ∃ (γ : GL (Fin (n b)) K) (t : Fin (n b) → ℝ), ∃ z ∈ S,
        GeneralLinearGroup.map (φK K) γ * g = aT t * z := fun b => by
    obtain ⟨χ, hχ⟩ := exists_chi (K := K) (ι := Fin (n b))
    let P : KD (adK χ) (Fin (n b)) := ⟨AdelicMaximalCompact₂ K _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
    obtain ⟨S, c, hS, hred⟩ := exists_compact_siegel_decomposition P
    refine ⟨S, hS, fun g => ?_⟩
    obtain ⟨γ, t, z, hz, -, q⟩ := hred g
    exact ⟨γ, t, z, hz, q⟩
  choose Sb hSb hred using hb
  refine ⟨Psi e '' Set.pi univ Sb, (isCompact_univ_pi hSb).image (Psi_cont e), fun g h1 h2 => ?_⟩
  obtain ⟨g', rfl⟩ := Psi_surj e g (fun a c h => h1 a c (hf a c h)) fun a c h => h2 a c (hf a c h)
  choose γ t z hz q using fun b => hred b (g' b)
  refine ⟨Psi e γ, fun a => t (e.symm a).1 (e.symm a).2, Psi e z, ⟨z, fun b _ => hz b, rfl⟩, fun a c h => Psi_ne e γ (hf' a c h), ?_⟩
  rw [Psi_map, ← Psi_mul, ← Psi_aT, ← Psi_mul]
  congr 1
  funext b
  exact q b
end TwistedTraceFormula.C.Cv
end
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.AntidiagonalForm
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms
variable {K : Type} [Field K] [NumberField K] {N k : ℕ}

theorem nz_columnMatrix_of_linearIndependent {F : Type} [Field F] {b : Fin k → Fin N → F} (hb : LinearIndependent F b) : HasNonzeroMaximalMinor (columnMatrix₄ b) := by
  classical
  let A : Matrix (Fin N) (Fin k) F := columnMatrix₄ b
  have hr : A.rank = k := by
    have h1 : Aᵀ.rank = k := by
      have : LinearIndependent F Aᵀ.row := hb
      simpa using this.rank_matrix
    rwa [Matrix.rank_transpose] at h1
  have key : ∀ (n : ℕ) (f : Fin n → Fin k → F), n = k → (∀ i, f i ∈ Set.range A.row) → LinearIndependent F f → HasNonzeroMaximalMinor A := by
    intro n f hn hf hli
    subst hn
    choose s hs using hf
    refine ⟨s, ?_⟩
    have e : (A.submatrix s id).row = f := funext fun i => hs i
    have u := Matrix.linearIndependent_rows_iff_isUnit.1 (e ▸ hli)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 u).ne_zero
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range A.row)
  exact key _ f (by rw [← Matrix.rank_eq_finrank_span_row, hr]) hf hli

section sc
variable {𝕜 : Type} [RCLike 𝕜]
theorem log_grm_scalar_mul_inv (u : 𝕜ˣ) (g : GL (Fin N) 𝕜) (B : Matrix (Fin N) (Fin k) 𝕜) (hB : HasNonzeroMaximalMinor B) :
    Real.log (auxiliaryConstruction₅ (((u • (1 : GL (Fin N) 𝕜) * g)⁻¹).val * B)) =
      -(2 * k * Real.log ‖(u : 𝕜)‖) + Real.log (auxiliaryConstruction₅ ((g⁻¹).val * B)) := by
  have hu : ‖(u : 𝕜)‖ ≠ 0 := norm_ne_zero_iff.2 u.ne_zero
  have e0 : ((u • (1 : GL (Fin N) 𝕜))⁻¹).val = ((u⁻¹ : 𝕜ˣ) : 𝕜) • (1 : Matrix (Fin N) (Fin N) 𝕜) := by
    rfl
  have e : ((u • (1 : GL (Fin N) 𝕜) * g)⁻¹).val * B =
      ((g⁻¹).val * B) * (((u⁻¹ : 𝕜ˣ) : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜)) := by
    rw [_root_.mul_inv_rev, Units.val_mul, e0]
    simp [Matrix.mul_assoc]
  rw [e, gramDet_mul_right, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow, Units.val_inv_eq_inv_val,
    norm_inv, Real.log_mul (by positivity) (gramDet_inv_mul_pos g B hB).ne', Real.log_pow, Real.log_pow, Real.log_inv]
  push_cast; ring
end sc

def dK (K : Type) [Field K] [NumberField K] : ℝ :=
  ((Fintype.card (AutomorphicRepresentationsGL.RP K) : ℝ) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP K)) * Real.log 2

theorem basisDegree_twoPowerScalar_mul (x : AutomorphicRepresentationsGL.GA K (Fin N)) (z : ℤ) (b : Matrix (Fin N) (Fin k) K) (hb : HasNonzeroMaximalMinor b) :
    degB (sc2 K z * x) b = degB x b + k * (z * dK K) := by
  have hR : ∀ w, Real.log (nuR w ((sc2 K z * x).1.1 w) b) / 2 =
      -(k * (z * Real.log 2)) + Real.log (nuR w (x.1.1 w) b) / 2 := by
    intro w
    rw [nuR_eq_gramDet, nuR_eq_gramDet]
    have := log_grm_scalar_mul_inv ((Units.mk0 (2 : ℝ) two_ne_zero) ^ z) (x.1.1 w) (b.map (AutomorphicRepresentationsGL.reE w)) (nz_map _ hb)
    have e : ‖(((Units.mk0 (2 : ℝ) two_ne_zero) ^ z : ℝˣ) : ℝ)‖ = (2 : ℝ) ^ z := by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow]; simp
    rw [e, Real.log_zpow] at this
    show Real.log (auxiliaryConstruction₅ ((((Units.mk0 (2 : ℝ) two_ne_zero) ^ z • (1 : GL (Fin N) ℝ) * x.1.1 w)⁻¹).val * _)) / 2 = _
    rw [this]; ring
  have hC : ∀ w, Real.log (nuC w ((sc2 K z * x).1.2 w) b) =
      -(2 * (k * (z * Real.log 2))) + Real.log (nuC w (x.1.2 w) b) := by
    intro w
    rw [nuC_eq_gramDet, nuC_eq_gramDet]
    have := log_grm_scalar_mul_inv ((Units.mk0 (2 : ℂ) two_ne_zero) ^ z) (x.1.2 w) (b.map (AutomorphicRepresentationsGL.coE w)) (nz_map _ hb)
    have e : ‖(((Units.mk0 (2 : ℂ) two_ne_zero) ^ z : ℂˣ) : ℂ)‖ = (2 : ℝ) ^ z := by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow]; simp
    rw [e, Real.log_zpow] at this
    show Real.log (auxiliaryConstruction₅ ((((Units.mk0 (2 : ℂ) two_ne_zero) ^ z • (1 : GL (Fin N) ℂ) * x.1.2 w)⁻¹).val * _)) = _
    rw [this]; ring
  have hF : (sc2 K z * x).2 = x.2 := one_mul _
  unfold degB
  simp only [hR, hC, hF, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_neg_distrib, dK]
  ring

theorem deg_sc (x : AutomorphicRepresentationsGL.GA K (Fin N)) (z : ℤ) (W : Submodule K (Fin N → K)) :
    deg (sc2 K z * x) W = deg x W + finrank K W * (z * dK K) := by
  refine basisDegree_twoPowerScalar_mul x z _ (nz_columnMatrix_of_linearIndependent ?_)
  exact (Module.finBasis K W).linearIndependent.map' W.subtype (Submodule.ker_subtype W)

end TwistedTraceFormula.C.AntidiagonalForm
end
end
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.AdaptedBasis₂
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms
variable {N l : ℕ}
theorem exists_inverse_pair_extending_finBasis {F : Type} [Field F] (W : Submodule F (Fin N → F)) : ∃ (l : ℕ)
    (M : Matrix (Fin N) (Fin (finrank F W) ⊕ Fin l) F) (L : Matrix (Fin (finrank F W) ⊕ Fin l) (Fin N) F)
    (e0 : Fin (finrank F W) ⊕ Fin l ≃ Fin N), M * L = 1 ∧ L * M = 1 ∧
      cM M = columnMatrix₄ fun j => ((Module.finBasis F W j : W) : Fin N → F) := by
  classical
  obtain ⟨W', hW⟩ := Submodule.exists_isCompl W
  let B : Basis (Fin (finrank F W) ⊕ Fin (finrank F W')) F (Fin N → F) :=
    ((Module.finBasis F W).prod (Module.finBasis F W')).map (Submodule.prodEquivOfIsCompl W W' hW)
  refine ⟨finrank F W', (Pi.basisFun F (Fin N)).toMatrix B, B.toMatrix (Pi.basisFun F (Fin N)),
    B.indexEquiv (Pi.basisFun F (Fin N)), Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  ext a j
  simp [Basis.toMatrix_apply, B, columnMatrix₄]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def bP (Q : Matrix (Fin N) (Fin l) E) : Fin l → Fin N → E := fun j a => star (Q a.rev j)
variable {k : ℕ}
theorem linearIndependent_bP_dL (M : Matrix (Fin N) (Fin k ⊕ Fin l) E) (L : Matrix (Fin k ⊕ Fin l) (Fin N) E) (h : L * M = 1) :
    LinearIndependent E (bP (dL L)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h1 : ∀ a, ∑ i, star (c i) * L (Sum.inr i) a = 0 := fun a => by
    have := congrArg star (congrFun hc a.rev)
    simpa [bP, dL, star_sum] using this
  have h2 : star (c j) = 0 := by
    have e : ∑ i, star (c i) * (L * M) (Sum.inr i) (Sum.inr j) = star (c j) := by
      rw [h]; simp [one_apply]
    rw [← e]
    simp only [mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul, h1, zero_mul]
  simpa using h2
theorem bP_mem_antidiagonalPerp (W : Submodule E (Fin N → E)) (M : Matrix (Fin N) (Fin (finrank E W) ⊕ Fin l) E)
    (L : Matrix (Fin (finrank E W) ⊕ Fin l) (Fin N) E) (h : L * M = 1)
    (hc : cM M = columnMatrix₄ fun j => ((Module.finBasis E W j : W) : Fin N → E)) (j : Fin l) :
    bP (dL L) j ∈ antidiagonalPerp W := by
  intro w hw
  set c := (Module.finBasis E W).repr ⟨w, hw⟩ with hcd
  have hw' : ∀ a, w a = ∑ i, c i * M a (Sum.inl i) := fun a => by
    have e := congrArg (fun u : W => (u : Fin N → E) a) ((Module.finBasis E W).sum_repr ⟨w, hw⟩)
    have e2 : ∀ i, M a (Sum.inl i) = ((Module.finBasis E W i : W) : Fin N → E) a := fun i =>
      congrFun (congrFun hc a) i
    simp only [e2]
    simp only [AddSubmonoidClass.coe_finset_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    exact e.symm
  have e1 : ∑ i, star (bP (dL L) j i) * w i.rev = ∑ a, L (Sum.inr j) a * w a := by
    rw [← Equiv.sum_comp Fin.revPerm (fun a => L (Sum.inr j) a * w a)]
    simp [bP, dL]
  rw [e1]
  simp only [hw', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e2 : (L * M) (Sum.inr j) (Sum.inl i) = 0 := by rw [h]; simp [one_apply]
  rw [mul_apply] at e2
  calc ∑ a, L (Sum.inr j) a * (c i * M a (Sum.inl i)) = c i * ∑ a, L (Sum.inr j) a * M a (Sum.inl i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    _ = 0 := by rw [e2, mul_zero]
theorem span_bP_dL_eq_perpJ (W : Submodule E (Fin N → E)) (M : Matrix (Fin N) (Fin (finrank E W) ⊕ Fin l) E)
    (L : Matrix (Fin (finrank E W) ⊕ Fin l) (Fin N) E) (e0 : Fin (finrank E W) ⊕ Fin l ≃ Fin N) (h : L * M = 1)
    (hc : cM M = columnMatrix₄ fun j => ((Module.finBasis E W j : W) : Fin N → E)) :
    Submodule.span E (Set.range (bP (dL L))) = antidiagonalPerp W := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact bP_mem_antidiagonalPerp W M L h hc j)
  · rw [finrank_span_eq_card (linearIndependent_bP_dL M L h)]
    have a := AntidiagonalForm.finrank_antidiagonalPerp_add_finrank W
    have b := Fintype.card_congr e0
    simp only [Fintype.card_sum, Fintype.card_fin] at b
    simp only [Module.finrank_fin_fun, Fintype.card_fin] at a ⊢
    omega
end TwistedTraceFormula.C.AdaptedBasis₂
end
end
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C
namespace AntidiagonalForm
section abs
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def shF (D : DegF K V) (s : ℝ) : DegF K V where
  deg W := D.deg W - s * finrank K W
  bot := by simp [D.bot]
  submod W W' := by
    have a := D.submod W W'
    have b := Submodule.finrank_sup_add_finrank_inf_eq W W'
    have c : (finrank K ↥(W ⊔ W') : ℝ) + finrank K ↥(W ⊓ W') = finrank K W + finrank K W' := by exact_mod_cast b
    have c' : s * (finrank K ↥(W ⊔ W') : ℝ) + s * finrank K ↥(W ⊓ W') = s * finrank K W + s * finrank K W' := by
      rw [← mul_add, ← mul_add, c]
    show D.deg W - _ + (D.deg W' - _) ≤ D.deg _ - _ + (D.deg _ - _)
    linarith
  fin k c := (D.fin k (c + s * k)).subset fun W hW => by
    refine ⟨hW.1, ?_⟩
    have := hW.2
    rw [hW.1] at this
    linarith

theorem shiftDegree_deg (D : DegF K V) (s : ℝ) (W : Submodule K V) : (shF D s).deg W = D.deg W - s * finrank K W := rfl

theorem shiftDegree_polygon (D : DegF K V) (s : ℝ) {k : ℕ} (hk : k ≤ finrank K V) : (shF D s).p k = D.p k - s * k := by
  have a := MaximalDegreePolygon.p_near (D := D) (D' := shF D s) (c := s) (δ := LinearEquiv.refl K V)
    (fun W => by simp [shiftDegree_deg]) hk
  have b := MaximalDegreePolygon.p_near (D := shF D s) (D' := D) (c := -s) (δ := LinearEquiv.refl K V)
    (fun W => by simp [shiftDegree_deg]) hk
  linarith

theorem shiftDegree_gap (D : DegF K V) (s : ℝ) {k : ℕ} (h1 : 1 ≤ k) (hk : k < finrank K V) : (shF D s).gap k = D.gap k := by
  unfold DegF.gap
  rw [shiftDegree_polygon D s hk.le, shiftDegree_polygon D s (by omega : k - 1 ≤ _), shiftDegree_polygon D s (by omega : k + 1 ≤ _)]
  push_cast [Nat.cast_sub h1]
  ring

theorem flag_abs (D D' : DegF K V) (perp : Submodule K V → Submodule K V) (δ : V ≃ₗ[K] V) (s R : ℝ) (hR : 0 ≤ R)
    (hd : Dual D D' perp) (hn : Near D (shF D' s) R δ) :
    (∀ j, 1 ≤ j → j < finrank K V →
      |(D.p (finrank K V - j) - ((finrank K V - j : ℕ) : ℝ) / (finrank K V : ℝ) * D.deg ⊤) -
        (D.p j - (j : ℝ) / (finrank K V : ℝ) * D.deg ⊤)| ≤ 2 * R * j) ∧
    (∀ j, 1 ≤ j → j < finrank K V → D.gap j - 4 * R * j ≤ D.gap (finrank K V - j)) ∧
    ∀ j (W W' : Submodule K V), 1 ≤ j → j < finrank K V → 6 * R * j < D.gap j →
      finrank K W = j → D.deg W = D.p j → finrank K W' = finrank K V - j → D.deg W' = D.p (finrank K V - j) →
      W.map δ.toLinearMap = perp W' := by
  obtain ⟨d1, d2⟩ := (hn3 K V D D').1 perp hd
  obtain ⟨n1, n2, n3⟩ := (hn3 K V D (shF D' s)).2 R δ hR hn
  obtain ⟨p0, pn, -⟩ := hn1 K V D
  generalize hnn : finrank K V = n at *
  have gp : ∀ j, 1 ≤ j → j < n → D.gap j - 4 * R * j ≤ D.gap (n - j) := by
    intro j h1 hj
    have g := n2 j h1 hj
    rw [shiftDegree_gap D' s h1 (by omega)] at g
    have e : D'.gap j = D.gap (n - j) := by
      unfold DegF.gap
      rw [d1 j hj.le, d1 (j - 1) (by omega), d1 (j + 1) (by omega),
        show n - (j - 1) = n - j + 1 by omega, show n - (j + 1) = n - j - 1 by omega]
      ring
    linarith
  refine ⟨fun j h1 hj => ?_, gp, fun j W W' h1 hj hg hW e hW' e' => ?_⟩
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have a := abs_le.1 (n1 n le_rfl)
    have b := abs_le.1 (n1 j hj.le)
    rw [shiftDegree_polygon D' s (by omega), d1 n le_rfl, Nat.sub_self, p0, pn] at a
    rw [shiftDegree_polygon D' s (by omega), d1 j hj.le] at b
    set T := D.deg ⊤
    set u := s + 2 * T / n with hu
    have un : u * n = s * n + 2 * T := by rw [hu]; field_simp
    have u1 : u ≤ R := by
      refine le_of_mul_le_mul_right ?_ hn0
      linarith [a.1]
    have u2 : -R ≤ u := by
      refine le_of_mul_le_mul_right ?_ hn0
      linarith [a.2]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have ex : (D.p (n - j) - ((n - j : ℕ) : ℝ) / (n : ℝ) * T) - (D.p j - (j : ℝ) / (n : ℝ) * T) =
        (D.p (n - j) - T - s * j - D.p j) + j * u := by
      rw [hu]; push_cast [Nat.cast_sub hj.le]; field_simp; ring
    rw [ex, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left u1 hj0, mul_le_mul_of_nonneg_left u2 hj0]
  · have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hg' := gp j h1 hj
    have hpos : 0 < D.gap (n - j) := by nlinarith [mul_nonneg hR hj0]
    have r : finrank K (perp W') = j := by
      have := hd.2.2.1 W'
      omega
    have d := d2 j W' h1 hj hpos hW' e'
    refine n3 j W (perp W') h1 hj hg hW r e ?_
    rw [shiftDegree_deg, shiftDegree_polygon D' s (by omega), d, r]
end abs

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

def glE (γ : GL (Fin N) E) : (Fin N → E) ≃ₗ[E] (Fin N → E) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' γ.val) (Matrix.toLin' (γ⁻¹).val)
    (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])

theorem near_of (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (x : AdelicGeneralLinear E N) (γ : GL (Fin N) E) (k : ℤ) (z : AdelicGeneralLinear E N) (R : ℝ)
    (hz : thJ x * z = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * (sc2 E k * x)) (l1 : lip z ≤ R) (l2 : lip z⁻¹ ≤ R) :
    Near (adelicDegreeFunction h2 x) (shF (adelicDegreeFunction h2 (thJ x)) (k * dK E)) R (glE γ) := by
  have hA : ∀ W : Submodule E (Fin N → E), deg (thJ x * z) (W.map (glE γ).toLinearMap) =
      deg x W + finrank E W * (k * dK E) := fun W => by
    rw [hz, ← deg_sc]
    exact (h1 E N (sc2 E k * x)).2.1 γ W
  intro W
  constructor
  · have a := (h1 E N (thJ x * z)).2.2.2.1 z⁻¹ (W.map (glE γ).toLinearMap)
    rw [mul_inv_cancel_right, hA, LinearEquiv.finrank_map_eq] at a
    rw [shiftDegree_deg, LinearEquiv.finrank_map_eq]
    have hr : (0 : ℝ) ≤ finrank E W := Nat.cast_nonneg _
    show deg x W - _ ≤ deg (thJ x) _ - _
    nlinarith [mul_le_mul_of_nonneg_left l2 hr]
  · have a := (h1 E N (thJ x)).2.2.2.1 z W
    have e : (W.map (glE γ).symm.toLinearMap).map (glE γ).toLinearMap = W := by
      rw [← Submodule.map_comp]; ext v; simp
    have b := hA (W.map (glE γ).symm.toLinearMap)
    rw [e, LinearEquiv.finrank_map_eq] at b
    rw [shiftDegree_deg]
    have hr : (0 : ℝ) ≤ finrank E W := Nat.cast_nonneg _
    show deg (thJ x) W - _ - _ ≤ deg x _
    nlinarith [mul_le_mul_of_nonneg_left l1 hr]
end AntidiagonalForm

theorem polygonSymmetryOfKernelSupport_holds : PolygonSymmetryOfKernelSupport := by
  intro h1 hdu E _ _ _ N h2 h R x γ k hR hS hne
  obtain ⟨l1, l2⟩ := hS _ hne
  have hz : thJ x * ((thJ x)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E k * x) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * (sc2 E k * x) := by
    simp only [mul_assoc, mul_inv_cancel_left]
  have hn := AntidiagonalForm.near_of h1 h2 x γ k _ R hz l1 l2
  have hd : Dual (adelicDegreeFunction h2 x) (adelicDegreeFunction h2 (thJ x)) antidiagonalPerp :=
    ⟨AntidiagonalForm.antidiagonalPerp_antidiagonalPerp, fun W W' => AntidiagonalForm.antidiagonalPerp_antitone, AntidiagonalForm.finrank_antidiagonalPerp_add_finrank, fun W => hdu E N x W⟩
  have r := AntidiagonalForm.flag_abs _ _ antidiagonalPerp _ _ R hR hd hn
  simp only [Module.finrank_fin_fun] at r
  exact r
end TwistedTraceFormula.C
end
end
section
open NumberField Matrix Module Set
open scoped Pointwise
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cl
open LocalHarmonicAnalysis.FlathNumberField Ch
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem deg_le_p (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (W : Submodule K (Fin N → K)) :
    deg x W ≤ (adelicDegreeFunction h x).p (finrank K W) := by
  have hb : BddAbove (deg x '' {W' : Submodule K (Fin N → K) | finrank K W' = finrank K W}) := by
    obtain ⟨b, hb⟩ := (((h K N x).2.2 (finrank K W) (deg x W)).image (deg x)).bddAbove
    refine ⟨max b (deg x W), ?_⟩
    rintro _ ⟨W', hW', rfl⟩
    rcases le_total (deg x W) (deg x W') with h' | h'
    · exact (hb ⟨W', ⟨hW', h'⟩, rfl⟩).trans (le_max_left _ _)
    · exact h'.trans (le_max_right _ _)
  have h1 : deg x W ≤ (adelicDegreeFunction h x).dm (finrank K W) := le_csSup hb ⟨W, rfl, rfl⟩
  exact h1.trans ((hn1 K _ (adelicDegreeFunction h x)).2.2.2.1 _ (Submodule.finrank_le W))
theorem deg_rat (h1 : DegreeInvariance) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (γ : GL (Fin N) K) (V : Submodule K (Fin N → K)) :
    ∃ W : Submodule K (Fin N → K), finrank K W = finrank K V ∧ deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) V = deg x W := by
  have e : (V.map (toLin' (γ⁻¹).val)).map (toLin' γ.val) = V := by
    rw [← Submodule.map_comp, ← toLin'_mul, Units.mul_inv, toLin'_one, Submodule.map_id]
  refine ⟨V.map (toLin' (γ⁻¹).val), le_antisymm (Submodule.finrank_map_le _ _) ?_, ?_⟩
  · calc finrank K V = finrank K ((V.map (toLin' (γ⁻¹).val)).map (toLin' γ.val)) := by rw [e]
      _ ≤ _ := Submodule.finrank_map_le _ _
  · have := (h1 K N x).2.1 γ (V.map (toLin' (γ⁻¹).val)); rwa [e] at this
theorem rk_std {k : ℕ} (hk : k ≤ N) : finrank K (standardFlagSubspace K N k) = k := by
  rw [← span_range_sb_eq_stdW hk, finrank_span_eq_card (linearIndependent_sb hk), Fintype.card_fin]

theorem pol_nonneg (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) {k : ℕ} (hk : k ≤ N) : 0 ≤ pol h x k := by
  have hn : finrank K (Fin N → K) = N := finrank_fin_fun K
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : k = 0 := by omega
    subst h0
    have := (hn1 K _ (adelicDegreeFunction h x)).1
    simp [pol, this]
  have a := MaximalDegreePolygon.le_hull (n := N) (f := (adelicDegreeFunction h x).dm) (k := k) (a := 0) (b := N) (Nat.zero_le _) hk le_rfl
  have hp : (adelicDegreeFunction h x).p k = MaximalDegreePolygon.hull N (adelicDegreeFunction h x).dm k := by rw [MaximalDegreePolygon.p_eq, hn]
  have d0 := MaximalDegreePolygon.maxDegree_zero (adelicDegreeFunction h x)
  have dN : (adelicDegreeFunction h x).dm N = deg x ⊤ := by
    have := MaximalDegreePolygon.maxDegree_finrank (adelicDegreeFunction h x)
    rw [hn] at this
    exact this
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [MaximalDegreePolygon.ch, if_neg (by omega), d0, dN] at a
  unfold pol
  rw [hp]
  have e : (((N : ℝ) - k) * 0 + ((k : ℝ) - (0 : ℕ)) * deg x ⊤) / ((N : ℝ) - (0 : ℕ)) = (k : ℝ) / N * deg x ⊤ := by
    push_cast
    simp only [sub_zero, mul_zero, zero_add]
    ring
  linarith

theorem pol_top (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (hN : 1 ≤ N) : (adelicDegreeFunction h x).p N = deg x ⊤ := by
  have := (hn1 K _ (adelicDegreeFunction h x)).2.1
  rw [finrank_fin_fun] at this
  exact this

theorem adelicGeneralLinearMap_mul (a b : GL (Fin N) (AdeleRingProduct K)) : tG (a * b) = tG a * tG b :=
  isClosedEmbedding_jG.injective (by rw [map_mul, jG_tG_eq_self, jG_tG_eq_self, jG_tG_eq_self])

theorem exp_l (e : ℤ) : Real.exp (e * Real.log 2) = (2 : ℝ) ^ e := by
  rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]

theorem sc_aT (e : ℤ) : sc2 K (N := N) e = tG (aT fun _ => (e : ℝ) * Real.log 2 : GL (Fin N) (AdeleRingProduct K)) := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) (by rw [snd_one]; rfl)
  · have e1 : ((sc2 K (N := N) e).1.1 w).val =
        (((Units.mk0 (2 : ℝ) two_ne_zero) ^ e : ℝˣ) : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := rfl
    have e2 : ((tG (aT fun _ => (e : ℝ) * Real.log 2 : GL (Fin N) (AdeleRingProduct K))).1.1 w).val =
        (aT fun _ => (e : ℝ) * Real.log 2 : GL (Fin N) (AdeleRingProduct K)).val.map (eR w) := rfl
    rw [e1, e2, aT_val]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.map_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq]
      show _ = Real.exp _
      rw [exp_l, Units.val_zpow_eq_zpow_val]
      simp
    · simp [hab]
  · have e1 : ((sc2 K (N := N) e).1.2 w).val =
        (((Units.mk0 (2 : ℂ) two_ne_zero) ^ e : ℂˣ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
    have e2 : ((tG (aT fun _ => (e : ℝ) * Real.log 2 : GL (Fin N) (AdeleRingProduct K))).1.2 w).val =
        (aT fun _ => (e : ℝ) * Real.log 2 : GL (Fin N) (AdeleRingProduct K)).val.map (eC w) := rfl
    rw [e1, e2, aT_val]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.map_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq]
      show _ = ((Real.exp _ : ℝ) : ℂ)
      rw [exp_l, Units.val_zpow_eq_zpow_val]
      simp
    · simp [hab]

theorem cov (h1 : DegreeInvariance) (h : DegreeSupermodularNorthcott) (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∃ (S : Set (AutomorphicRepresentationsGL.GA K (Fin N))) (A : ℝ), IsCompact S ∧ 0 ≤ A ∧ ∀ (Q : ℝ) (x : AutomorphicRepresentationsGL.GA K (Fin N)), 0 ≤ Q →
      (∀ k, 1 ≤ k → k < N → pol h x k ≤ Q) →
      ∃ (γ : GL (Fin N) K) (e : ℤ) (m : Fin N → ℤ), (∀ i, |(m i : ℝ)| ≤ A * (Q + 1)) ∧ ∃ z ∈ S,
        sc2 K e * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) = tG (aT (fun i => (m i : ℝ)) : GL (Fin N) (AdeleRingProduct K)) * z := by
  obtain ⟨χ, hχ⟩ := exists_chi (K := K) (ι := Fin N)
  let P : KD (adK χ) (Fin N) := ⟨AdelicMaximalCompact₂ K _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  obtain ⟨S, c, hS, hred⟩ := exists_compact_siegel_decomposition P
  obtain ⟨B, hB0, hB⟩ := lip_cpt h1 (isClosedEmbedding_jG.isCompact_preimage (hS.union hS.inv))
  set dK : ℝ := Fintype.card (AutomorphicRepresentationsGL.RP K) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) with hdK
  have dpos : 0 < dK := by
    have a0 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.RP K) := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP K) := Nat.cast_nonneg _
    rcases nonempty_realPlace_or_complexPlace₂ K with w | w
    · have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.RP K) := by exact_mod_cast Fintype.card_pos_iff.2 w
      linarith
    · have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.CP K) := by exact_mod_cast Fintype.card_pos_iff.2 w
      linarith
  let cF : ℕ → ℝ := fun k => if hk : k ≤ N then
    ∑ᶠ v : Pl K, Real.log (nuF v (1 : GL (Fin N) (Fv K v)) (columnMatrix₄ (sb K hk))) else 0
  let M0 : ℝ := ∑ k ∈ Finset.range (N + 1), |cF k|
  have hM00 : 0 ≤ M0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM0 : ∀ k, k ≤ N → |cF k| ≤ M0 := fun k hk =>
    Finset.single_le_sum (f := fun k => |cF k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  have hdeg : ∀ k (hk : k ≤ N) (t : Fin N → ℝ), deg (tG (aT t : GL (Fin N) (AdeleRingProduct K))) (standardFlagSubspace K N k) =
      dK * ∑ j : Fin k, t (Fin.castLE hk j) - cF k := by
    intro k hk t; rw [deg_aT h1 hk t]; simp only [cF, dif_pos hk, hdK]
  set a0 : ℝ := 2 * N * B + 2 * M0 with ha0
  have a00 : 0 ≤ a0 := by positivity
  set D : ℝ := |c| + (1 + a0) / dK with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨jG ⁻¹' (((aT : (Fin N → ℝ) → GL (Fin N) (AdeleRingProduct K)) '' Set.pi univ fun _ => Icc 0 1) * S),
    (N + 1) * D + 3,
    isClosedEmbedding_jG.isCompact_preimage (((isCompact_univ_pi fun _ => isCompact_Icc).image aT_cont).mul hS),
    by positivity, fun Q x hQ polarization_condition => ?_⟩
  obtain ⟨γ, t, z, hz, hct, e⟩ := hred (jG x)
  have e' : jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) = aT t * z := by rw [map_mul, adelicEmbedding_rational_eq_map]; exact e
  set A := tG (aT t : GL (Fin N) (AdeleRingProduct K)) with hA
  have hx' : AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x = A * tG z := isClosedEmbedding_jG.injective (by rw [e', map_mul, hA, jG_tG_eq_self, jG_tG_eq_self])
  have hz1 : tG z ∈ jG ⁻¹' (S ∪ S⁻¹) := Or.inl (by show jG (tG z) ∈ S; rw [jG_tG_eq_self]; exact hz)
  have hz2 : (tG z)⁻¹ ∈ jG ⁻¹' (S ∪ S⁻¹) := Or.inr (by show jG (tG z)⁻¹ ∈ S⁻¹; rw [map_inv, jG_tG_eq_self]; exact Set.inv_mem_inv.2 hz)
  have up : ∀ W, deg A W ≤ deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) W + finrank K W * B := fun W => by
    have := hB _ hz1 A W; rw [← hx'] at this; linarith
  have lo : ∀ W, deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) W - finrank K W * B ≤ deg A W := fun W => by
    have := hB _ hz2 (A * tG z) W; rw [mul_inv_cancel_right, ← hx'] at this; exact this
  set τ : ℝ := (∑ j, t j) / N with hτ
  have hsum : ∑ j, (t j - τ) = 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hτ]
    field_simp
    ring
  have hU : ∀ k (hk : k ≤ N), 1 ≤ k → ∑ j : Fin k, (t (Fin.castLE hk j) - τ) ≤ (Q + a0) / dK := by
    intro k hk h1k
    obtain ⟨W, hW, hdW⟩ := deg_rat h1 x γ (standardFlagSubspace K N k)
    rw [rk_std hk] at hW
    have a1 := up (standardFlagSubspace K N k)
    rw [hdeg k hk t, rk_std hk, hdW] at a1
    have p1 := deg_le_p h x W
    rw [hW] at p1
    have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have p2 : (adelicDegreeFunction h x).p k ≤ Q + (k : ℝ) / N * deg x ⊤ := by
      rcases lt_or_eq_of_le hk with hk' | rfl
      · have := polarization_condition k h1k hk'
        simp only [pol] at this
        linarith
      · rw [pol_top h x h1k, div_self hNr.ne', one_mul]; linarith
    obtain ⟨W', hW', hdW'⟩ := deg_rat h1 x γ (standardFlagSubspace K N N)
    rw [rk_std le_rfl] at hW'
    have a2 := lo (standardFlagSubspace K N N)
    rw [hdeg N le_rfl t, rk_std le_rfl, hdW',
      Submodule.eq_top_of_finrank_eq (hW'.trans (finrank_fin_fun K).symm)] at a2
    have e2 : ∑ j : Fin N, t (Fin.castLE le_rfl j) = ∑ j, t j := Finset.sum_congr rfl fun j _ => rfl
    rw [e2] at a2
    set lam : ℝ := (k : ℝ) / N with hlam
    have l0 : 0 ≤ lam := by positivity
    have l1 : lam ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hNr.le
    have lN : lam * N = k := by rw [hlam]; field_simp
    have kτ : (k : ℝ) * τ = lam * ∑ j, t j := by rw [hτ, hlam]; ring
    have a3 := mul_le_mul_of_nonneg_left a2 l0
    have a4 : -(lam * cF N) ≤ M0 := by
      have b1 : |lam * cF N| ≤ |cF N| := by
        rw [abs_mul, abs_of_nonneg l0]
        exact mul_le_of_le_one_left (abs_nonneg _) l1
      linarith [neg_abs_le (lam * cF N), hM0 N le_rfl]
    have a5 : cF k ≤ M0 := (le_abs_self _).trans (hM0 k hk)
    have a6 : (k : ℝ) * B ≤ N * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hB0
    have a7 : lam * (N * B) = k * B := by rw [← mul_assoc, lN]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, kτ,
      le_div_iff₀ dpos]
    linarith
  have U0 : 0 ≤ (Q + a0) / dK := by positivity
  have bd := abs_le_of_almost_antitone_of_partial_sums_le (fun i => t i - τ) c ((Q + a0) / dK) 0
    (fun i j hij => by have := hct i j hij; show t j - τ ≤ t i - τ + c; linarith) hU hsum.ge
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set e0 : ℤ := ⌊τ / Real.log 2⌋ with he0
  have f1 : (e0 : ℝ) * Real.log 2 ≤ τ := (le_div_iff₀ l0).1 (Int.floor_le _)
  have f2 : τ < ((e0 : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ l0).1 (Int.lt_floor_add_one _)
  let m : Fin N → ℤ := fun i => ⌊t i - e0 * Real.log 2⌋
  let r : Fin N → ℝ := fun i => t i - e0 * Real.log 2 - m i
  have g1 : ∀ i, (m i : ℝ) ≤ t i - e0 * Real.log 2 := fun i => Int.floor_le _
  have g2 : ∀ i, t i - e0 * Real.log 2 < m i + 1 := fun i => Int.lt_floor_add_one _
  refine ⟨γ, -e0, m, fun i => ?_, tG (aT r * z), ?_, ?_⟩
  · have b := bd i
    simp only [abs_zero, zero_add] at b
    rw [abs_of_nonneg U0] at b
    have b' := abs_le.1 b
    have u1 : (Q + a0) / dK ≤ (1 + a0) / dK * (Q + 1) := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ dpos.le
      nlinarith [mul_nonneg a00 hQ]
    have u2 : |c| ≤ |c| * (Q + 1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    have u3 : D * (Q + 1) = |c| * (Q + 1) + (1 + a0) / dK * (Q + 1) := by rw [hD]; ring
    have u4 : ((N : ℝ) + 1) * (|c| + (Q + a0) / dK) ≤ ((N : ℝ) + 1) * (D * (Q + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have u5 : (((N : ℝ) + 1) * D + 3) * (Q + 1) = ((N : ℝ) + 1) * (D * (Q + 1)) + 3 * (Q + 1) := by ring
    rw [u5, abs_le]
    have f3 := g1 i
    have f4 := g2 i
    constructor <;> nlinarith [b'.1, b'.2]
  · rw [mem_preimage, jG_tG_eq_self]
    exact Set.mul_mem_mul ⟨r, fun i _ => ⟨sub_nonneg.2 (g1 i), by have := g2 i; show _ - _ ≤ (1 : ℝ); linarith⟩, rfl⟩ hz
  · have ee : (fun _ => ((-e0 : ℤ) : ℝ) * Real.log 2) + t = (fun i => (m i : ℝ)) + r := by
      funext i
      simp only [Pi.add_apply, r]
      push_cast
      ring
    have q1 : tG ((aT r : GL (Fin N) (AdeleRingProduct K)) * z) = tG (aT r : GL (Fin N) (AdeleRingProduct K)) * tG z := adelicGeneralLinearMap_mul _ _
    have q2 : ∀ a b : Fin N → ℝ, tG (aT a : GL (Fin N) (AdeleRingProduct K)) * tG (aT b : GL (Fin N) (AdeleRingProduct K)) =
        tG (aT (a + b) : GL (Fin N) (AdeleRingProduct K)) := fun a b => by rw [← adelicGeneralLinearMap_mul, aT_add]
    rw [q1, hx', sc_aT, ← mul_assoc, ← mul_assoc, hA, q2, q2, ee]
end TwistedTraceFormula.C.Cl
end
end
