import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.EulerPoincareTestFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.PluckerVector
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
def TruncatedIntegralHomotopyEstimate : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : UnitaryTraceFormula.LatticeDatumChoices E n) (h2 : DegreeSupermodularNorthcott) (χ : ℝ → ℝ),
  IsCutoffProfile χ → TwistedTraceFormula.LocLem (N := n + 1) → TwistedTraceFormula.NullHomotopicDivergenceLocalForm (N := n + 1) → (n + 1) / 2 + 1 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) →
  ∀ (δ : AutomorphicRepresentationsGL.CP E → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i))
    (k k' hh : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) (J : Subgroup (SimpleTraceFormula.GF E (n + 1))),
    (∀ i : AutomorphicRepresentationsGL.CP E, Chain (w i) (k i)) → (∀ i : AutomorphicRepresentationsGL.CP E, Chain (w i) (k' i)) →
    (∀ i : AutomorphicRepresentationsGL.CP E, Ker (w i) (hh i) ∧ LowersDegreeByOne (hh i) ∧ ∀ x, k i x - k' i x = dK (w i) 1 (hh i) x) →
    IsOpen (J : Set (SimpleTraceFormula.GF E (n + 1))) → IsCompact (J : Set (SimpleTraceFormula.GF E (n + 1))) →
    (∀ j ∈ J, ∀ y, φ (j * y) = φ y ∧ φ (y * j) = φ y) → HasCompactSupport φ →
    Tendsto (fun T => TwistedTraceFormula.JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (k i)) φ) -
      TwistedTraceFormula.JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (k' i)) φ)) atTop (𝓝 0)
def TruncatedIntegralAsymptConstant : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : UnitaryTraceFormula.LatticeDatumChoices E n) (h2 : DegreeSupermodularNorthcott) (χ : ℝ → ℝ),
  IsCutoffProfile χ → TwistedTraceFormula.LocLem (N := n + 1) → (n + 1) / 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) →
  ∀ (δ : AutomorphicRepresentationsGL.CP E → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i))
    (J : Subgroup (SimpleTraceFormula.GF E (n + 1))), IsOpen (J : Set (SimpleTraceFormula.GF E (n + 1))) → IsCompact (J : Set (SimpleTraceFormula.GF E (n + 1))) →
  ∃ C T1 : ℝ, ∀ A : ℝ, ∃ (r : ℕ) (CA : ℝ), ∀ (R B T T' : ℝ) (k : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i))
    (φ : SimpleTraceFormula.GF E (n + 1) → ℂ), 1 ≤ R → 1 ≤ B → T1 * R ≤ T → T ≤ T' → (∀ i : AutomorphicRepresentationsGL.CP E, Chain (w i) (k i)) →
    (∀ (i : AutomorphicRepresentationsGL.CP E) y, k i y ≠ 0 → memExpEntryBall R y) → (∀ i : AutomorphicRepresentationsGL.CP E, CnK r (k i) ≤ B) →
    (∀ j ∈ J, ∀ y, φ (j * y) = φ y ∧ φ (y * j) = φ y) → (∀ y, ‖φ y‖ ≤ B) →
    (∀ y, φ y ≠ 0 → lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≤ R ∧ lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹ ≤ R) →
    ‖TwistedTraceFormula.JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (k i)) φ) -
      TwistedTraceFormula.JT d (FT h2 χ T') (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (k i)) φ)‖ ≤
      CA * Real.exp (C * R) * B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-A * T)
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
variable {N : ℕ}
def ProfileProduct (N : ℕ) (ρ : Fin (N / 2) → ℝ → ℝ) (T : ℝ) (v : Fin (N / 2) → ℝ) : ℝ :=
  ∏ j, ρ j (v j / T - ((j : ℝ) + 1) * ((N : ℝ) - ((j : ℝ) + 1)))
def SymmetricBreakSet (N : ℕ) (B : Finset (Fin (N / 2))) : Finset ℕ := B.image (fun j : Fin (N / 2) => (j : ℕ) + 1) ∪ B.image (fun j : Fin (N / 2) => N - ((j : ℕ) + 1))
structure IsAdmissibleProfile (N : ℕ) (B : Finset (Fin (N / 2))) (r : ℕ) (c : ℝ) (ρ : Fin (N / 2) → ℝ → ℝ) : Prop where
  sm : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ρ j)
  supp : ∀ j s, 1 / 2 < s → ρ j s = 0
  flat : ∀ j, j ∉ B → ∀ s ≤ 0, ρ j s = ρ j 0
  profileEqZeroOfNeg : ∀ j ∈ B, ∀ s < 0, ρ j s = 0
  bd : ∀ j, ∀ m ≤ r, ∀ s, |iteratedDeriv m (ρ j) s| ≤ c
def BreakInduction : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → PolygonSymmetryOfKernelSupport → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)], TwistedTraceFormula.LocLem (N := N) →
  ∀ (B : Finset (Fin (N / 2))) (U : Finset (AutomorphicRepresentationsGL.CP E)) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (δ : AutomorphicRepresentationsGL.CP E → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i))
    (μ : Measure (AdelicLeviType E N (SymmetricBreakSet N B))) (α : AdelicLeviType E N (SymmetricBreakSet N B) → ℝ),
    B.Nonempty → N / 2 + 1 ≤ U.card + B.card → IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) →
    IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → μ.IsHaarMeasure →
    FdW ((RationalLeviTwoPowerGroup E (N := N) (SymmetricBreakSet N B)).subgroupOf (AdelicLevi₂ E (SymmetricBreakSet N B))) α →
  ∃ C T1 : ℝ, ∀ A : ℝ, ∃ (r : ℕ) (CA : ℝ), ∀ (R Bd T c : ℝ) (ρ : Fin (N / 2) → ℝ → ℝ) (t : ProductTestFunction₄ E N)
    (k : ∀ i, GC N → CochainMatrix N (δ i)), 1 ≤ R → 1 ≤ Bd → T1 * R ≤ T → IsAdmissibleProfile N B r c ρ →
    (∀ i ∈ U, Chain (w i) (k i) ∧ (∀ y, k i y ≠ 0 → memExpEntryBall R y) ∧ CnK r (k i) ≤ Bd ∧
      ∀ m : GC N, inM (SymmetricBreakSet N B) (m : Matrix (Fin N) (Fin N) ℂ) → t.fi i m = cT (SymmetricBreakSet N B) (fun y => fk (w i) (k i) (AntidiagonalPermGL N * y)) m) →
    (∀ i ∉ U, (∀ y, t.fi i y ≠ 0 → memExpEntryBall R y) ∧ SmK (fun y => (Matrix.of fun (_ _ : Unit) => t.fi i y : Matrix Unit Unit ℂ)) ∧
      DerivativeSupNorm r (t.fi i) ≤ Bd ∧ ∀ g ∈ (SymmetricComplexGL N).K, inM (SymmetricBreakSet N B) (g : Matrix (Fin N) (Fin N) ℂ) → ∀ y, t.fi i ((TwistedTraceFormula.thJ g)⁻¹ * y * g) = t.fi i y) →
    (∀ j ∈ J, ∀ y, t.ff (j * y) = t.ff y ∧ t.ff (y * j) = t.ff y) → HasCompactSupport t.ff → (∀ y, ‖t.ff y‖ ≤ Bd) →
    (∀ y, t.ff y ≠ 0 → lip ((1, y) : AdelicGeneralLinear E N) ≤ R ∧ lip ((1, y) : AdelicGeneralLinear E N)⁻¹ ≤ R) →
    (∀ y, ∀ g ∈ LeviMaximalCompact₃ E (N := N) (SymmetricBreakSet N B), g.1 = 1 → t.ff ((thJ g).2⁻¹ * y * g.2) = t.ff y) →
    ‖LevelIntegral (SymmetricBreakSet N B) μ α (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N B) m) t.fn id‖ ≤
      CA * c ^ (N / 2) * Real.exp (C * R) * Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-A * T)
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
variable {N : ℕ}
def IsSmoothAlongLevi (I : Finset ℕ) (φ : GC N → ℂ) : Prop := ∀ x : GC N, inM I (x : Matrix (Fin N) (Fin N) ℂ) →
  ∃ F : Matrix (Fin N) (Fin N) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ᶠ y : GC N in 𝓝 x, inM I (y : Matrix (Fin N) (Fin N) ℂ) → φ y = F (y : Matrix (Fin N) (Fin N) ℂ)
def iteratedRightDeriv : List (SymmetricComplexGL N).g → (GC N → ℂ) → GC N → ℂ
  | [], φ => φ
  | Z :: l, φ => UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (iteratedRightDeriv l φ)
def HasBoundedLeviDerivs (I : Finset ℕ) (r : ℕ) (φ : GC N → ℂ) (B : ℝ) : Prop := ∀ l : List (SymmetricComplexGL N).g, l.length ≤ r →
  (∀ Z ∈ l, inM I Z.1 ∧ ∀ a b, ‖Z.1 a b‖ ≤ 1) → ∀ x : GC N, inM I (x : Matrix (Fin N) (Fin N) ℂ) → ‖iteratedRightDeriv l φ x‖ ≤ B
structure IsLeviAdmissibleField (I : Finset ℕ) (ψ : GC N → Matrix (Fin N) (Fin N) ℂ) (R : ℝ) (r : ℕ) (B : ℝ) : Prop where
  sm : ∀ A : Matrix (Fin N) (Fin N) ℂ, IsSmoothAlongLevi ∅ fun y => (A * ψ y).trace
  val : ∀ y : GC N, ∃ A A', IsHermitianBlockOrthogonal I A ∧ IsHermitianBlockOrthogonal I A' ∧ ψ y = A + Complex.I • A'
  eqv : ∀ g ∈ (SymmetricComplexGL N).K, inM I (g : Matrix (Fin N) (Fin N) ℂ) → ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) →
    ψ ((TwistedTraceFormula.thJ g)⁻¹ * y * g) = ((g⁻¹ : GC N) : Matrix _ _ ℂ) * ψ y * (g : Matrix (Fin N) (Fin N) ℂ)
  supp : ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → ψ y ≠ 0 → memExpEntryBall R y
  bd : ∀ A : Matrix (Fin N) (Fin N) ℂ, (∀ a b, ‖A a b‖ ≤ 1) → HasBoundedLeviDerivs I r (fun y => (A * ψ y).trace) B
def LocLem' : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ), IsThetaStableBreakSet N I → I.Nonempty →
  ∀ r : ℕ, ∃ C : ℝ, ∀ (R B : ℝ) (k : GC N → CochainMatrix N δ), 1 ≤ R → Chain w k → (∀ y, k y ≠ 0 → memExpEntryBall R y) → CnK r k ≤ B →
    ∃ ψ, IsLeviAdmissibleField I ψ (C * R) r (C * Real.exp (C * R) * B) ∧
      ∀ m : GC N, inM I (m : Matrix (Fin N) (Fin N) ℂ) → cT I (fun y => fk w k (AntidiagonalPermGL N * y)) m = dv ψ m
def ConstantTermIsLevelData : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ), IsThetaStableBreakSet N I →
  ∀ r : ℕ, ∃ C : ℝ, ∀ (R B : ℝ) (k : GC N → CochainMatrix N δ), 1 ≤ R → Chain w k → (∀ y, k y ≠ 0 → memExpEntryBall R y) → CnK r k ≤ B →
    IsSmoothAlongLevi I (cT I fun y => fk w k (AntidiagonalPermGL N * y)) ∧ HasBoundedLeviDerivs I r (cT I fun y => fk w k (AntidiagonalPermGL N * y)) (C * Real.exp (C * R) * B) ∧
    (∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → cT I (fun y => fk w k (AntidiagonalPermGL N * y)) y ≠ 0 → memExpEntryBall (C * R) y) ∧
    ∀ g ∈ (SymmetricComplexGL N).K, inM I (g : Matrix (Fin N) (Fin N) ℂ) → ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) →
      cT I (fun y => fk w k (AntidiagonalPermGL N * y)) ((TwistedTraceFormula.thJ g)⁻¹ * y * g) = cT I (fun y => fk w k (AntidiagonalPermGL N * y)) y
abbrev RelativeUnipotentIndex (N : ℕ) (I I' : Finset ℕ) := {p : Fin N × Fin N // bk I p.1 = bk I p.2 ∧ bk I' p.1 < bk I' p.2}
def nV (I I' : Finset ℕ) (u : RelativeUnipotentIndex N I I' → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + of fun a b => if h : bk I a = bk I b ∧ bk I' a < bk I' b then u ⟨(a, b), h⟩ else 0
def complexRelativeConstantTerm (I I' : Finset ℕ) (φ : GC N → ℂ) (m : GC N) : ℂ := ∫ u, fM φ ((m : Matrix (Fin N) (Fin N) ℂ) * nV I I' u)
def ConstantTermsCompose : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I I' : Finset ℕ) (k : GC N → CochainMatrix N δ),
  I ⊆ I' → Chain w k → ∀ m : GC N, inM I' (m : Matrix (Fin N) (Fin N) ℂ) →
    cT I' (fun y => fk w k (AntidiagonalPermGL N * y)) m = complexRelativeConstantTerm I I' (cT I fun y => fk w k (AntidiagonalPermGL N * y)) m
variable {E : Type} [Field E] [NumberField E]
structure LeviLevelData [IsCMField E] (I Ik : Finset ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (R : ℝ) (r : ℕ) (B : ℝ)
    (S : Set (AutomorphicRepresentationsGL.CP E)) (t : ProductTestFunction₄ E N) : Prop where
  sm : ∀ w ∈ S, IsSmoothAlongLevi I (t.fi w)
  bd : ∀ w ∈ S, HasBoundedLeviDerivs I r (t.fi w) B
  sup : ∀ w ∈ S, ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → t.fi w y ≠ 0 → memExpEntryBall R y
  inv : ∀ w ∈ S, ∀ g ∈ (SymmetricComplexGL N).K, inM Ik (g : Matrix (Fin N) (Fin N) ℂ) → ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) →
    t.fi w ((TwistedTraceFormula.thJ g)⁻¹ * y * g) = t.fi w y
  jinv : ∀ j ∈ J, isBlockDiagonalFor I j.val → ∀ y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I y.val → t.ff (j * y) = t.ff y ∧ t.ff (y * j) = t.ff y
  finite_compactSupport : ∃ Q : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), IsCompact Q ∧ ∀ y, isBlockDiagonalFor I y.val → t.ff y ≠ 0 → y ∈ Q
  finite_bound₂ : ∀ y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I y.val → ‖t.ff y‖ ≤ B
  finite_support_condition : ∀ y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I y.val → t.ff y ≠ 0 →
    lip (((1, 1), y) : AdelicGeneralLinear E N) ≤ R ∧ lip (((1, 1), y) : AdelicGeneralLinear E N)⁻¹ ≤ R
  finite_invariance : ∀ k ∈ LeviMaximalCompact₃ E (N := N) Ik, ∀ y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I y.val → t.ff ((thJ k).2⁻¹ * y * k.2) = t.ff y
def LeviIntegrationByParts : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → PolygonSymmetryOfKernelSupport → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (I : Finset ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))), IsThetaStableBreakSet N I → IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) →
  IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → ∃ C T1 : ℝ, ∀ (r : ℕ) (R B : ℝ) (w : AutomorphicRepresentationsGL.CP E) (ψ : GC N → Matrix (Fin N) (Fin N) ℂ)
  (t : ProductTestFunction₄ E N) (G : (Fin (N / 2) → ℝ) → ℝ) (T : ℝ) (μ : Measure (AdelicLeviType E N I)) (α : AdelicLeviType E N I → ℝ)
  (αQ : ℕ → AdelicLeviType E N I → ℝ) (β : ℕ → AdelicGeneralLinear E N → AdelicGeneralLinear E N), 1 ≤ R → 1 ≤ r → T1 * R ≤ T → μ.IsHaarMeasure →
  IsLeviAdmissibleField I ψ R r B → LeviLevelData I I J R r B {w}ᶜ t →
  (∀ m : GC N, inM I (m : Matrix (Fin N) (Fin N) ℂ) → t.fi w m = dv ψ m) →
  ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
  (∀ m ∈ AdelicLevi₂ E (N := N) I, G (halfPolygonVector h2 m) ≠ 0 → standardFlagPolygonIndicator h2 I m = 1 → ∀ j ∈ I, T ≤ (adelicDegreeFunction h2 m).gap j + (adelicDegreeFunction h2 m).gap (N - j)) →
  (∀ m ∈ AdelicLevi₂ E (N := N) I, ∀ i : Fin (N / 2), fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) ≠ 0 →
    T ≤ (adelicDegreeFunction h2 m).gap ((i : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((i : ℕ) + 1))) →
  FdW ((RationalLeviTwoPowerGroup E (N := N) I).subgroupOf (AdelicLevi₂ E I)) α →
  (∀ i, FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) I (I ∪ {i, N - i})).subgroupOf (AdelicLevi₂ E I)) (αQ i)) →
  (∀ i, IwP I (I ∪ {i, N - i}) (β i)) →
  LevelIntegral I μ α (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I m) t.fn id =
    -∑ i : Fin (N / 2), if (i : ℕ) + 1 ∈ I then 0 else
      LevelIntegral I μ (αQ (i + 1)) (fun m => fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) * standardFlagPolygonIndicator h2 (I ∪ {(i : ℕ) + 1, N - (i + 1)}) m)
        (t.upd w fun y => lq ((i : ℕ) + 1) (ψ y)).fn (β ((i : ℕ) + 1))
def LeviUnfolding : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → PolygonSymmetryOfKernelSupport → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (I I' : Finset ℕ) (i : ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))), IsThetaStableBreakSet N I → i ∉ I → 1 ≤ i → 2 * i ≤ N →
  I' = I ∪ {i, N - i} → IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) →
  ∀ (μ : Measure (AdelicLeviType E N I)) (μ' : Measure (AdelicLeviType E N I')) (ν : Measure (AdelicRelativeUnipotent E N I I')) (αQ : AdelicLeviType E N I → ℝ) (α' : AdelicLeviType E N I' → ℝ),
  μ.IsHaarMeasure → μ'.IsHaarMeasure → ν.IsHaarMeasure →
  FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E I)) αQ → FdW ((RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E I')) α' →
  ∀ L : ℝ, ∃ (r : ℕ) (c₀ : ℂ) (C C' T1 : ℝ), ∀ (R B : ℝ) (t : ProductTestFunction₄ E N) (G : (Fin (N / 2) → ℝ) → ℝ) (T : ℝ)
  (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N), 1 ≤ R → 1 ≤ B → T1 * R ≤ T → LeviLevelData I I' J R r B Set.univ t →
  (∀ y, |G y| ≤ 1) → HasCompactSupport G → Measurable G → (∀ v, G v ≠ 0 → ∀ j, v j ≤ L * T) → Measurable β → IwP I I' β →
  (∀ m ∈ AdelicLevi₂ E (N := N) I, G (halfPolygonVector h2 m) ≠ 0 → T ≤ (adelicDegreeFunction h2 m).gap i + (adelicDegreeFunction h2 m).gap (N - i)) →
  ‖LevelIntegral I μ αQ (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I' m) t.fn β -
    c₀ * LevelIntegral I' μ' α' (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I' m) (cTh I I' ν t.fn) id‖ ≤
      C' * Real.exp (C * R) * B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T)
def ConstantTermStep : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
  (I I' : Finset ℕ) (i : ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))), IsThetaStableBreakSet N I → i ∉ I → 1 ≤ i → 2 * i ≤ N → I' = I ∪ {i, N - i} →
  IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) →
  ∀ ν : Measure (AdelicRelativeUnipotent E N I I'), ν.IsHaarMeasure → ∃ c₁ : ℂ, ∀ r : ℕ, ∃ C : ℝ, ∀ (R B : ℝ) (t : ProductTestFunction₄ E N), 1 ≤ R → 1 ≤ B →
    LeviLevelData I I' J R r B Set.univ t → ∃ t' : ProductTestFunction₄ E N, LeviLevelData I' I' J (C * R) r (C * Real.exp (C * R) * B) Set.univ t' ∧
      (∀ m ∈ AdelicLevi₂ E (N := N) I', cTh I I' ν t.fn m = c₁ * t'.fn m) ∧
      ∀ w (y : GC N), inM I' (y : Matrix (Fin N) (Fin N) ℂ) → t'.fi w y = complexRelativeConstantTerm I I' (t.fi w) y
def MeasurableIwasawaPartExists : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (I I' : Finset ℕ),
  I ⊆ I' → ∃ β : AdelicGeneralLinear E N → AdelicGeneralLinear E N, Measurable β ∧ IwP I I' β
def LeviBreakInduction : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → PolygonSymmetryOfKernelSupport → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)], LocLem' (N := N) → ConstantTermIsLevelData (N := N) → ConstantTermsCompose (N := N) →
  ∀ (B : Finset (Fin (N / 2))) (U : Finset (AutomorphicRepresentationsGL.CP E)) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (δ : AutomorphicRepresentationsGL.CP E → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i))
    (μ : Measure (AdelicLeviType E N (SymmetricBreakSet N B))) (α : AdelicLeviType E N (SymmetricBreakSet N B) → ℝ),
    B.Nonempty → N / 2 + 1 ≤ U.card + B.card → IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) →
    IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → μ.IsHaarMeasure →
    FdW ((RationalLeviTwoPowerGroup E (N := N) (SymmetricBreakSet N B)).subgroupOf (AdelicLevi₂ E (SymmetricBreakSet N B))) α →
  ∃ (r r' : ℕ) (C C' T1 : ℝ), ∀ (R Bd T c : ℝ) (ρ : Fin (N / 2) → ℝ → ℝ) (t : ProductTestFunction₄ E N)
    (k : ∀ i, GC N → CochainMatrix N (δ i)), 1 ≤ R → 1 ≤ Bd → T1 * R ≤ T → IsAdmissibleProfile N B r' c ρ →
    (∀ i ∈ U, Chain (w i) (k i) ∧ (∀ y, k i y ≠ 0 → memExpEntryBall R y) ∧ CnK r (k i) ≤ Bd ∧
      ∀ m : GC N, inM (SymmetricBreakSet N B) (m : Matrix (Fin N) (Fin N) ℂ) → t.fi i m = cT (SymmetricBreakSet N B) (fun y => fk (w i) (k i) (AntidiagonalPermGL N * y)) m) →
    LeviLevelData (SymmetricBreakSet N B) (SymmetricBreakSet N B) J R r Bd (↑U)ᶜ t →
    ‖LevelIntegral (SymmetricBreakSet N B) μ α (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N B) m) t.fn id‖ ≤
      C' * c ^ (N / 2) * Real.exp (C * R) * Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T)
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
variable {N : ℕ}
def DivJ' : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (r : ℕ), ∃ C : ℝ, ∀ (R B : ℝ)
  (h : GC N → CochainMatrix N δ), 1 ≤ R → Ker w h → LowersDegreeByOne h → (∀ y, h y ≠ 0 → memExpEntryBall R y) → CnK r h ≤ B →
    ∃ ψ, IsLeviAdmissibleField ∅ ψ (C * R) r (C * Real.exp (C * R) * B) ∧ ∀ m : GC N, fk w (dK w 1 h) (AntidiagonalPermGL N * m) = dv ψ m
def TruncatedIntegralHomotopyEstimateCompact : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : UnitaryTraceFormula.LatticeDatumChoices E n) (h2 : DegreeSupermodularNorthcott) (χ : ℝ → ℝ),
  IsCutoffProfile χ → LocLem' (N := n + 1) → ConstantTermIsLevelData (N := n + 1) → ConstantTermsCompose (N := n + 1) → DivJ' (N := n + 1) → (n + 1) / 2 + 1 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) →
  ∀ (δ : AutomorphicRepresentationsGL.CP E → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i))
    (k k' hh : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) (J : Subgroup (SimpleTraceFormula.GF E (n + 1))),
    (∀ i : AutomorphicRepresentationsGL.CP E, Chain (w i) (k i)) → (∀ i : AutomorphicRepresentationsGL.CP E, Chain (w i) (k' i)) →
    (∀ i : AutomorphicRepresentationsGL.CP E, Ker (w i) (hh i) ∧ LowersDegreeByOne (hh i) ∧ ∀ x, k i x - k' i x = dK (w i) 1 (hh i) x) →
    IsOpen (J : Set (SimpleTraceFormula.GF E (n + 1))) → IsCompact (J : Set (SimpleTraceFormula.GF E (n + 1))) →
    (∀ j ∈ J, ∀ y, φ (j * y) = φ y ∧ φ (y * j) = φ y) → HasCompactSupport φ →
    Tendsto (fun T => TwistedTraceFormula.JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (k i)) φ) -
      TwistedTraceFormula.JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (k' i)) φ)) atTop (𝓝 0)
def TruncatedIntegralAsymptConstOneRate : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : UnitaryTraceFormula.LatticeDatumChoices E n) (h2 : DegreeSupermodularNorthcott) (χ : ℝ → ℝ),
  IsCutoffProfile χ → LocLem' (N := n + 1) → ConstantTermIsLevelData (N := n + 1) → ConstantTermsCompose (N := n + 1) → (n + 1) / 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) →
  ∀ (δ : AutomorphicRepresentationsGL.CP E → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i))
    (J : Subgroup (SimpleTraceFormula.GF E (n + 1))), IsOpen (J : Set (SimpleTraceFormula.GF E (n + 1))) → IsCompact (J : Set (SimpleTraceFormula.GF E (n + 1))) →
  ∃ (r : ℕ) (C C' T1 : ℝ), ∀ (R B T T' : ℝ) (k : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i))
    (φ : SimpleTraceFormula.GF E (n + 1) → ℂ), 1 ≤ R → 1 ≤ B → T1 * R ≤ T → T ≤ T' → (∀ i : AutomorphicRepresentationsGL.CP E, Chain (w i) (k i)) →
    (∀ (i : AutomorphicRepresentationsGL.CP E) y, k i y ≠ 0 → memExpEntryBall R y) → (∀ i : AutomorphicRepresentationsGL.CP E, CnK r (k i) ≤ B) →
    (∀ j ∈ J, ∀ y, φ (j * y) = φ y ∧ φ (y * j) = φ y) → HasCompactSupport φ → (∀ y, ‖φ y‖ ≤ B) →
    (∀ y, φ y ≠ 0 → lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≤ R ∧ lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹ ≤ R) →
    ‖TwistedTraceFormula.JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (k i)) φ) -
      TwistedTraceFormula.JT d (FT h2 χ T') (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (k i)) φ)‖ ≤
      C' * Real.exp (C * R) * B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T)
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
def TruncationEqOneOnCompact : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (h2 : DegreeSupermodularNorthcott) (χ : ℝ → ℝ), IsCutoffProfile χ →
  ∀ Q : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1))), IsCompact Q →
    ∀ᶠ T in atTop, ∀ γ ∈ SimpleTraceFormula.Gam E (n + 1) (Real.log 2), ∀ y ∈ Q, FT h2 χ T (γ * y) = 1
def TruncationInvariantCompactSupport : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) [MeasurableSpace (AutomorphicRepresentationsGL.GA E (Fin (n + 1)))]
  [BorelSpace (AutomorphicRepresentationsGL.GA E (Fin (n + 1)))] (h2 : DegreeSupermodularNorthcott) (χ : ℝ → ℝ), IsCutoffProfile χ → ∀ T : ℝ, 0 < T →
    (∀ γ ∈ SimpleTraceFormula.Gam E (n + 1) (Real.log 2), ∀ x : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), FT h2 χ T (γ * x) = FT h2 χ T x) ∧
    Measurable (FT h2 χ T : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ) ∧
    (∀ x : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), 0 ≤ FT h2 χ T x ∧ FT h2 χ T x ≤ 1) ∧
    ∃ Ω : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1))), IsCompact Ω ∧ ∀ x : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), FT h2 χ T x ≠ 0 →
      ∃ γ ∈ SimpleTraceFormula.Gam E (n + 1) (Real.log 2), γ * x ∈ Ω
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
def LeviIntegrationByPartsTsupport : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → PolygonSymmetryOfKernelSupport → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (I : Finset ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))), IsThetaStableBreakSet N I → IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) →
  IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → ∃ C T1 : ℝ, ∀ (r : ℕ) (R B : ℝ) (w : AutomorphicRepresentationsGL.CP E) (ψ : GC N → Matrix (Fin N) (Fin N) ℂ)
  (t : ProductTestFunction₄ E N) (G : (Fin (N / 2) → ℝ) → ℝ) (T : ℝ) (μ : Measure (AdelicLeviType E N I)) (α : AdelicLeviType E N I → ℝ)
  (αQ : ℕ → AdelicLeviType E N I → ℝ) (β : ℕ → AdelicGeneralLinear E N → AdelicGeneralLinear E N), 1 ≤ R → 1 ≤ r → T1 * R ≤ T → μ.IsHaarMeasure →
  IsLeviAdmissibleField I ψ R r B → LeviLevelData I I J R r B {w}ᶜ t →
  (∀ m : GC N, inM I (m : Matrix (Fin N) (Fin N) ℂ) → t.fi w m = dv ψ m) →
  ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
  (∀ m ∈ AdelicLevi₂ E (N := N) I, halfPolygonVector h2 m ∈ tsupport G → standardFlagPolygonIndicator h2 I m = 1 → ∀ j ∈ I, T ≤ (adelicDegreeFunction h2 m).gap j + (adelicDegreeFunction h2 m).gap (N - j)) →
  (∀ m ∈ AdelicLevi₂ E (N := N) I, ∀ i : Fin (N / 2), fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) ≠ 0 →
    T ≤ (adelicDegreeFunction h2 m).gap ((i : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((i : ℕ) + 1))) →
  FdW ((RationalLeviTwoPowerGroup E (N := N) I).subgroupOf (AdelicLevi₂ E I)) α →
  (∀ i, FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) I (I ∪ {i, N - i})).subgroupOf (AdelicLevi₂ E I)) (αQ i)) →
  (∀ i, IwP I (I ∪ {i, N - i}) (β i)) →
  LevelIntegral I μ α (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I m) t.fn id =
    -∑ i : Fin (N / 2), if (i : ℕ) + 1 ∈ I then 0 else
      LevelIntegral I μ (αQ (i + 1)) (fun m => fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) * standardFlagPolygonIndicator h2 (I ∪ {(i : ℕ) + 1, N - (i + 1)}) m)
        (t.upd w fun y => lq ((i : ℕ) + 1) (ψ y)).fn (β ((i : ℕ) + 1))
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
def LeviHaarRightExpInvariant : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
  (I : Finset ℕ) (μ : Measure (AdelicLeviType E N I)) (w : AutomorphicRepresentationsGL.CP E) (Y : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) (h : AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s) ∈ AdelicLevi₂ E (N := N) I),
  IsThetaStableBreakSet N I → μ.IsHaarMeasure → Yᴴ = Y → inM I Y → μ.map (· * (⟨_, h⟩ : AdelicLeviType E N I)) = μ
def PolygonDifferentiableAlongExp : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott) (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (x : AdelicGeneralLinear E N) (w : AutomorphicRepresentationsGL.CP E)
  (Y : Matrix (Fin N) (Fin N) ℂ) (i : Fin (N / 2)), Yᴴ = Y → 0 < (adelicDegreeFunction h2 x).gap ((i : ℕ) + 1) → 0 < (adelicDegreeFunction h2 x).gap (N - ((i : ℕ) + 1)) →
  DifferentiableAt ℝ (fun s : ℝ => halfPolygonVector h2 (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) i) 0 ∧
  ∀ b k : GC N, isBlockUpperTriangularFor {(i : ℕ) + 1, N - ((i : ℕ) + 1)} (b : Matrix (Fin N) (Fin N) ℂ) → k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) → x.1.2 w = b * k →
    deg x (standardFlagSubspace E N ((i : ℕ) + 1)) = (adelicDegreeFunction h2 x).p ((i : ℕ) + 1) →
    deg x (standardFlagSubspace E N (N - ((i : ℕ) + 1))) = (adelicDegreeFunction h2 x).p (N - ((i : ℕ) + 1)) →
    HasDerivAt (fun s : ℝ => halfPolygonVector h2 (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) i)
      (lq ((i : ℕ) + 1) ((k : Matrix (Fin N) (Fin N) ℂ) * Y * ((k⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ))).re 0
def HermitianOrthonormalBasisExists : Prop := ∀ (N : ℕ) (I : Finset ℕ), IsThetaStableBreakSet N I → ∃ (d : ℕ) (Y : Fin d → (SymmetricComplexGL N).g), (∀ j, IsHermitianBlockOrthogonal I (Y j).1) ∧
  (∀ a b, ((Y a).1 * (Y b).1).trace = if a = b then 1 else 0) ∧
  (∀ A A', IsHermitianBlockOrthogonal I A → IsHermitianBlockOrthogonal I A' → A + Complex.I • A' = ∑ j, ((Y j).1 * (A + Complex.I • A')).trace • (Y j).1) ∧
  ∀ ψ : GC N → Matrix (Fin N) (Fin N) ℂ, (∀ A : Matrix (Fin N) (Fin N) ℂ, IsSmoothAlongLevi ∅ fun y => (A * ψ y).trace) →
    (∀ y : GC N, ∃ A A', IsHermitianBlockOrthogonal I A ∧ IsHermitianBlockOrthogonal I A' ∧ ψ y = A + Complex.I • A') →
    ∀ m : GC N, inM I (m : Matrix (Fin N) (Fin N) ℂ) → dv ψ m = ∑ j, twJ (Y j) (fun y => ((Y j).1 * ψ y).trace) m
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
def LeviLinearFormVanishes : Prop := ∀ (N : ℕ) (I : Finset ℕ), IsThetaStableBreakSet N I → ∀ j ∈ I, ∀ Z : Matrix (Fin N) (Fin N) ℂ, IsHermitianBlockOrthogonal I Z → lq j Z = 0
def LeviCompactPreservesHermitian : Prop := ∀ (N : ℕ) (I : Finset ℕ) (k : GC N), k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) → inM I (k : Matrix (Fin N) (Fin N) ℂ) →
  ∀ Z : Matrix (Fin N) (Fin N) ℂ, IsHermitianBlockOrthogonal I Z → IsHermitianBlockOrthogonal I ((k : Matrix (Fin N) (Fin N) ℂ) * Z * ((k⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ))
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FiniteTestFunction₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def fF {k : ℕ} (b : Matrix (Fin N) (Fin k) K) (g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : ℝ :=
  ∑ᶠ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) g) b)

theorem fF_mul_of_integral {k : ℕ} (b : Matrix (Fin N) (Fin k) K) (g u : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))
    (hu : ∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) : fF b (g * u) = fF b g := by
  unfold fF
  congr 1
  funext v
  congr 1
  rw [map_mul, MinorNorms.nuF_eq_maxMinorNorm, MinorNorms.nuF_eq_maxMinorNorm, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  exact MinorNorms.muF_integralGLSubgroup (inv_mem (hu v)) _ _

theorem near_integralGLSubgroup : ∀ᶠ u in 𝓝 (1 : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)),
    ∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
  have h := MatrixEntryBounds₄.ev_gl (N := N) (MatrixEntryBounds₄.isOpen_integral_finiteAdeles (K := K)) (by simp) (by simp)
  refine h.mono fun u hu v => Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩
  · exact (hu i j).1 v
  · have : ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) u)⁻¹) = GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) u⁻¹ := (map_inv _ _).symm
    rw [this]
    exact (hu i j).2 v

theorem continuous_fF {k : ℕ} (b : Matrix (Fin N) (Fin k) K) : Continuous (fF b) := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_).continuous
  have t : Tendsto (fun y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) => g⁻¹ * y) (𝓝 g) (𝓝 1) := by
    have : Continuous (fun y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) => g⁻¹ * y) := continuous_const.mul continuous_id
    exact this.tendsto' g 1 (inv_mul_cancel g)
  refine (t.eventually near_integralGLSubgroup).mono fun y hy => ?_
  have := fF_mul_of_integral b g _ hy
  rwa [mul_inv_cancel_left] at this

theorem continuous_nuR (w : AutomorphicRepresentationsGL.RP K) {k : ℕ} (b : Matrix (Fin N) (Fin k) K) : Continuous fun g : GL (Fin N) ℝ => nuR w g b := by
  unfold nuR
  have c : Continuous fun g : GL (Fin N) ℝ => (g⁻¹).val * b.map (AutomorphicRepresentationsGL.reE w) :=
    (Units.continuous_coe_inv).matrix_mul continuous_const
  exact (c.matrix_transpose.matrix_mul c).matrix_det

theorem continuous_nuC (w : AutomorphicRepresentationsGL.CP K) {k : ℕ} (b : Matrix (Fin N) (Fin k) K) : Continuous fun g : GL (Fin N) ℂ => nuC w g b := by
  unfold nuC
  have c : Continuous fun g : GL (Fin N) ℂ => (g⁻¹).val * b.map (AutomorphicRepresentationsGL.coE w) :=
    (Units.continuous_coe_inv).matrix_mul continuous_const
  exact Complex.continuous_re.comp (c.matrix_conjTranspose.matrix_mul c).matrix_det

variable [MeasurableSpace (AutomorphicRepresentationsGL.GA K (Fin N))] [BorelSpace (AutomorphicRepresentationsGL.GA K (Fin N))]

theorem measurable_basisDegree {k : ℕ} (b : Matrix (Fin N) (Fin k) K) : Measurable fun x : AutomorphicRepresentationsGL.GA K (Fin N) => degB x b := by
  have hR : ∀ w : AutomorphicRepresentationsGL.RP K, Measurable fun x : AutomorphicRepresentationsGL.GA K (Fin N) => Real.log (nuR w (x.1.1 w) b) / 2 := fun w =>
    (((continuous_nuR w b).comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))).measurable.log).div_const 2
  have hC : ∀ w : AutomorphicRepresentationsGL.CP K, Measurable fun x : AutomorphicRepresentationsGL.GA K (Fin N) => Real.log (nuC w (x.1.2 w) b) := fun w =>
    ((continuous_nuC w b).comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))).measurable.log
  have hF : Measurable fun x : AutomorphicRepresentationsGL.GA K (Fin N) => fF b x.2 := ((continuous_fF b).comp continuous_snd).measurable
  unfold degB
  exact ((Finset.measurable_sum _ fun w _ => hR w).neg.sub (Finset.measurable_sum _ fun w _ => hC w)).sub hF

theorem deg_meas (W : Submodule K (Fin N → K)) : Measurable fun x : AutomorphicRepresentationsGL.GA K (Fin N) => deg x W := measurable_basisDegree _

theorem cntK : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable

theorem countable_submodule_pi : Countable (Submodule K (Fin N → K)) := by
  have : Countable K := cntK
  have : Function.Surjective fun s : Finset (Fin N → K) => Submodule.span K (s : Set (Fin N → K)) := fun W => by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian W : W.FG)
    exact ⟨s, hs⟩
  exact this.countable

theorem measurable_degF_dm (h : DegreeSupermodularNorthcott) (k : ℕ) : Measurable fun x : AutomorphicRepresentationsGL.GA K (Fin N) => (adelicDegreeFunction h x).dm k := by
  have e : (fun x : AutomorphicRepresentationsGL.GA K (Fin N) => (adelicDegreeFunction h x).dm k) =
      fun x => ⨆ W : {W : Submodule K (Fin N → K) | finrank K W = k}, deg x W.1 := by
    funext x
    exact sSup_image'
  rw [e]
  have : Countable (Submodule K (Fin N → K)) := countable_submodule_pi
  exact Measurable.iSup fun W => deg_meas W.1

theorem p_meas (h : DegreeSupermodularNorthcott) (k : ℕ) : Measurable fun x : AutomorphicRepresentationsGL.GA K (Fin N) => (adelicDegreeFunction h x).p k := by
  let J := {q : ℕ × ℕ // q.1 ≤ k ∧ k ≤ q.2 ∧ q.2 ≤ finrank K (Fin N → K)}
  let F : J → AutomorphicRepresentationsGL.GA K (Fin N) → ℝ := fun j x => if j.1.1 = j.1.2 then (adelicDegreeFunction h x).dm k else
    (((j.1.2 : ℝ) - k) * (adelicDegreeFunction h x).dm j.1.1 + ((k : ℝ) - j.1.1) * (adelicDegreeFunction h x).dm j.1.2) / ((j.1.2 : ℝ) - j.1.1)
  have e : (fun x : AutomorphicRepresentationsGL.GA K (Fin N) => (adelicDegreeFunction h x).p k) = fun x => ⨆ j, F j x := by
    funext x
    unfold DegF.p iSup
    congr 1
    ext y
    constructor
    · rintro ⟨a, b, h1, h2, h3, rfl⟩
      exact ⟨⟨(a, b), h1, h2, h3⟩, rfl⟩
    · rintro ⟨⟨⟨a, b⟩, h1, h2, h3⟩, rfl⟩
      exact ⟨a, b, h1, h2, h3, rfl⟩
  rw [e]
  refine Measurable.iSup fun j => ?_
  by_cases hj : j.1.1 = j.1.2
  · simp only [F, if_pos hj]; exact measurable_degF_dm h k
  · simp only [F, if_neg hj]
    exact (((measurable_degF_dm h _).const_mul _).add ((measurable_degF_dm h _).const_mul _)).div_const _

theorem pol_meas (h : DegreeSupermodularNorthcott) (k : ℕ) : Measurable fun x : AutomorphicRepresentationsGL.GA K (Fin N) => pol h x k :=
  (p_meas h k).sub ((deg_meas ⊤).const_mul _)

theorem measurable_FT [IsCMField K] (h : DegreeSupermodularNorthcott) {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (T : ℝ) :
    Measurable (FT h χ T : AutomorphicRepresentationsGL.GA K (Fin N) → ℝ) := by
  unfold FT
  refine Finset.measurable_prod _ fun i _ => ?_
  have hc : Measurable χ := hχ.sm.continuous.measurable
  refine hc.comp ?_
  unfold halfPolygonVector
  exact (((pol_meas h _).add (pol_meas h _)).div_const _).sub_const _

end FiniteTestFunction₂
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
namespace LevelDataPolygons
theorem nonneg_of_concave_of_ends_zero (a : ℕ → ℝ) (N : ℕ) (h0 : a 0 = 0) (hN : a N = 0)
    (hc : ∀ k, 1 ≤ k → k < N → 0 ≤ 2 * a k - a (k - 1) - a (k + 1)) : ∀ k ≤ N, 0 ≤ a k := by
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image (Finset.range (N + 1)) a ⟨0, by simp⟩
  have key : ∀ n, n ≤ N → a n = a k0 → 0 ≤ a k0 := by
    intro n
    induction n with
    | zero => intro _ e; rw [← e, h0]
    | succ n ih =>
      intro hn e
      by_cases hN' : n + 1 = N
      · rw [← e, hN', hN]
      · have h1 := hc (n + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        have h2 := hmin n (by simp; omega)
        have h3 := hmin (n + 2) (by simp; omega)
        have : a n = a k0 := by
          have e' : a (n + 1 + 1) = a (n + 2) := rfl
          linarith
        exact ih (by omega) this
  have hk : 0 ≤ a k0 := key k0 (by simpa [Nat.lt_succ_iff] using hk0) rfl
  intro k hk'
  exact hk.trans (hmin k (by simp; omega))
theorem gap_abs (a : ℕ → ℝ) (N i : ℕ) (T : ℝ) (hT : 0 ≤ T) (h0 : a 0 = 0) (hN : a N = 0) (hi : 1 ≤ i) (hi2 : 2 * i ≤ N)
    (hlow : T * ((i : ℝ) * ((N : ℝ) - i)) ≤ a i + a (N - i))
    (hup : ∀ k, 1 ≤ k → 2 * k ≤ N → a k + a (N - k) ≤ T * ((k : ℝ) * ((N : ℝ) - k) + 1 / 2)) :
    T ≤ (2 * a i - a (i - 1) - a (i + 1)) + (2 * a (N - i) - a (N - i - 1) - a (N - i + 1)) := by
  have gen : ∀ k, k ≤ N → a k + a (N - k) ≤ T * ((k : ℝ) * ((N : ℝ) - k) + 1 / 2) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [Nat.sub_zero, h0, hN]; push_cast; nlinarith
    rcases Nat.lt_or_ge k N with hkN | hkN
    · rcases Nat.le_total (2 * k) N with h | h
      · exact hup k hk0 h
      · have := hup (N - k) (by omega) (by omega)
        have e : N - (N - k) = k := by omega
        rw [e] at this
        have c : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := by push_cast [Nat.cast_sub hk]; ring
        rw [c] at this
        have e2 : ((N : ℝ) - k) * ((N : ℝ) - ((N : ℝ) - k)) = (k : ℝ) * ((N : ℝ) - k) := by ring
        rw [e2] at this
        linarith
    · have : k = N := by omega
      subst this
      simp only [Nat.sub_self, h0, hN]; push_cast; nlinarith
  have g1 := gen (i - 1) (by omega)
  have g2 := gen (i + 1) (by omega)
  have e1 : N - (i - 1) = N - i + 1 := by omega
  have e2 : N - (i + 1) = N - i - 1 := by omega
  rw [e1] at g1
  rw [e2] at g2
  have c1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by push_cast [Nat.cast_sub hi]; ring
  rw [c1] at g1
  push_cast at g2
  nlinarith
end LevelDataPolygons
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
namespace LevelDataPolygons
theorem pol_zero (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) : pol h x 0 = 0 := by
  have := (hn1 K (Fin N → K) (adelicDegreeFunction h x)).1
  simp [pol, this]
theorem pol_top (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (hN : 0 < N) : pol h x N = 0 := by
  have := (hn1 K (Fin N → K) (adelicDegreeFunction h x)).2.1
  rw [finrank_fin_fun] at this
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [pol, this, div_self hN', one_mul]
  show deg x ⊤ - deg x ⊤ = 0
  ring
theorem gap_eq (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (k : ℕ) (hk : 1 ≤ k) :
    (adelicDegreeFunction h x).gap k = 2 * pol h x k - pol h x (k - 1) - pol h x (k + 1) := by
  have c1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  simp only [DegF.gap, pol, c1]
  push_cast
  ring
theorem pol_nonneg (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (hN : 0 < N) : ∀ k ≤ N, 0 ≤ pol h x k := by
  refine nonneg_of_concave_of_ends_zero _ N (pol_zero h x) (pol_top h x hN) fun k h1 h2 => ?_
  have := (hn1 K (Fin N → K) (adelicDegreeFunction h x)).2.2.2.2 k h1 (by rwa [finrank_fin_fun])
  rwa [gap_eq h x k h1] at this
theorem qv_apply_nonneg (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (i : Fin (N / 2)) : 0 ≤ halfPolygonVector h x i := by
  have hi := i.2
  have : 0 < N := by omega
  exact add_nonneg (pol_nonneg h x this _ (by omega)) (pol_nonneg h x this _ (by omega))
theorem gap_sum (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (T : ℝ) (hT : 0 < T) (i : Fin (N / 2))
    (hlow : 0 ≤ halfPolygonVector h x i / T - ((i : ℝ) + 1) * ((N : ℝ) - ((i : ℝ) + 1)))
    (hup : ∀ j : Fin (N / 2), halfPolygonVector h x j / T - ((j : ℝ) + 1) * ((N : ℝ) - ((j : ℝ) + 1)) ≤ 1 / 2) :
    T ≤ (adelicDegreeFunction h x).gap ((i : ℕ) + 1) + (adelicDegreeFunction h x).gap (N - ((i : ℕ) + 1)) := by
  have hi := i.2
  have hN : 0 < N := by omega
  rw [gap_eq h x _ (by omega), gap_eq h x _ (by omega)]
  refine gap_abs (pol h x) N ((i : ℕ) + 1) T hT.le (pol_zero h x) (pol_top h x hN) (by omega) (by omega) ?_ ?_
  · have : ((i : ℝ) + 1) * ((N : ℝ) - ((i : ℝ) + 1)) ≤ halfPolygonVector h x i / T := by linarith
    rw [le_div_iff₀ hT] at this
    push_cast
    simp only [halfPolygonVector] at this
    linarith
  · intro k h1 h2
    have hk : k - 1 < N / 2 := by omega
    have := hup ⟨k - 1, hk⟩
    have c1 : (((⟨k - 1, hk⟩ : Fin (N / 2)) : ℕ) : ℝ) + 1 = (k : ℝ) := by
      show ((k - 1 : ℕ) : ℝ) + 1 = k
      push_cast [Nat.cast_sub h1]; ring
    rw [c1, sub_le_iff_le_add, div_le_iff₀ hT] at this
    have e : halfPolygonVector h x ⟨k - 1, hk⟩ = pol h x k + pol h x (N - k) := by
      have : k - 1 + 1 = k := by omega
      simp only [halfPolygonVector, this]
    rw [e] at this
    linarith
end LevelDataPolygons
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LevelDataPolygons
variable {N : ℕ}
def xi (s : ℝ) : ℝ := Real.smoothTransition (2 * s + 2)
theorem contDiff_xi : ContDiff ℝ ∞ xi := Real.smoothTransition.contDiff.comp (by fun_prop)
theorem xi_one {s : ℝ} (h : -(1 / 2) ≤ s) : xi s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem xi_abs (s : ℝ) : |xi s| ≤ 1 := by
  show |Real.smoothTransition _| ≤ 1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _
theorem xi_ne {s : ℝ} (h : xi s ≠ 0) : -1 < s := by
  by_contra h'
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith))
def cj (N : ℕ) (j : Fin (N / 2)) : ℝ := ((j : ℝ) + 1) * ((N : ℝ) - ((j : ℝ) + 1))
def truncatedProfile (N : ℕ) (ρ : Fin (N / 2) → ℝ → ℝ) (j : Fin (N / 2)) (s : ℝ) : ℝ := ρ j s * xi (s + cj N j)
theorem GP_eq_prod (ρ : Fin (N / 2) → ℝ → ℝ) (T : ℝ) (v : Fin (N / 2) → ℝ) :
    ProfileProduct N ρ T v = ∏ j, ρ j (v j / T - cj N j) := rfl
theorem factor_ne_zero_of_GP_ne_zero {ρ : Fin (N / 2) → ℝ → ℝ} {T : ℝ} {v : Fin (N / 2) → ℝ} (h : ProfileProduct N ρ T v ≠ 0) (j) :
    ρ j (v j / T - cj N j) ≠ 0 := by
  rw [GP_eq_prod] at h
  exact Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ _)
theorem factor_ne_zero_of_GP_cutP_ne_zero {ρ : Fin (N / 2) → ℝ → ℝ} {T : ℝ} {v : Fin (N / 2) → ℝ} (h : ProfileProduct N (truncatedProfile N ρ) T v ≠ 0) (j) :
    ρ j (v j / T - cj N j) ≠ 0 ∧ -1 < v j / T := by
  have := factor_ne_zero_of_GP_ne_zero h j
  simp only [truncatedProfile, sub_add_cancel] at this
  exact ⟨left_ne_zero_of_mul this, xi_ne (right_ne_zero_of_mul this)⟩
theorem GP_cutP_eq_of_nonneg (ρ : Fin (N / 2) → ℝ → ℝ) {T : ℝ} (hT : 0 < T) {v : Fin (N / 2) → ℝ} (hv : ∀ j, 0 ≤ v j) :
    ProfileProduct N (truncatedProfile N ρ) T v = ProfileProduct N ρ T v := by
  simp only [GP_eq_prod, truncatedProfile, sub_add_cancel]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [xi_one (by have := div_nonneg (hv j) hT.le; linarith), mul_one]
theorem abs_truncatedProfile_le {ρ : Fin (N / 2) → ℝ → ℝ} {c : ℝ} (h : ∀ j s, |ρ j s| ≤ c) (j s) : |truncatedProfile N ρ j s| ≤ c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h j s)
  rw [truncatedProfile, abs_mul]
  calc _ ≤ c * 1 := mul_le_mul (h j s) (xi_abs _) (abs_nonneg _) hc
    _ = c := mul_one _
theorem abs_GP_le_pow {ρ : Fin (N / 2) → ℝ → ℝ} {c : ℝ} (h : ∀ j s, |ρ j s| ≤ c) (T : ℝ) (v : Fin (N / 2) → ℝ) :
    |ProfileProduct N ρ T v| ≤ c ^ (N / 2) := by
  rw [GP_eq_prod, Finset.abs_prod]
  calc _ ≤ ∏ _j : Fin (N / 2), c := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => h j _
    _ = c ^ (N / 2) := by simp
theorem contDiff_GP_cutP {ρ : Fin (N / 2) → ℝ → ℝ} (h : ∀ j, ContDiff ℝ ∞ (ρ j)) (T : ℝ) :
    ContDiff ℝ ∞ (ProfileProduct N (truncatedProfile N ρ) T) := by
  refine contDiff_prod fun j _ => ?_
  have h1 : ContDiff ℝ ∞ (truncatedProfile N ρ j) := (h j).mul (contDiff_xi.comp (by fun_prop))
  exact h1.comp (by fun_prop)
theorem cj_add_half_le (j : Fin (N / 2)) : cj N j + 1 / 2 ≤ (N : ℝ) ^ 2 + 1 := by
  have hj := j.2
  have h1 : (j : ℝ) + 1 ≤ N := by
    have : (j : ℕ) + 1 ≤ N := by omega
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ j := by positivity
  simp only [cj]
  nlinarith
theorem zero_le_cj (j : Fin (N / 2)) : 0 ≤ cj N j := by
  have hj := j.2
  have h1 : (j : ℝ) + 1 ≤ N := by
    have : (j : ℕ) + 1 ≤ N := by omega
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ j := by positivity
  exact mul_nonneg (by linarith) (by linarith)
theorem hasCompactSupport_GP_cutP {ρ : Fin (N / 2) → ℝ → ℝ} (h : ∀ j s, 1 / 2 < s → ρ j s = 0) {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (ProfileProduct N (truncatedProfile N ρ) T) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := fun _ : Fin (N / 2) => -T) (b := fun _ => T * ((N : ℝ) ^ 2 + 1))) fun v hv => ?_
  have key : ∀ j, -T ≤ v j ∧ v j ≤ T * ((N : ℝ) ^ 2 + 1) := by
    intro j
    obtain ⟨h1, h2⟩ := factor_ne_zero_of_GP_cutP_ne_zero hv j
    have h3 : v j / T - cj N j ≤ 1 / 2 := not_lt.1 fun e => h1 (h j _ e)
    have h4 := cj_add_half_le j
    constructor
    · have := (lt_div_iff₀ hT).1 h2
      linarith
    · have : v j / T ≤ (N : ℝ) ^ 2 + 1 := by linarith
      rw [div_le_iff₀ hT] at this
      linarith
  exact ⟨fun j => (key j).1, fun j => (key j).2⟩
theorem fd_prod {n : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ j, Differentiable ℝ (f j)) (v : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (fun v : Fin n → ℝ => ∏ j, f j (v j)) v (Pi.single i 1) =
      deriv (f i) (v i) * ∏ j ∈ Finset.univ.erase i, f j (v j) := by
  have hd : DifferentiableAt ℝ (fun v : Fin n → ℝ => ∏ j, f j (v j)) v := by
    have : ∀ j ∈ (Finset.univ : Finset (Fin n)), DifferentiableAt ℝ (fun v : Fin n → ℝ => f j (v j)) v := fun j _ =>
      DifferentiableAt.comp (g := f j) (f := fun v : Fin n → ℝ => v j) v (hf j _) (by fun_prop)
    exact (HasFDerivAt.finsetProd (𝕜 := ℝ) (u := Finset.univ) (g := fun j (v : Fin n → ℝ) => f j (v j))
      fun j hj => (this j hj).hasFDerivAt).differentiableAt
  have hL : HasDerivAt (fun t : ℝ => v + t • (Pi.single i 1 : Fin n → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Fin n → ℝ)).const_add v
  have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => v + t • (Pi.single i 1 : Fin n → ℝ))
    (by simpa using hd.hasFDerivAt) hL
  have e : ((fun v : Fin n → ℝ => ∏ j, f j (v j)) ∘ fun t : ℝ => v + t • (Pi.single i 1 : Fin n → ℝ)) =
      fun t => f i (v i + t) * ∏ j ∈ Finset.univ.erase i, f j (v j) := by
    funext t
    simp only [Function.comp]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Pi.single_eq_of_ne this]
  rw [e] at h1
  have h2 : HasDerivAt (fun t => f i (v i + t) * ∏ j ∈ Finset.univ.erase i, f j (v j))
      (deriv (f i) (v i) * ∏ j ∈ Finset.univ.erase i, f j (v j)) 0 := by
    refine HasDerivAt.mul_const ?_ _
    have := ((hf i) (v i + 0)).hasDerivAt.comp_const_add (v i) 0
    simpa using this
  exact h1.unique h2
theorem fderiv_truncatedProfileProduct {ρ : Fin (N / 2) → ℝ → ℝ} (h : ∀ j, ContDiff ℝ ∞ (ρ j)) {T : ℝ} (hT : 0 < T) {v : Fin (N / 2) → ℝ}
    (hv : ∀ j, 0 ≤ v j) (i : Fin (N / 2)) :
    fderiv ℝ (ProfileProduct N (truncatedProfile N ρ) T) v (Pi.single i 1) = T⁻¹ * ProfileProduct N (Function.update ρ i (deriv (ρ i))) T v := by
  have hc : ∀ j, ContDiff ℝ ∞ (truncatedProfile N ρ j) := fun j => (h j).mul (contDiff_xi.comp (by fun_prop))
  have hg : ∀ j, Differentiable ℝ (fun x => truncatedProfile N ρ j (x / T - cj N j)) := fun j =>
    ((hc j).differentiable (by simp)).comp (by fun_prop)
  have e0 : ProfileProduct N (truncatedProfile N ρ) T = fun v : Fin (N / 2) → ℝ => ∏ j, (fun x => truncatedProfile N ρ j (x / T - cj N j)) (v j) := rfl
  rw [e0, fd_prod _ hg]
  have hev : (fun x => truncatedProfile N ρ i (x / T - cj N i)) =ᶠ[𝓝 (v i)] fun x => ρ i (x / T - cj N i) := by
    have : ∀ᶠ x in 𝓝 (v i), -(1 / 2) < x / T :=
      (continuous_id.div_const T).continuousAt.eventually (lt_mem_nhds (by
        have := div_nonneg (hv i) hT.le
        simp only [id]; linarith))
    filter_upwards [this] with x hx
    simp only [truncatedProfile, sub_add_cancel]
    rw [xi_one hx.le, mul_one]
  rw [hev.deriv_eq]
  have hd : deriv (fun x => ρ i (x / T - cj N i)) (v i) = deriv (ρ i) (v i / T - cj N i) * T⁻¹ := by
    have h1 : HasDerivAt (fun x : ℝ => x / T - cj N i) (1 / T) (v i) :=
      ((hasDerivAt_id _).div_const T).sub_const _
    have h2 := (((h i).differentiable (by simp)) (v i / T - cj N i)).hasDerivAt.comp (v i) h1
    rw [one_div] at h2
    exact h2.deriv
  rw [hd, GP_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  have : ∏ j ∈ Finset.univ.erase i, truncatedProfile N ρ j (v j / T - cj N j) =
      ∏ j ∈ Finset.univ.erase i, Function.update ρ i (deriv (ρ i)) j (v j / T - cj N j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), truncatedProfile, sub_add_cancel,
      xi_one (by have := div_nonneg (hv j) hT.le; linarith), mul_one]
  rw [this]
  ring
theorem AdmP.mono {B : Finset (Fin (N / 2))} {r r' : ℕ} {c : ℝ} {ρ : Fin (N / 2) → ℝ → ℝ} (h : IsAdmissibleProfile N B r c ρ)
    (hr : r' ≤ r) : IsAdmissibleProfile N B r' c ρ :=
  ⟨h.sm, h.supp, h.flat, h.profileEqZeroOfNeg, fun j m hm s => h.bd j m (hm.trans hr) s⟩
theorem AdmP.der {B : Finset (Fin (N / 2))} {r : ℕ} {c : ℝ} {ρ : Fin (N / 2) → ℝ → ℝ} (h : IsAdmissibleProfile N B (r + 1) c ρ)
    {i : Fin (N / 2)} (hi : i ∉ B) : IsAdmissibleProfile N (insert i B) r c (Function.update ρ i (deriv (ρ i))) := by
  have hz : ∀ s : ℝ, s < 0 → deriv (ρ i) s = 0 := by
    intro s hs
    have : ρ i =ᶠ[𝓝 s] fun _ => ρ i 0 := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      exact h.flat i hi x (le_of_lt hx)
    rw [this.deriv_eq]
    simp
  refine ⟨fun j => ?_, fun j s hs => ?_, fun j hj s hs => ?_, fun j hj s hs => ?_, fun j m hm s => ?_⟩
  · by_cases e : j = i
    · subst e
      rw [Function.update_self]
      exact (contDiff_infty_iff_deriv.1 (h.sm j)).2
    · rw [Function.update_of_ne e]
      exact h.sm j
  · by_cases e : j = i
    · subst e
      rw [Function.update_self]
      have : ρ j =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hs] with x hx
        exact h.supp j x hx
      rw [this.deriv_eq]
      simp
    · rw [Function.update_of_ne e]
      exact h.supp j s hs
  · have e : j ≠ i := fun e => hj (e ▸ Finset.mem_insert_self _ _)
    rw [Function.update_of_ne e]
    exact h.flat j (fun e' => hj (Finset.mem_insert_of_mem e')) s hs
  · by_cases e : j = i
    · subst e
      rw [Function.update_self]
      exact hz s hs
    · rw [Function.update_of_ne e]
      exact h.profileEqZeroOfNeg j ((Finset.mem_insert.1 hj).resolve_left e) s hs
  · by_cases e : j = i
    · subst e
      rw [Function.update_self, ← iteratedDeriv_succ']
      exact h.bd j (m + 1) (by omega) s
    · rw [Function.update_of_ne e]
      exact h.bd j m (by omega) s
theorem SymB_IB (B : Finset (Fin (N / 2))) : IsThetaStableBreakSet N (SymmetricBreakSet N B) := by
  constructor
  · intro i hi
    simp only [SymmetricBreakSet, Finset.mem_union, Finset.mem_image] at hi
    rcases hi with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> have := j.2 <;> omega
  · intro i hi
    simp only [SymmetricBreakSet, Finset.mem_union, Finset.mem_image] at hi ⊢
    rcases hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
    · refine Or.inl ⟨j, hj, ?_⟩
      have := j.2
      omega
theorem IB_insert_eq_union (B : Finset (Fin (N / 2))) (i : Fin (N / 2)) :
    SymmetricBreakSet N (insert i B) = SymmetricBreakSet N B ∪ {(i : ℕ) + 1, N - ((i : ℕ) + 1)} := by
  ext x
  simp only [SymmetricBreakSet, Finset.image_insert, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto
theorem succ_mem_symmetricBreakSet_iff (B : Finset (Fin (N / 2))) (i : Fin (N / 2)) : (i : ℕ) + 1 ∈ SymmetricBreakSet N B ↔ i ∈ B := by
  simp only [SymmetricBreakSet, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
    · rwa [← Fin.ext (Nat.succ_injective e)]
    · have := i.2
      have := j.2
      have : j = i := Fin.ext (by omega)
      rwa [← this]
  · exact fun h => Or.inl ⟨i, h, rfl⟩
end LevelDataPolygons
end C
end TwistedTraceFormula
end
end
