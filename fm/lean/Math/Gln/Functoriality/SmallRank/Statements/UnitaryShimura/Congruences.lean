import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.DescentSteps
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
structure UnitaryBaseChangeInputs : Prop where
  down : UnitaryBaseChange.UnitaryBaseChangeDescent
  mult : UnitaryBaseChange.Mult1U
  soft : UnitaryBaseChange.UnitaryBasicFacts
  exB : UnitaryBaseChange.ExB
  clozel : UnitaryBaseChange.ClozelU
def StCong : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (A : UnitaryTraceComparison.Arch N (E := k) B) (a : UnitaryBaseChange.HighestWeightDatum A) (π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → a.κ → ℂ)) (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (M : Subfield ℂ), Base k E₀ → Unr k → Odd N → 1 < N → DefiniteUnitaryGroup.Datum B N C S → UnitaryBaseChange.ConstA a π →
  (∀ w ∈ S, ∃ σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π w σ) →
  (∀ w, conjPlace k w = w → ∀ H, DefiniteUnitaryGroup.Hyp B N C w H → DefiniteUnitaryGroup.HasNonzeroFixedVector (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π H) →
  (∀ w : Pl k, (l : 𝓞 k) ∈ w.asIdeal → conjPlace k w ≠ w ∧ w ∉ S) → FiniteDimensional ℚ M →
  (∀ (w : Pl k) (ψ : DefiniteUnitaryGroup.Spl B N w) H, conjPlace k w ≠ w → HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π ψ H → ∀ j, H.coeff j ∈ M) →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ IsSemisimpleOn₂ (Gal k) (gen r) ∧ IsConjugateSelfDual k r ∧
    ∀ (w : Pl k) (v : Over k w) (ψ : DefiniteUnitaryGroup.Spl B N w) (H : ℂ[X]), SplitE E₀ w → Far S w → HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π ψ H →
      (l : Zb) ∉ v.P → HasFrobeniusCharpoly ι k v.P r H
end UnitarySimilitudeShimura
