import Gln.Functoriality.SmallRank.Statements.TraceFormula.TwistedTraceFormula
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.LocalOperators
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.TwistedConjugacy
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.J
open UnitaryBaseChange UnitaryTraceFormula
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
def J0 (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) : Subgroup (SimpleTraceFormula.GF E (n + 1)) := ⨅ w, (J w).comap (SimpleTraceFormula.cp w)
theorem mem_J0 {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {x : SimpleTraceFormula.GF E (n + 1)} : x ∈ J0 J ↔ ∀ w, SimpleTraceFormula.cp w x ∈ J w := by
  simp [J0, Subgroup.mem_iInf]
theorem J0_open (sf : SimpleTraceFormula.Soft E (n + 1)) {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} (hJ : IsLevel J) :
    IsOpen (J0 J : Set (SimpleTraceFormula.GF E (n + 1))) := by
  have := sf.lgF
  have hU : IsOpen ({x : SimpleTraceFormula.GF E (n + 1) | ∀ u, SimpleTraceFormula.cp u x ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (n + 1))} ∩
      ⋂ w ∈ hJ.2.toFinset, (SimpleTraceFormula.cp w) ⁻¹' (J w : Set (GLv (Fin (n + 1)) w))) :=
    (UnitaryTraceFormula.LocalOperatorTraces.isOpen_adelicMaximalCompact sf).inter (isOpen_biInter_finset fun w _ => (hJ.1 w).1.preimage (sf.continuousLocalComponent w))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hU.mem_nhds ?_) fun x hx => ?_)
  · simp [one_mem]
  · refine mem_J0.2 fun w => ?_
    by_cases h : w ∈ hJ.2.toFinset
    · simpa using Set.mem_iInter₂.1 hx.2 w h
    · have e : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) := by simpa using h
      rw [e]; exact hx.1 w
theorem J0_compact (sf : SimpleTraceFormula.Soft E (n + 1)) {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} (hJ : IsLevel J) :
    IsCompact (J0 J : Set (SimpleTraceFormula.GF E (n + 1))) := by
  have h := sf.cptS ∅ (fun w => (J w : Set (GLv (Fin (n + 1)) w))) (fun w => by
    have := sf.hasCompactOpenSubgroupBasis_local w
    exact SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (hJ.1 w).1) (hJ.1 w).2) (fun w _ => (hJ.1 w).2)
  convert h using 1
  ext x; exact mem_J0
theorem regularSemisimple_of_testFn_ne_zero {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {u : Pl E} {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : TestFn J u φ)
    (b : (StandardMatrixAlgebra E (n + 1))ˣ) (x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) (h : (φ ∘ e0 E (n + 1)) (star x * rat (E := E) b * x) ≠ 0) :
    IsRegularSemisimpleUnit (E := E) (n + 1) (twistedNorm₂ b) := by
  have h1 := hφ.reg _ h
  have e : (star (e0 E (n + 1) (star x * rat (E := E) b * x)))⁻¹ * e0 E (n + 1) (star x * rat (E := E) b * x) =
      (e0 E (n + 1) x)⁻¹ * UnitaryTraceFormula.gA (twistedNorm₂ b) * e0 E (n + 1) x := by
    have a1 : ∀ z : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)), (star (e0 E (n + 1) z))⁻¹ * e0 E (n + 1) z = e0 E (n + 1) (twistedNorm₂ z) := fun z => by
      rw [twistedNorm₂, map_mul, map_inv, UnitaryTraceFormula.TwistedConjugacyHermitianForms.e0_star]
    have a2 : twistedNorm₂ (rat (E := E) b) = rat (twistedNorm₂ b) := by
      simp only [twistedNorm₂, map_mul, map_inv, UnitaryBaseChange.Ct.rat_star]
    rw [a1, UnitaryTraceFormula.TwistedConjugacyHermitianForms.nrmT_twisted_conj₂, a2, map_mul, map_mul, map_inv, UnitaryTraceFormula.TwistedConjugacyHermitianForms.e0_rat]
  rw [e, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, ← Units.val_mul,
    mul_inv_cancel_left, UnitaryTraceFormula.TwistedConjugacyHermitianForms.cp_gA_val, Matrix.charpoly_map, Polynomial.separable_map] at h1
  exact ⟨by rw [UnitaryTraceFormula.TwistedConjugacyHermitianForms.mp_eq _ h1]; exact h1, by rw [UnitaryTraceFormula.TwistedConjugacyHermitianForms.mp_eq _ h1, Matrix.charpoly_natDegree_eq_dim]; simp⟩
end TwistedTraceFormula.J
