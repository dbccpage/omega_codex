import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
import Gln.AnabelianGeometry.Foundations.LFunctions.Vanishing.PadicBound
open Cardinal
namespace PadicSections.G.FunctionFieldLanglands
theorem padic_complex_isomorphism_holds : OmC := by
  intro l _ j i
  let := j.toAlgebra
  let := i.toAlgebra
  have hq : #HR.Qb ≤ ℵ₀ := by
    have : Algebra.IsAlgebraic ℚ HR.Qb := AlgebraicClosure.isAlgebraic ℚ
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ HR.Qb
  obtain ⟨s, hv⟩ := exists_isTranscendenceBasis HR.Qb (PadicAlgCl l)
  obtain ⟨t, hw⟩ := exists_isTranscendenceBasis HR.Qb ℂ
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hv hq
    (by rw [FunctionFieldLFunctionRoots.cardinalMk_padicAlgCl]; exact aleph0_lt_continuum)
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hw hq
    (by rw [mk_complex]; exact aleph0_lt_continuum)
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    rw [← Cardinal.eq, ← h1, ← h2, FunctionFieldLFunctionRoots.cardinalMk_padicAlgCl, mk_complex]
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hw
  let e' := (hv.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv HR.Qb e)).trans hw.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv (PadicAlgCl l) ℂ e'.toRingEquiv, fun x => ?_⟩
  have := IsAlgClosure.equivOfEquiv_algebraMap (PadicAlgCl l) ℂ e'.toRingEquiv (algebraMap HR.Qb _ x)
  refine this.trans ?_
  rw [show e'.toRingEquiv (algebraMap HR.Qb _ x) = algebraMap HR.Qb _ x from e'.commutes x]
  rfl
end PadicSections.G.FunctionFieldLanglands
