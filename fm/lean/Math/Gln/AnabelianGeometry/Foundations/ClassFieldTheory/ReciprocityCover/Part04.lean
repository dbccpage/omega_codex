import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.GaloisCoverDefs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.ValuationUnits
import Gln.AnabelianGeometry.Foundations.FieldTheory.TsenTheorem.NormMain

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem separableCoverTsenNorm_holds : SeparableCoverTsenNorm := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK et het hin he N hN
  letI := characterCoverAlgebra hN.1.1
  intro a ha
  obtain ⟨hfd, -, -⟩ := hN.2 hN.1.1
  haveI := hfd
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨hAC, hF⟩ := isFunField_constantExtension₂ (ka := ka) hp hK
  haveI := hAC
  obtain ⟨hFG, ⟨t, ht, halg⟩, -⟩ := hF
  set Kt := IntermediateField.adjoin (ClosureConstantField (K := K) p) ({t} : Set (constantExtensionSubfield p K))
  haveI : FiniteDimensional Kt (constantExtensionSubfield p K) := UnramifiedCoverNorm.finiteDimensional_adjoin_simple_of_isAlgebraic _ _ t hFG halg
  let t' : Kt := ⟨t, IntermediateField.mem_adjoin_simple_self _ t⟩
  let j : Polynomial (ClosureConstantField (K := K) p) →+* Kt := (Polynomial.aeval t').toRingHom
  have hjF : ∀ q : Polynomial (ClosureConstantField (K := K) p), ((j q : Kt) : constantExtensionSubfield p K) = Polynomial.aeval t q := by
    intro q
    simp only [j, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [show t = Kt.val t' from rfl, Polynomial.aeval_algHom_apply]
    rfl
  have hj : Function.Injective j := by
    intro q r hqr
    have := congrArg (fun b : Kt => (b : constantExtensionSubfield p K)) hqr
    simp only [hjF] at this
    exact (transcendental_iff_injective.mp ht) this
  have hfrac : ∀ b : Kt, ∃ q r : Polynomial (ClosureConstantField (K := K) p), j r ≠ 0 ∧ b = j q / j r := by
    intro b
    obtain ⟨q, r, hqr⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := ClosureConstantField (K := K) p) (α := t) (b : constantExtensionSubfield p K)).mp b.2
    by_cases hs : Polynomial.aeval t r = 0
    · refine ⟨0, 1, by simp, ?_⟩
      apply Subtype.ext
      rw [hqr, hs, div_zero]
      simp
    · refine ⟨q, r, fun h => hs (by rw [← hjF, h]; rfl), ?_⟩
      apply Subtype.ext
      rw [hqr, IntermediateField.coe_div, hjF, hjF]
  exact NormFormSurjective.exists_ne_zero_algebraNorm_eq (ClosureConstantField (K := K) p) Kt (constantExtensionSubfield p K) N j hj hfrac a ha

end FunctionFieldLFunctionRoots
end G
end PadicSections
