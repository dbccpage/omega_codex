import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.TraceOnDual
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.TraceOnTorsion
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Limit
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Endomorphisms
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.ResidueField

noncomputable section

namespace PadicSections
namespace G

theorem pruferDual_trace_reduction : PruferDualTraceReduction := by
  intro hS hE l _ J _ hprim hdiv hfin B c Mc _ _ e T hT
  obtain ⟨r, _, ⟨E⟩⟩ := hS l J hprim hdiv hfin
  obtain ⟨β, hβ'⟩ := exists_matrix_of_pi_padicQuotientInt_end hE l ((E.toAddMonoidHom.comp B).comp E.symm.toAddMonoidHom)
  have hβ : ∀ x i, E (B x) i = ∑ j, β i j • E x j := by
    intro x i
    have := hβ' (E x) i
    simpa using this
  rw [trace_pruferDualPrecomp_eq_matrix_trace hE l E B β hβ, trace_nsmulTorsion_eq_toZModPow_matrix_trace l E B β hβ c Mc e T hT]

theorem dualTateModule_of_structure (hS : DivisiblePrimaryStructureCard) : DualTateModuleExists :=
  dualTateModule_of_structure_end_residue_trace_free hS prufer_end_eq_smul rationalPlace_residueField_card pruferDual_trace_reduction (pruferDual_lattice_free_finite_of_structure_of_end hS prufer_end_eq_smul)

end G
end PadicSections
