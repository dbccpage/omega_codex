import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem b2_fix_of (f1 : FixedFieldLemmaFirst) : GaloisFixedStatement := by
  intro h w hw hc
  have : InertiaOutsideCusps ≤ (MulAction.stabilizer RatFuncAbsoluteGaloisGroup w).subgroupOf GeometricGaloisGroup₂ := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun a ha => ?_)
      ((Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral w)).preimage continuous_subtype_val)
    obtain ⟨V, hV, ha⟩ := Set.mem_iUnion₂.1 ha
    exact f1 h w V a hw hc hV.1 hV.2.1 hV.2.2 ha
  exact fun a ha => this ha

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
