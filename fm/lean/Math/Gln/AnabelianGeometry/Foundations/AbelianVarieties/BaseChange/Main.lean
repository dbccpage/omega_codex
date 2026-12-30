import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.BaseChange.Axioms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.UniversalDomainBaseChange PadicSections.G.ExtensionFixedField

theorem jacobianBaseChange_holds : JacobianBaseChange₂ := by
  intro p K k Ω _ _ _ _ _ _ _ _ hU h T hT K' hK
  exact ⟨ok_baseChange_of_trdeg_lt_aleph0 p hU h T hT hK, um_algebraicClosure_of_trdeg_lt_aleph0 p hU hK⟩

end PadicSections.G.Mv
