import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.BottomField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derivationLiftBaseFunctions_of_hypothesis (hLD : PlaceDivisorFirstStatement) : DerivationLiftBaseFunctions := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s u rd rp hs hR E D δ _equivariantMapCommutesDerivatives hDw hLf hF0
  exact lift_mem_of_forall_functionsOver_mem hLD hp hU C hC s u rd rp hR E ⊥ D δ bot_le bot_le hDw hLf
    (lift_mem_of_mem_functionsOver_bot C s u rd rp hs hR E D δ hDw hLf hF0)

end PadicSections.G.Mv
