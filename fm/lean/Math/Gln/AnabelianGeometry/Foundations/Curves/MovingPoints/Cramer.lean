import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.MovingSection
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.PositiveCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.LocalParameter
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Jets
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

noncomputable section
namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem cramerMovingSectionCharP_holds : CramerMovingSectionCharP := by
  intro p n k F _ _ _ _ _ hp hF K₁ _ _ hK N z zP hz E t P₀ hdt hadm hg a₀ X₀ ha₀ hX₀ hle
  obtain ⟨g, hgg, hdeg⟩ := hg
  obtain ⟨J, hJ⟩ := exists_hasseDerivative_jets (k := k) (F := F) p inferInstance inferInstance hp hF t hdt n
  have hd1 : ∀ V : HPlace k F, V.deg = 1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1
  have hRR := riemannRochLargeDegree_of_canonicalDivisor PadicSections.V.CBaseT_base PadicSections.V.riemannRoch_form_divisor k F hF g hgg
  exact OOpMvI_core hF hK hd1 hJ (OOpPar_charP p k F hp hF t hdt) hz hadm hgg hRR hdeg ha₀ hX₀ hle

def SeparatingFunctionJets : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ t : F, dd (k := k) t ≠ 0 → ∀ r : ℕ, ∃ J : Fin r → (F →ₗ[k] F),
    OOpMvC_Spec t r J

theorem cramerMovingSection_of (hJet : SeparatingFunctionJets) (hPar : CofiniteShiftIsParameter) : CramerMovingSection := by
  intro n k F _ _ _ _ hF K₁ _ _ hK N z zP hz E t P₀ hdt hadm hg a₀ X₀ ha₀ hX₀ hle
  obtain ⟨g, hgg, hdeg⟩ := hg
  obtain ⟨J, hJ⟩ := hJet k F hF t hdt n
  have hd1 : ∀ V : HPlace k F, V.deg = 1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1
  have hRR := riemannRochLargeDegree_of_canonicalDivisor PadicSections.V.CBaseT_base PadicSections.V.riemannRoch_form_divisor k F hF g hgg
  exact OOpMvI_core hF hK hd1 hJ (hPar k F hF t hdt) hz hadm hgg hRR hdeg ha₀ hX₀ hle

end G
end PadicSections
end
