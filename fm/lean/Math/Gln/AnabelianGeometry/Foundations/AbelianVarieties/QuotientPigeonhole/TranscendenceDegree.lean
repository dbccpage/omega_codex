import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.GenericRatios

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem trdeg_adjoin_map_algEquiv {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ L, σ c = c) (S : IntermediateField K Ω) :
    Algebra.trdeg L (IntermediateField.adjoin L ((S.map σ.toAlgHom : IntermediateField K Ω) : Set Ω)) =
      Algebra.trdeg L (IntermediateField.adjoin L (S : Set Ω)) := by
  let σL : Ω ≃ₐ[L] Ω :=
    { σ.toRingEquiv with commutes' := fun c => by simpa using hσ c c.2 }
  have hmap : IntermediateField.adjoin L ((S.map σ.toAlgHom : IntermediateField K Ω) : Set Ω) =
      (IntermediateField.adjoin L (S : Set Ω)).map σL.toAlgHom := by
    rw [IntermediateField.adjoin_map, IntermediateField.coe_map]
    rfl
  rw [hmap]
  exact (IntermediateField.equivMap _ σL.toAlgHom).trdeg_eq.symm

theorem autPreservesGeneric_via_trdeg : AutPreservesGeneric := by
  intro p K k Ω _ _ _ _ _ _ _ _ _ h T hT σ hσ X hX
  unfold ThetaVarietyData.Gen at hX ⊢
  rw [(hT.o4 σ).2.1 X, trdeg_adjoin_map_algEquiv _ σ hσ]
  exact hX

end PadicSections.G.ZarhinThetaJacobians
