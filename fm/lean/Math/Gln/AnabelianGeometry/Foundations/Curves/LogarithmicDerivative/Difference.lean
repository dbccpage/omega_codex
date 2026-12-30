import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.FormWithPrescribedPoles
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueNondegenerate

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem baseConstantsLeField_holds : BaseConstantsLeField := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C' P E₁ hE
  obtain ⟨_, hcl, _, _⟩ := hU
  have : IsAlgClosed k := hcl.isAlgClosed
  have hsub : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun a ha =>
    IntermediateField.subset_adjoin K _ (Or.inl ha)
  rcases hE with rfl | hE
  · exact hsub
  · intro a ha
    rw [hE]
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    refine ⟨(IsScalarTower.toAlgHom K k Ω) d, hsub ⟨d, rfl⟩, ?_⟩
    rw [← map_pow, hd]
    rfl

theorem residuePairingAdditiveInForm_holds : ResiduePairingAdditiveInForm := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ ξ w w'
  unfold CoordinateDerivation₂.pr
  rw [← Finsupp.sum_sub]
  refine Finsupp.sum_congr fun V _ => ?_
  have h := residue_smul_add hp hU hC Δ V (-1) (ξ V * w') (ξ V * w)
  have e : (-1 : Ω) • (ξ V * w') + ξ V * w = ξ V * (w - w') := by
    rw [neg_one_smul]; ring
  rw [e] at h
  rw [h]; ring

end PadicSections.G.Mv
