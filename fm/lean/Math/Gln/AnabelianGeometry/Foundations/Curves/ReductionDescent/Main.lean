import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.Induction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem tower_descent_of_parts (hB : DegreeOneGoodReduction) (hK : PrimePowerExtensionHasKummerSubfield)
    (hS : TowerReductionInductionStep) (hG : GaloisGroupOfReduction) (hR : ReductionOfPlacesOver) :
    UnramifiedLTowerHasGoodReduction := by
  intro E _ O F _ _ Fb _ _ S l hset hl hl0 R F' _ _ _ _ _ _ hdeg hunr
  obtain ⟨a, ha⟩ := hdeg
  obtain ⟨Fb', _, _, _, _, R', ha', hb', hc', hd', he', hf', hg'⟩ :=
    prime_power_degree_good_reduction_of_parts hB hK hS l a E O F Fb S hset hl hl0 R F' ha hunr
  have hfr : Module.finrank Fb Fb' = Module.finrank F F' := hf'.trans ha.symm
  obtain ⟨hgal, φ, hφ⟩ := hG E O F Fb l a hset hl hl0 R.Gr F' Fb' R'.Gr ha ha' hc' hd' hfr
  have hred := hR E O F Fb S hset R F' Fb' R' ha' hc' hb' hd' φ hφ
  exact ⟨Fb', inferInstance, inferInstance, inferInstance, inferInstance, R', ha', hb', hred, hc',
    hd', he', hgal, hfr, hg', φ, hφ⟩

end G
end PadicSections
