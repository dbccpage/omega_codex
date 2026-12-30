import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

theorem groupExistenceImplication_holds : TeichmullerAuxImplicationA := by
  intro ρ hρ n g hg
  obtain ⟨g', hg', rfl⟩ := (hρ.bij (n + 1) (mk (e0 (n + 2))) (mk (e0 (n + 2)))).surjOn hg
  obtain ⟨u, hu, hfg⟩ := hρ.forgetAux n (mk (e0 (n + 2)))
  refine ⟨u * ρ n (profinitePathMap (fg Fin.castSuccEmb) g') * u⁻¹, ?_, hfg g' (mem_Pi.2 hg')⟩
  exact (AuxiliaryBraidTypeOfRank n).mul_mem ((AuxiliaryBraidTypeOfRank n).mul_mem hu ((hρ.bij n _ _).mapsTo (P.map _ hg'))) ((AuxiliaryBraidTypeOfRank n).inv_mem hu)

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
