import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem galoisActionImplication_holds : galoisActionStatement1 := by
  intro hCov X Y _ _ p hp r y g hg
  obtain ⟨q, ⟨hq1, hq2, hq3⟩, hqu⟩ := hCov Y X p hp.1 hp.2 r y g hg
  refine ⟨q.1, ⟨hq1, q.2, hq2, hq3⟩, ?_⟩
  rintro s ⟨hs, h, hh, hhg⟩
  exact congrArg Prod.fst (hqu (s, h) ⟨hs, hh, hhg⟩)

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
