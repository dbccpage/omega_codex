import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem actionThirdImplication_holds : actionThirdImplication := by
  intro hC1 J J' L S x y z g h hg hh
  refine ⟨P.mul hh.1 hg.1, ?_⟩
  intro Y _ p hp f hf r t hr ht hm w hw hJ
  have hg' : g ∈ P (p r) y := hr ▸ hg.1
  obtain ⟨s, ⟨hs, hms⟩, -⟩ := hC1 _ _ p hp r y g hg'
  have hh' : h ∈ P (p s) z := hs ▸ hh.1
  obtain ⟨t', ⟨ht', hmt'⟩, -⟩ := hC1 _ _ p hp s z h hh'
  have hprod : MovesInCover p (h * g) r t' := by
    obtain ⟨a, ha, rfl⟩ := hms
    obtain ⟨b, hb, rfl⟩ := hmt'
    exact ⟨b * a, P.mul hb ha, map_mul _ _ _⟩
  have hhg : h * g ∈ P (p r) z := hr ▸ P.mul hh.1 hg.1
  obtain ⟨u, -, hu⟩ := hC1 _ _ p hp r z (h * g) hhg
  have e1 : t' = u := hu t' ⟨ht', hprod⟩
  have e2 : t = u := hu t ⟨ht, hm⟩
  have hJ' : J' w = f s := hg.2 Y p hp f hf r s hr hs hms w hw hJ
  have hL : L w = f t' := hh.2 Y p hp f hf s t' hs ht' hmt' w hw hJ'
  rw [hL, e1, ← e2]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
