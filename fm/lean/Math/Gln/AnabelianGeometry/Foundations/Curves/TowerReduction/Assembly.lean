import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.UniqueValuationRing

noncomputable section
namespace PadicSections
namespace G
namespace TowerReductionAssembly

open PadicSections.B PadicSections.V TowerReductionParts

theorem towerOverGoodReduction_of_parts (hC : MarkedPlacesAuxiliaryStatement) (hR : TransportAuxiliaryStatement) (hG : TowerGaloisIso) (hP : TowerPlacesReduce) : GoodReductionAlmostAll.TowerOverGoodReduction := by
  intro l n g hl E F A _ _ _ _ _ O S hE hl0 hCu Fb _ _ R hg
  have hH : Hyp l n g E F A O S Fb R := ⟨hl, hE, hl0, hCu, hg⟩
  obtain ⟨W, hW, hWu⟩ := TowerValuationRingUnique.uniq (g := g) hl hE hl0 hCu R
  refine ⟨W, hW, hWu, ?_⟩
  obtain ⟨Sb, hSb, hrs, hCb⟩ := hC l n g E F A O S Fb R hH
  obtain ⟨r, hrs', hrk, hrF⟩ := hR l n g E F A O S Fb R hH W hW hWu Sb hSb hrs
  obtain ⟨be, hbe⟩ := hG l n g E F A O S Fb R hH W hW hWu Sb hSb hrs r hrs' hrk hrF
  have hpl := hP l n g E F A O S Fb R hH W hW hWu Sb hSb hrs r hrs' hrk hrF be hbe
  have hmem : ∀ x : F, x ∈ R.Gr.A → algebraMap F (twT E F A l (Set.range S)) x ∈ W := by
    intro x hx
    rw [← hW] at hx
    exact hx
  refine ⟨Fb, AlgebraicClosure Fb, inferInstance, inferInstance, inferInstance, inferInstance, Sb,
    hCb, r, hrs', hrk, ?_, ?_, ?_, be, hbe, hpl⟩
  · intro c hc h
    rw [hrF]
    congr 1
    rw [Defs_red_mem R.Gr ((R.Gr.int_iff c).2 hc), R.Gr.res_const c hc]
  · intro x h
    exact ⟨_, hrF x h⟩
  · intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := R.Gr.res_surj y
    refine ⟨x, hmem x hx, ?_⟩
    rw [hrF, Defs_red_mem R.Gr hx]

end TowerReductionAssembly
end G
end PadicSections
