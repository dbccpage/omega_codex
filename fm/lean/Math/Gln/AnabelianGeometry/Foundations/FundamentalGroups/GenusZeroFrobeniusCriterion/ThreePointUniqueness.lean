import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.CorollaryStatements

noncomputable section

namespace PadicSections
namespace G

private theorem normalised_three_points_unique {k : Type} [Field k] (b b' : Fin 3 → Option k)
    (hb : HR.PtNorm b) (hb' : HR.PtNorm b') : b' = b := by
  funext i
  obtain ⟨v, hv⟩ := i
  have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · exact ((hb'.2 _).1 rfl).trans ((hb.2 _).1 rfl).symm
  · exact ((hb'.2 _).2.1 rfl).trans ((hb.2 _).2.1 rfl).symm
  · exact ((hb'.2 _).2.2 rfl).trans ((hb.2 _).2.2 rfl).symm

theorem threePointUniqueness_of_sufficiency (h : FrobeniusCriterionSufficiency) : ThreePointGroupUniqueness := by
  intro l hl K _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' hπ hπs hπ' hπ's c c' hk hk' ze hze S hS hi hi' H
  refine h l 3 hl le_rfl K E E' π π' hπ hπs hπ' hπ's c c' hk hk' ze hze S hS hi hi' ?_
  intro u hu hSu
  obtain ⟨hl0, ⟨b, hb⟩, b', hb'⟩ := H u hu hSu
  have he : b' = b := normalised_three_points_unique b b' hb.1 hb'.1
  refine ⟨hl0, b, b', hb, hb', RingEquiv.refl _, fun m => rfl, fun i => ?_⟩
  rw [he]
  cases b i <;> rfl

end G
end PadicSections
