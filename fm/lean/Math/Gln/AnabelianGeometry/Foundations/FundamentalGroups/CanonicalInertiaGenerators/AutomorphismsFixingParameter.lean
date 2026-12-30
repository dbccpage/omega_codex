import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Statements

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

theorem towerAut_differ_by_deck_element : Fr0GalL := by
  intro k _ l n Q a ph1 ph2 h1 h2 p1 p2
  let e : MarkedLineTower l a ≃+* MarkedLineTower l a := ph1.trans ph2.symm
  have he : ∀ x, e x = ph2.symm (ph1 x) := fun x => rfl
  have hc : ∀ c : k, e (cM l a c) = cM l a c := by
    intro c
    rw [he, p1 c, ← p2 c, RingEquiv.symm_apply_apply]
  have ht : e (tM l a) = tM l a := by
    rw [he, h1]; exact (RingEquiv.symm_apply_eq ph2).mpr h2.symm
  have hcomp : (e.toRingHom.comp (algebraMap (RatFunc k) (MarkedLineTower l a))) =
      algebraMap (RatFunc k) (MarkedLineTower l a) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RatFunc.algebraMap_C]
      exact hc c
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
      exact ht
  have key : ∀ r : RatFunc k, e (algebraMap (RatFunc k) (MarkedLineTower l a) r) =
      algebraMap (RatFunc k) (MarkedLineTower l a) r := fun r => RingHom.congr_fun hcomp r
  refine ⟨AlgEquiv.ofRingEquiv (f := e) key, fun x => ?_⟩
  show ph1 x = ph2 (ph2.symm (ph1 x))
  rw [RingEquiv.apply_symm_apply]

end G
end PadicSections
