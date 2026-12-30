import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem cartierCommPullbackImplication_holds (q : ℕ) : CartierCommPullbackImplication.{u} q := by
  intro hPl hFr hSp hCh k F E _ _ _ _ _ _ _ _ _ hq hF hE CF CE hCF hCE ω
  obtain ⟨V, t, ht⟩ := hPl k F hq hF
  obtain ⟨h, rfl⟩ := hSp k F hq hF V t ht ω
  obtain ⟨g, rfl⟩ := hFr k F hq hF V t ht h
  have hq0 : 0 < q := hq.pos
  let j : Fin q := ⟨q - 1, by omega⟩
  have hj : (j : ℕ) = q - 1 := rfl
  have hpd : pull E (dd (k := k) t) = dd (k := k) (algebraMap F E t) :=
    KaehlerDifferential.map_D k k F E t
  have hps : ∀ (a : F) (w : KaehlerDifferential k F), pull E (a • w) = algebraMap F E a • pull E w := by
    intro a w
    rw [LinearMap.map_smul, algebraMap_smul]
  rw [hCh k F hq hF CF hCF t g j hj, hps, hps, hpd, map_sum]
  simp only [map_mul, map_pow]
  exact hCh k E hq hE CE hCE (algebraMap F E t) (fun i => algebraMap F E (g i)) j hj

end Z
end PadicSections
