import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.LayerData
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem layerPlaceBijection_alg (hA : Algebra.IsAlgebraic L A) (H : Subgroup (fullTowerGaloisGroup k L A l)) :
    Algebra.IsAlgebraic (fixedLayer H) (maximalProLExtension k L A l) := by
  have := hA
  have : Algebra.IsAlgebraic L (maximalProLExtension k L A l) :=
    ⟨fun x => (IntermediateField.isAlgebraic_iff).mpr (Algebra.IsAlgebraic.isAlgebraic _)⟩
  exact Algebra.IsAlgebraic.tower_top (K := L) _

def placeBelowFixedField (hA : Algebra.IsAlgebraic L A) (H : Subgroup (fullTowerGaloisGroup k L A l))
    (W : fullTowerPlace k L A l) : layerPlace H := by
  have := layerPlaceBijection_alg hA H
  refine ⟨W.1.comap (fixedLayer H).val.toRingHom, fun c => ?_, fun h => W.2.1 ((comap_valuationSubring_eq_top_iff W.1).1 h)⟩
  obtain ⟨a, ha⟩ := c.2
  rw [ValuationSubring.mem_comap]
  show (fixedLayer H).val.toRingHom (c : fixedLayer H) ∈ W.1
  rw [← ha]
  have e : (fixedLayer H).val.toRingHom (((algebraMap L (fixedLayer H)).comp (algebraMap k L)) a) =
      algebraMap L (maximalProLExtension k L A l) (algebraMap k L a) := (fixedLayer H).val.commutes _
  rw [e]
  exact W.2.2 a

theorem layerPlaceBijection_surj (hA : Algebra.IsAlgebraic L A) (H : Subgroup (fullTowerGaloisGroup k L A l))
    (V : layerPlace H) : ∃ W : fullTowerPlace k L A l, liesOverLayerPlace H W V := by
  have := layerPlaceBijection_alg hA H
  obtain ⟨U, hU⟩ := exists_valuationSubring_comap_eq₁₃ (L := maximalProLExtension k L A l) V.1
  have hU' : U.comap (fixedLayer H).val.toRingHom = V.1 := hU
  refine ⟨⟨U, fun h => V.2.2 (hU.symm.trans ((comap_valuationSubring_eq_top_iff U).2 h)), fun a => ?_⟩, hU'⟩
  have h1 : algebraMap L (fixedLayer H) (algebraMap k L a) ∈ V.1 := V.2.1 ⟨_, ⟨a, rfl⟩⟩
  rw [← hU', ValuationSubring.mem_comap] at h1
  have e : (fixedLayer H).val.toRingHom (algebraMap L (fixedLayer H) (algebraMap k L a)) =
      algebraMap L (maximalProLExtension k L A l) (algebraMap k L a) := (fixedLayer H).val.commutes _
  rw [e] at h1
  exact h1

theorem layerPlaceBijection_ext {K F : Type} [Field K] [Field F] [Algebra K F] {V V' : HPlace K F}
    (h : V.1 = V'.1) : V = V' := Subtype.ext h

theorem layerPlaceBijection_holds : LayerPlaceBijection := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hH hb hA H hO
  obtain ⟨-, -, -, hs, hs', -, -⟩ := hH
  have hA1 : Algebra.IsAlgebraic L A := hs.2.2.2.2.1
  have hA2 : Algebra.IsAlgebraic L' A' := hs'.2.2.2.2.1
  have key := hA.1 H hO
  let r := placeBelowFixedField hA1 H
  let r' := placeBelowFixedField hA2 (partnerSubgroup₂ al H)
  have hk : ∀ W W₂ : fullTowerPlace k L A l, r W = r W₂ ↔ r' (be W) = r' (be W₂) := by
    intro W W₂
    constructor
    · intro h
      exact layerPlaceBijection_ext ((key W W₂).1 (congrArg (fun V : layerPlace H => V.1) h))
    · intro h
      exact layerPlaceBijection_ext ((key W W₂).2 (congrArg (fun V : layerPlace (partnerSubgroup₂ al H) => V.1) h))
  choose s hs1 using layerPlaceBijection_surj hA1 H
  choose s' hs1' using layerPlaceBijection_surj hA2 (partnerSubgroup₂ al H)
  have hsr : ∀ V, r (s V) = V := fun V => layerPlaceBijection_ext (hs1 V)
  have hsr' : ∀ V, r' (s' V) = V := fun V => layerPlaceBijection_ext (hs1' V)
  refine ⟨Equiv.mk (fun V => r' (be (s V))) (fun V' => r (be.symm (s' V'))) ?_ ?_,
    fun W => ⟨r W, rfl, ?_⟩⟩
  · intro V
    show r (be.symm (s' (r' (be (s V))))) = V
    have h1 : r' (be (be.symm (s' (r' (be (s V)))))) = r' (be (s V)) := by
      rw [be.apply_symm_apply]; exact hsr' _
    rw [(hk _ _).2 h1, hsr]
  · intro V'
    show r' (be (s (r (be.symm (s' V'))))) = V'
    rw [(hk _ _).1 (hsr _), be.apply_symm_apply, hsr']
  · show (be W).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom = (r' (be (s (r W)))).1
    exact (congrArg (fun V : layerPlace (partnerSubgroup₂ al H) => V.1) ((hk _ _).1 (hsr (r W)))).symm

end G
end PadicSections

end
