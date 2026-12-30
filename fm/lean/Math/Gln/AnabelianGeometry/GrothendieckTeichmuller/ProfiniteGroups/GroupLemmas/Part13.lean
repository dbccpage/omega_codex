import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

namespace PadicSections.GrothendieckTeichmullerTheory

theorem RatioWindingPullback.comm {I J : Type} (j : J ↪ I) :
    (fg j).comp (mk : C(PlaneConfiguration I, M I)) = (mk : C(PlaneConfiguration J, M J)).comp (forgetConfiguration j) := by
  ext a; rfl

theorem RatioWindingPullback.pull {I J : Type} (j : J ↪ I) {i i' k l : J} {w : G (M J) →ₜ* ProfiniteInt₃}
    (hw : IsRatioWinding i i' k l w) : IsRatioWinding (j i) (j i') (j k) (j l) (w.comp (profinitePathMap (fg j))) := by
  intro x γ θ n hf hn
  have key : profinitePathMap (fg j) (profinitePathMap mk (cls γ)) = profinitePathMap mk (cls (γ.map (forgetConfiguration j).continuous)) := by
    rw [← profinitePathMap_comp, RatioWindingPullback.comm, profinitePathMap_comp, gmap_cls_eq_cls_map]
  have h2 := hw (forgetConfiguration j x) (γ.map (forgetConfiguration j).continuous) θ n (fun s => hf s) hn
  change w (profinitePathMap (fg j) (profinitePathMap mk (cls γ))) = zi n
  rw [key]
  exact h2

end PadicSections.GrothendieckTeichmullerTheory
