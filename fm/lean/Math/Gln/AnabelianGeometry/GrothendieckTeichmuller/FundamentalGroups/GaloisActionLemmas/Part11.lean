import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

namespace EquivariantTuples

private lemma exists_notMem_range_planeConfiguration {I : Type} [Finite I] (a : PlaneConfiguration I) : ∃ z : ℂ, z ∉ Set.range a.1 := by
  obtain ⟨z, hz⟩ := (Set.finite_range a.1).infinite_compl.nonempty
  exact ⟨z, hz⟩

private lemma isRoot_map_sub_iff {K : Type} [Field K] (ι : K →+* ℂ) (p q : K[X]) (w : ℂ) :
    ((p - q).map ι).IsRoot w ↔ p.eval₂ ι w = q.eval₂ ι w := by
  rw [Polynomial.IsRoot.def, Polynomial.map_sub, eval_sub, eval_map, eval_map, sub_eq_zero]

private lemma injective_eval_of_col {K : Type} [Field K] (ι : K →+* ℂ) {I J : Type} (S : I ↪ K) (h : J → K[X])
    (hc : Col S h) (z : PuncturedLine (cf ι S)) : Function.Injective (fun j => (h j).eval₂ ι z.1) := by
  intro j k hjk
  by_contra hne
  obtain ⟨hne', hs, hr⟩ := hc j k hne
  have hroot : ((h j - h k).map ι).IsRoot z.1 := (isRoot_map_sub_iff ι _ _ _).2 hjk
  obtain ⟨r, hr'⟩ := hs.mem_range_of_isRoot (sub_ne_zero.mpr hne') hroot
  have hrr : (h j - h k).IsRoot r := by
    rw [← hr'] at hroot
    exact hroot.of_map ι.injective
  obtain ⟨i, hi⟩ := hr r hrr
  exact z.2 ⟨i, by rw [← hr', ← hi]; rfl⟩

private lemma collision_of_eval_injective {K : Type} [Field K] (ι : K →+* ℂ) {I J : Type} [Finite I] (S : I ↪ K)
    (h : J → K[X]) (hinj : ∀ z : PuncturedLine (cf ι S), Function.Injective (fun j => (h j).eval₂ ι z.1)) :
    Col S h := by
  have key : ∀ j k, j ≠ k → ∀ w : ℂ, ((h j - h k).map ι).IsRoot w → w ∈ Set.range (cf ι S).1 := by
    intro j k hne w hw
    by_contra hw'
    exact hne (hinj ⟨w, hw'⟩ ((isRoot_map_sub_iff ι _ _ _).1 hw))
  intro j k hne
  have hne0 : h j ≠ h k := by
    intro heq
    obtain ⟨z, hz⟩ := exists_notMem_range_planeConfiguration (cf ι S)
    exact hz (key j k hne z (by rw [heq, sub_self, Polynomial.map_zero]; exact Polynomial.IsRoot.def.mpr (eval_zero)))
  refine ⟨hne0, ?_, ?_⟩
  · refine Splits.of_splits_map ι (IsAlgClosed.splits _) ?_
    intro a ha
    rw [mem_roots (Polynomial.map_ne_zero (sub_ne_zero.mpr hne0))] at ha
    obtain ⟨i, hi⟩ := key j k hne a ha
    exact ⟨S i, hi⟩
  · intro r hr
    obtain ⟨i, hi⟩ := key j k hne (ι r) (hr.map)
    exact ⟨i, ι.injective hi⟩

private lemma continuous_eval_puncturedLine {K : Type} [Field K] (ι : K →+* ℂ) {I J : Type} (S : I ↪ K) (h : J → K[X]) :
    Continuous (fun (z : PuncturedLine (cf ι S)) (j : J) => (h j).eval₂ ι z.1) := by
  refine continuous_pi fun j => ?_
  have e : (fun z : PuncturedLine (cf ι S) => (h j).eval₂ ι z.1) = fun z => ((h j).map ι).eval z.1 := by
    funext z; rw [eval_map]
  rw [e]
  exact ((h j).map ι).continuous.comp continuous_subtype_val

theorem fundamentalGroupAction_ninth_holds : RootsDescendAlongEmbedding := by
  intro K _ ι I J S h _
  constructor
  · intro hc
    refine ⟨mk.comp ⟨fun z => ⟨fun j => (h j).eval₂ ι z.1, injective_eval_of_col ι S h hc z⟩,
      (continuous_eval_puncturedLine ι S h).subtype_mk _⟩, fun z => ⟨_, rfl, rfl⟩⟩
  · rintro ⟨l, hl⟩
    refine collision_of_eval_injective ι S h fun z => ?_
    obtain ⟨a, ha, -⟩ := hl z
    have ha2 := a.2
    rw [ha] at ha2
    exact ha2

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
