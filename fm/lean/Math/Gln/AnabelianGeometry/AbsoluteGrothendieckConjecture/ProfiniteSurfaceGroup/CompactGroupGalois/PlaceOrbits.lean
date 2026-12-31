import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ValuationSubringExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section
set_option linter.style.haveILetI false

theorem compact_group_place_orbits : Orb_Cut := by
  intro k _ M _ _ G _ _ _ _ KK _ _ af j hL hFx
  letI : Algebra M KK := (j : M →+* KK).toAlgebra
  have hO : ∀ z : KK, IsOpen {f : G | af f z = z} := hL.2
  have hF : ∀ z : KK, (∀ f : G, af f z = z) → z ∈ Set.range (algebraMap M KK) := fun z h => (hFx z).1 h
  have hM' : ∀ (f : G) (m : M), af f (j m) = j m := fun f m => (hFx (j m)).2 ⟨m, rfl⟩ f
  have hM : ∀ (f : G) (m : M), af f (algebraMap M KK m) = algebraMap M KK m := hM'
  have hG := isGalois_of_isOpen_stabiliser hO hF
  have hj : ∀ c : k, algebraMap k KK c = algebraMap M KK (algebraMap k M c) := fun c => (j.commutes c).symm
  refine ⟨fun V => ?_, fun O => ?_, fun O O' => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨O, hO'⟩ := exists_valuationSubring_comap_algebraMap_eq₄ (KK := KK) V.1
    refine ⟨⟨O, fun c => ?_, fun ht => V.2.2 ?_⟩, hO'⟩
    · have h1 := V.2.1 c
      rw [← hO', ValuationSubring.mem_comap] at h1
      rw [hj]; exact h1
    · rw [← hO', ht]
      exact ValuationSubring.ext _ _ fun x => ⟨fun _ => ValuationSubring.mem_top _, fun _ => ValuationSubring.mem_top _⟩
  · refine ⟨⟨O.1.comap (algebraMap M KK), fun c => ?_, valuationSubring_comap_ne_top_of_isAlgebraic₂ O.2.2⟩, rfl⟩
    rw [ValuationSubring.mem_comap, ← hj]; exact O.2.1 c
  · obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := M) O.1 O'.1 fun m => SetLike.ext_iff.1 h m
    obtain ⟨f, hf⟩ := exists_group_element_eq_algEquiv hO hF hM δ
    exact ⟨f, fun z => (hδ z).trans (by rw [hf])⟩
  · rintro ⟨f, hf⟩
    refine ValuationSubring.ext _ _ fun m => ?_
    show j m ∈ O.1 ↔ j m ∈ O'.1
    rw [hf (j m), hM' f m]

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
