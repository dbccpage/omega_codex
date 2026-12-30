import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.SmallKernels

namespace PadicSections
namespace G
namespace ProfiniteHomLift

open ProfiniteFiberLift

theorem hom_lift {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
    {H H' : ℕ → Type} [∀ N, Group (H N)] [∀ N, Group (H' N)]
    (pr : ∀ N, G →* H N) (pr' : ∀ N, G' →* H' N) (pi : ∀ N, H (N + 1) →* H N)
    (pi' : ∀ N, H' (N + 1) →* H' N) (phi : ∀ N, H N →* H' N)
    (hsurj' : ∀ N, Function.Surjective (pr' N))
    (hk : ∀ N, IsOpen ((pr N).ker : Set G)) (hk' : ∀ N, IsOpen ((pr' N).ker : Set G'))
    (hc : ∀ N, pr N = (pi N).comp (pr (N + 1))) (hc' : ∀ N, pr' N = (pi' N).comp (pr' (N + 1)))
    (hinf' : (⨅ N, (pr' N).ker) = ⊥)
    (hphi : ∀ N x, phi N (pi N x) = pi' N (phi (N + 1) x)) :
    ∃ f : G →* G', Continuous f ∧ ∀ N g, pr' N (f g) = phi N (pr N g) := by
  have hex : ∀ g : G, ∃ g' : G', ∀ N, pr' N g' = phi N (pr N g) := by
    intro g
    refine lift_exists pr' pi' hsurj' hk' hc' (fun N => phi N (pr N g)) ?_
    intro N
    rw [← hphi, hc N, MonoidHom.comp_apply]
  choose F hF using hex
  let f : G →* G' :=
    { toFun := F
      map_one' := sep pr' hinf' (fun N => by rw [hF, map_one, map_one, map_one])
      map_mul' := fun x y => sep pr' hinf' (fun N => by rw [hF, map_mul, map_mul, map_mul, hF, hF]) }
  have hfF : ∀ g, f g = F g := fun _ => rfl
  refine ⟨f, ?_, fun N g => by rw [hfF, hF]⟩
  apply continuous_of_continuousAt_one f
  intro V hV
  rw [map_one] at hV
  refine Filter.mem_map.mpr ?_
  obtain ⟨U, hUV, hUo, hU1⟩ := mem_nhds_iff.mp hV
  obtain ⟨N, hN⟩ := ker_small pr' pi' hk' hc' hinf' hUo hU1
  refine Filter.mem_of_superset ((hk N).mem_nhds (one_mem (pr N).ker)) ?_
  intro x hx
  apply hUV
  apply hN
  simp only [SetLike.mem_coe, MonoidHom.mem_ker] at hx ⊢
  rw [hfF, hF, hx, map_one]

theorem v3_gen (G G' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
    [T2Space G'] (H H' : ℕ → Type) [∀ N, Group (H N)] [∀ N, Group (H' N)]
    (pr : ∀ N, G →* H N) (pr' : ∀ N, G' →* H' N) (pi : ∀ N, H (N + 1) →* H N)
    (pi' : ∀ N, H' (N + 1) →* H' N) (e : ∀ N, H N ≃* H' N)
    (hsurj : ∀ N, Function.Surjective (pr N)) (hsurj' : ∀ N, Function.Surjective (pr' N))
    (hk : ∀ N, IsOpen ((pr N).ker : Set G)) (hk' : ∀ N, IsOpen ((pr' N).ker : Set G'))
    (hc : ∀ N, pr N = (pi N).comp (pr (N + 1))) (hc' : ∀ N, pr' N = (pi' N).comp (pr' (N + 1)))
    (hinf : (⨅ N, (pr N).ker) = ⊥) (hinf' : (⨅ N, (pr' N).ker) = ⊥)
    (he : ∀ N x, e N (pi N x) = pi' N (e (N + 1) x)) :
    ∃ al : G ≃ₜ* G', ∀ N g, pr' N (al g) = e N (pr N g) := by
  obtain ⟨f, hfc, hf⟩ := hom_lift pr pr' pi pi' (fun N => (e N).toMonoidHom) hsurj' hk hk' hc hc'
    hinf' (fun N x => he N x)
  have he' : ∀ N y, (e N).symm (pi' N y) = pi N ((e (N + 1)).symm y) := by
    intro N y
    apply (e N).injective
    rw [MulEquiv.apply_symm_apply, he, MulEquiv.apply_symm_apply]
  obtain ⟨f', hfc', hf'⟩ := hom_lift pr' pr pi' pi (fun N => (e N).symm.toMonoidHom) hsurj hk' hk
    hc' hc hinf (fun N y => he' N y)
  have hl : ∀ g, f' (f g) = g := fun g => sep pr hinf (fun N => by
    rw [hf', hf]; simp)
  have hr : ∀ g', f (f' g') = g' := fun g' => sep pr' hinf' (fun N => by
    rw [hf, hf']; simp)
  let al : G ≃ₜ* G' :=
    { toFun := f
      invFun := f'
      left_inv := hl
      right_inv := hr
      map_mul' := map_mul f
      continuous_toFun := hfc
      continuous_invFun := hfc' }
  refine ⟨al, ?_⟩
  intro N g
  exact hf N g

end ProfiniteHomLift
end G
end PadicSections
