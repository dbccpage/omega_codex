import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.PositivePart01

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set

private theorem hat_map_of {G H : Type} [Group G] [Group H] (f : G →* H) (g : G) :
    Hat.map f (Hat.of g) = Hat.of (f g) := Hat.lift_of _ g

theorem braid_profinite_of (braidThirdLemma : BraidGroupFact3) (hKerCl : KerCl) (hPiHat : PiHat) (hUBas : UBas) (hREX : P1.RightExactCompletion) (hLEX : P1.CompletionLeftExact) :
    BrP := by
  intro I n e a b
  have hs : Function.Surjective (braidPermutation n) := fun u => ⟨_, (positive_braid_of_perm braid_permutation_holds n).2 u⟩
  obtain ⟨s, hsv⟩ := hs (mo e a b)
  obtain ⟨_, ⟨γ, rfl⟩, -⟩ := (braidThirdLemma I n e a b).surjOn hsv
  have h0 : mo e a a = 1 := by ext i; simp [mo]
  have hU : ∀ g, g ∈ DiscreteFundamentalGroup a ↔ g ∈ DiscretePathClasses a a := fun g => by rw [← (hUBas _).1 a]; rfl
  have hinj : Function.Injective (Hat.map ((br e).comp (DiscreteFundamentalGroup a).subtype)) := by
    refine hLEX _ _ _ (fun x y h => Subtype.ext
      ((braidThirdLemma I n e a a).injOn ((hU _).1 x.2) ((hU _).1 y.2) h)) (Or.inl ?_)
    refine Subgroup.finiteIndex_of_le (H := (braidPermutation n).ker) fun g hg => ?_
    obtain ⟨x, hx, rfl⟩ := (braidThirdLemma I n e a a).surjOn (show braidPermutation n g = mo e a a from h0 ▸ hg)
    exact ⟨⟨x, (hU _).2 hx⟩, rfl⟩
  have hcomp : ⇑(Hat.map ((br e).comp (DiscreteFundamentalGroup a).subtype)) =
      fun x => Hat.map (br e) (Hat.map (DiscreteFundamentalGroup a).subtype x) :=
    Hat.ext (Hat.map _).continuous ((Hat.map _).continuous.comp (Hat.map _).continuous)
      fun x => by simp only [hat_map_of]; rfl
  have hI : InjOn (Hat.map (br e)) (P a b) := by
    intro p hp q hq h
    have hp' := P.mul (P.inv (cls_mem γ)) hp
    have hq' := P.mul (P.inv (cls_mem γ)) hq
    rw [← (hPiHat _ a).2] at hp' hq'
    obtain ⟨x, hx⟩ := hp'
    obtain ⟨y, hy⟩ := hq'
    have : x = y := hinj (by simp only [hcomp, hx, hy, map_mul, h])
    rw [this, hy] at hx
    exact (mul_left_cancel hx).symm
  have him : Hat.map (br e) '' P a b = {g | Hat.map (braidPermutation n) g = Hat.of (mo e a b)} := by
    rw [(hKerCl _ _ (br e) a).1 b, (braidThirdLemma I n e a b).image_eq]
    refine Subset.antisymm (closure_minimal ?_ (isClosed_eq (Hat.map _).continuous continuous_const))
      fun g hg => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact (hat_map_of _ g).trans (congrArg _ hg)
    · have hg' : Hat.map (braidPermutation n) g = Hat.of (mo e a b) := hg
      have hk : g * (Hat.of s)⁻¹ ∈ (Hat.map (braidPermutation n)).toMonoidHom.ker := by
        show Hat.map (braidPermutation n) _ = 1
        rw [map_mul, map_inv, hat_map_of, hsv, hg', mul_inv_cancel]
      rw [(hREX _ _ _ hs).2, cl, ← Subgroup.coe_map, Subgroup.closure_eq] at hk
      have := map_mem_closure (f := fun x => x * Hat.of s)
        (t := Hat.of '' {g | braidPermutation n g = mo e a b}) (continuous_id.mul continuous_const) hk (by
          rintro _ ⟨k, hk, rfl⟩
          refine ⟨k * s, ?_, map_mul _ _ _⟩
          have hk' : braidPermutation n k = 1 := hk
          show braidPermutation n _ = _
          rw [map_mul, hk', one_mul, hsv])
      simpa using this
  exact him ▸ hI.bijOn_image

end PadicSections.GrothendieckTeichmullerTheory.T
