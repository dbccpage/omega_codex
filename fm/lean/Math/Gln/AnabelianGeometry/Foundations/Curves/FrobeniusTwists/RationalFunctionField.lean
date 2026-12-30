import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.RationalPlaces

namespace PadicSections
namespace G

open Polynomial RatFuncLocalRingPlace RatFuncPlaceValuation RatFuncPlaceAction B WeilBoundSetting

theorem ratFunc_fixed_place_count : FixedPlaceAsymptotics.RatFuncFixedPlaceCount := by
  intro p k K0 _ _ _ e t ψ hp hk hch he ht htop hψt hψc j hj
  have := hk
  have := hch
  have hg := gen_of_top htop
  have hg' := gen_of_top (top_inv htop)
  have hNf : PlacesFixedByIterate ψ j = insert (place (inv_tr ht) 0 hg')
      ((fun a => place ht a hg) '' {a : k | a ^ ((p ^ e) ^ j) = a}) := by
    ext V
    simp only [PlacesFixedByIterate, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_image]
    rcases cls ht hg hg' V with rfl | ⟨a, rfl⟩
    · simp [push_inf ht hg' ψ hψt, Function.iterate_fixed]
    · rw [iter_place ht hg ψ (p ^ e) hψt hψc]
      constructor
      · intro h; exact Or.inr ⟨a, place_inj ht hg h, rfl⟩
      · rintro (h | ⟨b, hb, hba⟩)
        · exact absurd h (place_ne ht hg hg' a)
        · have := place_inj ht hg hba; subst this; rw [hb]
  have hdvd : p ∣ (p ^ e) ^ j := dvd_pow (dvd_pow_self p (by omega)) (by omega)
  have hlt : 1 < (p ^ e) ^ j := Nat.one_lt_pow (by omega) (Nat.one_lt_pow (by omega) hp.one_lt)
  obtain ⟨hfin, hcard⟩ := roots_card (k := k) p ((p ^ e) ^ j) hdvd hlt
  have hnot : place (inv_tr ht) 0 hg' ∉ (fun a => place ht a hg) '' {a : k | a ^ ((p ^ e) ^ j) = a} := by
    rintro ⟨b, _, hb⟩; exact place_ne ht hg hg' b hb
  rw [hNf]
  refine ⟨(hfin.image _).insert _, ?_⟩
  rw [Set.ncard_insert_of_notMem hnot (hfin.image _),
    Set.ncard_image_of_injective _ (fun a b h => place_inj ht hg h), hcard]

end G
end PadicSections
