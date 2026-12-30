import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTowerStability.TowerPreserved
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTowerStability.PlaceSetPreserved
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Defs

noncomputable section

namespace PadicSections
namespace G

open B

theorem frobenius_keeps_lower_tower_holds : FrobeniusPreservesTower := by
  intro k L A _ _ _ _ _ l S x hyp hx W hW Q php hfrob hfix
  obtain ⟨⟨d, hd1, hQ⟩, he1, he2, hkQ, -, hov⟩ := hfrob
  have : IsAlgClosed k := hyp.1
  have hf : ∀ m, php m ∈ W.1 ↔ m ∈ W.1 := fun m => SetLike.ext_iff.mp hfix m
  have he1' : ∀ a : L, ∃ a' : L, php.symm (algebraMap L (twT k L A l (insert x S)) a) =
      algebraMap L (twT k L A l (insert x S)) a' := he2
  have he2' : ∀ a : L, ∃ a' : L, php.symm.symm (algebraMap L (twT k L A l (insert x S)) a) =
      algebraMap L (twT k L A l (insert x S)) a' := he1
  have hov' : ∀ W' : ValuationSubring (twT k L A l (insert x S)),
      twOverSet k L (insert x S) _ W' ↔
        twOverSet k L (insert x S) _ (W'.comap php.symm.toRingHom) := by
    intro W'
    have h := hov (W'.comap php.symm.toRingHom)
    have heq : (W'.comap php.symm.toRingHom).comap php.toRingHom = W' := by
      ext m
      show php.symm (php m) ∈ W' ↔ m ∈ W'
      rw [RingEquiv.symm_apply_apply]
    rw [heq] at h
    exact h.symm
  have hfix' : W.1.comap php.symm.toRingHom = W.1 := by
    ext m
    show php.symm m ∈ W.1 ↔ m ∈ W.1
    have := hf (php.symm m)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · exfalso
      have := hkQ 0
      simp [h] at this
    · exact h
  have hk : ∀ c : k, ∃ c' : k, php (algebraMap L _ (algebraMap k L c)) =
      algebraMap L (twT k L A l (insert x S)) (algebraMap k L c') :=
    fun c => ⟨c ^ Q, by rw [hkQ, map_pow, map_pow]⟩
  have hk' : ∀ c : k, ∃ c' : k, php.symm (algebraMap L _ (algebraMap k L c)) =
      algebraMap L (twT k L A l (insert x S)) (algebraMap k L c') := by
    intro c
    obtain ⟨d', hd'⟩ := IsAlgClosed.exists_pow_nat_eq c hQ0
    refine ⟨d', ?_⟩
    apply php.injective
    rw [RingEquiv.apply_symm_apply, hkQ, ← hd', map_pow, map_pow]
  have hS := frobeniusKeepsTower_keepS hx W.1 hW php he1 he2 hov hfix
  have hS' := frobeniusKeepsTower_keepS hx W.1 hW php.symm he1' he2' hov' hfix'
  refine ⟨fun y hy => ⟨ringEquiv_mem_twT_of_placeSet_stable l S x php he1 he2 hk hS y hy,
    ringEquiv_mem_twT_of_placeSet_stable l S x php.symm he1' he2' hk' hS' y hy⟩, ?_⟩
  intro V hV V' hrel
  rcases hrel with h | h
  · obtain ⟨V'', hV'', he⟩ := hS V hV V'.1 h
    rwa [show V' = V'' from Subtype.ext he.symm]
  · obtain ⟨V'', hV'', he⟩ := hS' V hV V'.1 h
    rwa [show V' = V'' from Subtype.ext he.symm]

end G
end PadicSections
