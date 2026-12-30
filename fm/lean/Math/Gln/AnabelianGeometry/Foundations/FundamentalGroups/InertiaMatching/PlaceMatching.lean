import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.StabilizerConjugation

noncomputable section

namespace PadicSections
namespace G

open B

theorem map_conj_map_mulEquiv {G₁ G₂ : Type} [Group G₁] [Group G₂] (al : G₁ ≃* G₂) (σ : G₁)
    (S : Subgroup G₁) :
    (S.map (MulAut.conj σ).toMonoidHom).map al.toMonoidHom =
      (S.map al.toMonoidHom).map (MulAut.conj (al σ)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [map_mul, map_inv]

theorem placeMatchingOfInertia_holds : PlaceMatchingOfInertia := by
  intro l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al hi₁ hi₂ hk
  have hf : ∀ W : fullTowerPlace k L A l, ∃ W' : fullTowerPlace k' L' A' l,
      (twStab W).map al.toMonoidHom = twStab W' := by
    intro W
    obtain ⟨W', hW'⟩ := (hk (twStab W)).1 ⟨W, rfl⟩
    exact ⟨W', hW'⟩
  have hg : ∀ W' : fullTowerPlace k' L' A' l, ∃ W : fullTowerPlace k L A l,
      (twStab W').map al.symm.toMonoidHom = twStab W := by
    intro W'
    have hmm : ((twStab W').map al.symm.toMonoidHom).map al.toMonoidHom = twStab W' := by
      rw [Subgroup.map_map]
      conv_rhs => rw [← Subgroup.map_id (twStab W')]
      congr 1
      exact MonoidHom.ext fun x => al.apply_symm_apply x
    obtain ⟨W, hW⟩ := (hk _).2 ⟨W', hmm⟩
    exact ⟨W, hW⟩
  choose f hf1 using hf
  choose g hg1 using hg
  have hback : ∀ (S : Subgroup (fullTowerGaloisGroup k L A l)),
      (S.map al.toMonoidHom).map al.symm.toMonoidHom = S := by
    intro S
    rw [Subgroup.map_map]
    conv_rhs => rw [← Subgroup.map_id S]
    congr 1
    exact MonoidHom.ext fun x => al.symm_apply_apply x
  have hfwd : ∀ (S : Subgroup (fullTowerGaloisGroup k' L' A' l)),
      (S.map al.symm.toMonoidHom).map al.toMonoidHom = S := by
    intro S
    rw [Subgroup.map_map]
    conv_rhs => rw [← Subgroup.map_id S]
    congr 1
    exact MonoidHom.ext fun x => al.apply_symm_apply x
  let be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l :=
    { toFun := f
      invFun := g
      left_inv := by
        intro W
        apply hi₁
        rw [← hg1, ← hf1, hback]
      right_inv := by
        intro W'
        apply hi₂
        rw [← hf1, ← hg1, hfwd] }
  refine ⟨be, fun W => hf1 W, ?_⟩
  intro σ W W₂ h
  have h3 := hi₂ (be W₂) (movedTowerPlace (al σ) (be W)) (by
    show twStab (f W₂) = _
    rw [← hf1, placeMatchingOfInertia_conj σ W W₂ h,
      placeMatchingOfInertia_conj (al σ) (be W) (movedTowerPlace (al σ) (be W)) rfl,
      map_conj_map_mulEquiv al.toMulEquiv σ]
    show _ = (twStab (f W)).map _
    rw [← hf1]
    rfl)
  rw [h3]
  rfl

end G
end PadicSections

end
