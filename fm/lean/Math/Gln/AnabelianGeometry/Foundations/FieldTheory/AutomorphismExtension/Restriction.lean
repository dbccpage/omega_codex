import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_ringHom_restrict_of_mapsTo_range {L A : Type} [Field L] [Field A] (j : L →+* A) (si : A →+* A)
    (h : ∀ a, ∃ a', si (j a) = j a') : ∃ κ : L →+* L, ∀ a, j (κ a) = si (j a) := by
  choose f hf using h
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · exact j.injective (by rw [← hf, map_one, map_one])
  · intro x y; exact j.injective (by rw [← hf, map_mul, map_mul, map_mul, hf, hf])
  · exact j.injective (by rw [← hf, map_zero, map_zero])
  · intro x y; exact j.injective (by rw [← hf, map_add, map_add, map_add, hf, hf])
  · intro a; exact (hf a).symm

theorem exists_ringEquiv_restrict_of_mapsTo_range {L A : Type} [Field L] [Field A] (j : L →+* A) (si : A ≃+* A)
    (h : ∀ a, ∃ a', si (j a) = j a') (hs : ∀ a, ∃ a', si.symm (j a) = j a') :
    ∃ σ : L ≃+* L, ∀ a, j (σ a) = si (j a) := by
  obtain ⟨κ, hκ⟩ := exists_ringHom_restrict_of_mapsTo_range j si.toRingHom h
  obtain ⟨κ', hκ'⟩ := exists_ringHom_restrict_of_mapsTo_range j si.symm.toRingHom hs
  refine ⟨{ κ with
    invFun := κ'
    left_inv := fun a => j.injective (by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe]
      rw [hκ', hκ]; simp)
    right_inv := fun a => j.injective (by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe]
      rw [hκ, hκ']; simp) }, fun a => hκ a⟩

end G
end PadicSections
