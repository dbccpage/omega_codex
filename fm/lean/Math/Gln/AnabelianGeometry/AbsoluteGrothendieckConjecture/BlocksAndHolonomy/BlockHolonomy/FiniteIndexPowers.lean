import Mathlib

namespace AbsoluteGrothendieck.HolonomyTower.Holo

theorem ho_index {H0 A : Type} [Group H0] [AddCommGroup A] (κ : H0 → A)
    (hκ : ∀ a b, κ (a * b) = κ a + κ b) (H : Subgroup H0) (g : H0) :
    ∃ u ∈ H, κ u = H.index • κ g := by
  have h0 : κ 1 = 0 := by
    have := hκ 1 1
    rw [mul_one] at this
    exact (add_left_cancel (a := κ 1) (by rw [add_zero]; exact this.symm))
  let φ : H0 →* Multiplicative A :=
    { toFun := fun a => Multiplicative.ofAdd (κ a)
      map_one' := by rw [h0]; rfl
      map_mul' := fun a b => by rw [hκ]; rfl }
  have hsurj := φ.rangeRestrict_surjective
  obtain ⟨q, hq⟩ := Subgroup.index_map_dvd (H := H) hsurj
  have pm := (H.map φ.rangeRestrict).pow_index_mem (φ.rangeRestrict g)
  have pm2 : (φ.rangeRestrict g) ^ H.index ∈ H.map φ.rangeRestrict := by
    rw [hq, pow_mul]; exact Subgroup.pow_mem _ pm q
  obtain ⟨u, hu, hfu⟩ := Subgroup.mem_map.1 pm2
  refine ⟨u, hu, ?_⟩
  have h1 : φ u = (φ g) ^ H.index := by
    have := congrArg Subtype.val hfu
    simpa using this
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_pow] at h2
  exact h2

end AbsoluteGrothendieck.HolonomyTower.Holo
