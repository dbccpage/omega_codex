import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.TowerStatement

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Classical

theorem almostDualIdentityTower_holds : almostDualIdentityTower := by
  intro K N _ _ _ R D S T d d' hDTS h1 h2
  obtain ⟨n, a, b, hab, hid⟩ := h1
  obtain ⟨m, a', b', hab', hid'⟩ := h2
  refine ⟨n * m, fun j => a (finProdFinEquiv.symm j).1 * a' (finProdFinEquiv.symm j).2,
    fun j => b (finProdFinEquiv.symm j).1 * b' (finProdFinEquiv.symm j).2, ?_, ?_⟩
  · intro j
    exact ⟨R.mul_mem (hab _).1 (hab' _).1, R.mul_mem (hab _).2 (hab' _).2⟩
  · intro σ hD
    have e : ∑ j : Fin (n * m), a (finProdFinEquiv.symm j).1 * a' (finProdFinEquiv.symm j).2 *
        σ (b (finProdFinEquiv.symm j).1 * b' (finProdFinEquiv.symm j).2) =
        (∑ i, a i * σ (b i)) * (∑ l, a' l * σ (b' l)) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Equiv.symm_apply_apply, map_mul]
      ring
    rw [e, hid σ hD]
    by_cases hs : S σ
    · rw [if_pos hs, hid' σ hs]
      split_ifs <;> simp
    · have : ¬ T σ := fun h => hs (hDTS σ hD h)
      rw [if_neg hs, if_neg this, zero_mul]

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
