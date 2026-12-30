import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.AugmentationNilpotence.IndexPrimePower
namespace AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
open MonoidAlgebra
noncomputable section

theorem augmentationPowerInclusion_holds (p : ℕ) [Fact p.Prime] : AugmentationPowerInclusion p := by
  intro F _ V _ e h j hidx
  obtain ⟨E, hE, hA⟩ := exists_augmentationSpan_top_pow_le_of_index p V e hidx
  refine ⟨E * (h + 1) * (j + 1), by positivity, ?_⟩
  intro k N s hN hNV hs hV hc hpw f hf a l hl
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hB : (augmentationSpan V 1 ⊔ powMultiples p 1) ^ ((h + 1) * p ^ k) ≤ augmentationSpan N 1 ⊔ powMultiples p 1 :=
    augmentationSpan_sup_powMultiples_pow_le p N V h k s hs hV hc hpw _ (by nlinarith)
  have hC : (augmentationSpan N 1 ⊔ powMultiples p 1) ^ (j + 1) ≤ augmentationSpan N (j + 1) ⊔ powMultiples p 1 :=
    (sup_pow_le_pow_sup_of_twoSided _ _ (powerMultiples_mul_top p 1) (top_mul_powerMultiples p 1) _).trans
      (sup_le_sup_right (augmentationSpan_one_pow_le N (j + 1)) _)
  have hM : augmentationSpan (⊤ : Subgroup F) 1 ^ (E * (h + 1) * (j + 1) * p ^ k) ≤
      augmentationSpan N (j + 1) ⊔ powMultiples p 1 := by
    have : E * (h + 1) * (j + 1) * p ^ k = E * ((h + 1) * p ^ k) * (j + 1) := by ring
    rw [this, pow_mul, pow_mul]
    exact (pow_le_pow_left' ((pow_le_pow_left' hA _).trans hB) _).trans hC
  set K := augmentationSpan N (j + 1)
  set L := a * (E * (h + 1) * (j + 1) * p ^ k)
  have hMa : augmentationSpan (⊤ : Subgroup F) 1 ^ L ≤ K ⊔ powMultiples p a := by
    rw [show L = (E * (h + 1) * (j + 1) * p ^ k) * a from mul_comm _ _, pow_mul]
    exact (pow_le_pow_left' hM a).trans (sup_powerMultiples_one_pow_le p K (G_rid N _) (G_lid N _) a)
  have htake : augmentationProd (l.take L) ∈ K ⊔ powMultiples p a := by
    have := P_mem_pow (⊤ : Subgroup F) (l.take L) (fun v _ => Subgroup.mem_top v)
    rw [List.length_take, min_eq_left hl] at this
    exact hMa this
  have hmem : augmentationProd l ∈ K ⊔ powMultiples p a := by
    have hsplit : augmentationProd l = augmentationProd (l.take L) * augmentationProd (l.drop L) := by
      rw [← augmentationProd_append, List.take_append_drop]
    rw [hsplit]
    have hr : (K ⊔ powMultiples p a) * ⊤ ≤ K ⊔ powMultiples p a := by
      rw [Submodule.sup_mul]; exact sup_le_sup (G_rid N _) (powerMultiples_mul_top p a)
    exact hr (Submodule.mul_mem_mul htake Submodule.mem_top)
  rw [dif_eq_linearExtension_augmentationProd]
  have hK : ∀ y ∈ augmentationSpan N (j + 1), groupAlgebraLinearExtension f y = 0 := by
    intro y hy'
    unfold augmentationSpan at hy'
    induction hy' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l', hl', hlen', g, rfl⟩ := hx
      rw [groupAlgebraLinearExtension_mul_of, ← dif_eq_linearExtension_augmentationProd]
      exact hf l' hl' hlen' g
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_zsmul, hx, smul_zero]
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  rw [← hyz, map_add, hK y hy, zero_add]
  exact pow_dvd_linearExtension_of_mem_powerMultiples p f a z hz

end
end AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
