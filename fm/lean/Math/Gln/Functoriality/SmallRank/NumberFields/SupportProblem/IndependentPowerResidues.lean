import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.KummerDescent
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace ModularityOverCMFields.Z

theorem ki : IndependentNotPrimePower := by
  intro Q N x hQ hN hx hI
  obtain ⟨b, hb⟩ := ModularityOverCMFields.KummerCyclotomicDescent.ne_nat_pow_mul_pow_of_independent Q N x hQ hN hx hI.1 hI.2
  refine ⟨b, fun r m y w hr hbr hm0 hmr hy hw => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Qb, IsPrimitiveRoot ζ (m * r) :=
    IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m * r}) Qb Qb (Set.mem_singleton _)
      (Nat.mul_pos hm0 hr.pos).ne'
  have : NeZero (m * r) := ⟨(Nat.mul_pos hm0 hr.pos).ne'⟩
  set F := IntermediateField.adjoin N {ζ}
  set L : Fld := F.restrictScalars ℚ
  have hζL : ζ ∈ L := (IntermediateField.mem_restrictScalars _).2 (IntermediateField.mem_adjoin_simple_self N ζ)
  have hroot : ∀ z : Qb, z ^ (m * r) = 1 → z ∈ L := fun z hz => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact pow_mem hζL i
  have hNL : N ≤ L := fun a ha => (IntermediateField.mem_restrictScalars _).2 (F.algebraMap_mem ⟨a, ha⟩)
  have hle : N ⊔ cyc (m * r) ≤ L :=
    sup_le hNL (by rw [cyc, IntermediateField.adjoin_le_iff]; exact fun z hz => hroot z hz)
  have H : ∀ σ ∈ Gal L, σ y = y → σ w = w := fun σ hσ => hcon σ
    ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => ModularityOverCMFields.KummerCyclotomicDescent.fix_of_mem hσ (hle ha))
  have hQ0 : (Q : Qb) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hr.ne_zero] at hy; exact hQ0 hy.symm
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hr.ne_zero] at hw; exact hI.1 hw.symm
  have hyL : y ^ r ∈ L := hy ▸ natCast_mem L Q
  have hwL : w ^ r ∈ L := hw ▸ hNL hx
  have hμ : ∀ z : Qb, z ^ r = 1 → z ∈ L := fun z hz => hroot z (by rw [mul_comm, pow_mul, hz, one_pow])
  obtain ⟨k, hk⟩ := ModularityOverCMFields.KummerCyclotomicDescent.kummer L hr hμ hy0 hw0 hyL hwL H
  have hu : w / y ^ k ∈ F := (IntermediateField.mem_restrictScalars _).1 hk
  have hur : (w / y ^ k) ^ r = x / (Q : Qb) ^ k := by rw [div_pow, ← pow_mul, mul_comm, pow_mul, hy, hw]
  have hzN : x / (Q : Qb) ^ k ∈ N := div_mem hx (pow_mem (natCast_mem N Q) k)
  obtain ⟨v, hv, hvr⟩ := ModularityOverCMFields.KummerCyclotomicDescent.descend N hr hm0 hmr hζ hzN (div_ne_zero hI.1 (pow_ne_zero _ hQ0)) hu hur
  exact hb r hbr k v hv (by rw [hvr, mul_div_cancel₀ _ (pow_ne_zero _ hQ0)])

end ModularityOverCMFields.Z
