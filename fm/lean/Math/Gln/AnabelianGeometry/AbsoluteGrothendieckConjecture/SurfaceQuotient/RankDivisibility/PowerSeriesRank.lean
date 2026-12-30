import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.ReductionModPrime
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.PowerSeriesIdeals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SubstitutionNearIdentity

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem ofList_take_eq_constVarPowIdeal (i : ℕ) : Ideal.ofList ((p : padicIntMvPowerSeries p h) :: (List.ofFn fun j : Fin h => (X j : padicIntMvPowerSeries p h)).take i) =
    constVarPowIdeal (p : ℤ_[p]) 1 (Finset.univ.filter fun j : Fin h => (j : ℕ) < i) := by
  refine congrArg Ideal.span (Set.ext fun r => ?_)
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_take_iff_getElem, List.length_ofFn, List.getElem_ofFn,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, pow_one,
    map_natCast]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, (lt_min_iff.1 hj).2⟩, (lt_min_iff.1 hj).1, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, lt_min hj j.2, rfl⟩

theorem El_prime_cons_X : isSuccessivelyNonZeroDivisor ((p : padicIntMvPowerSeries p h) :: List.ofFn fun j : Fin h => (X j : padicIntMvPowerSeries p h)) := by
  haveI : IsDomain (padicIntMvPowerSeries p h) := NoZeroDivisors.to_isDomain _
  intro i hi a
  cases i with
  | zero =>
    rw [List.take_zero, Ideal.ofList_nil, List.getElem_cons_zero, Ideal.mem_bot, Ideal.mem_bot]
    exact fun H => (mul_eq_zero.1 H).resolve_left padicMvPowerSeries_prime_ne_zero
  | succ i =>
    rw [List.take_succ_cons, ofList_take_eq_constVarPowIdeal, List.getElem_cons_succ, List.getElem_ofFn]
    exact mem_constVarPowIdeal_of_X_mul_mem _ _ (by simp) a

theorem ofList_max : Ideal.ofList ((p : padicIntMvPowerSeries p h) :: List.ofFn fun j : Fin h => (X j : padicIntMvPowerSeries p h)) =
    IsLocalRing.maximalIdeal (padicIntMvPowerSeries p h) := by
  have h1 := ofList_take_eq_constVarPowIdeal (p := p) (h := h) h
  rw [List.take_of_length_le (by simp), Finset.filter_true_of_mem fun j _ => j.2] at h1
  rw [h1, constVarPowIdeal_one_eq_maximalIdeal]

theorem padicGroupLike_sub_one_mem_constVarPowIdeal (a : Fin h → ℤ_[p]) : th p a - 1 ∈ constVarPowIdeal (p : ℤ_[p]) 1 Finset.univ := by
  rw [mem_constVarPowIdeal_one_iff, map_sub, map_one, th, map_prod, Finset.prod_eq_one fun j _ => constantCoeff_padicBinomialPow_eq_one j (a j), sub_self]
  exact dvd_zero _

theorem padicGroupLike_single_eq_X_add_one (i : Fin h) : th p (Pi.single i 1) = X i + 1 := by
  rw [th, Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, padicBinomialPow_zero_eq_one]) (by simp),
    Pi.single_eq_same, padicBinomialPow_one_eq_one_add_X, add_comm]

theorem relIndex_eq_pow_of_surjective_padic {G : Type} [Group G] {W Z : Subgroup G} (ab : W →* Multiplicative (Fin h → ℤ_[p]))
    (hs : Function.Surjective ab) (hZ : ∀ w : W, (w : G) ∈ Z ↔ ∀ j : Fin h, (p : ℤ_[p]) ∣ (ab w).toAdd j) :
    Z.relIndex W = p ^ h := by
  let c : Multiplicative (Fin h → ℤ_[p]) →* Multiplicative (Fin h → ZMod p) :=
    AddMonoidHom.toMultiplicative ((PadicInt.toZMod : ℤ_[p] →+* ZMod p).toAddMonoidHom.compLeft (Fin h))
  have hc : Function.Surjective c := fun a =>
    ⟨Multiplicative.ofAdd fun j => ((a.toAdd j).val : ℤ_[p]), funext fun j => by
      change PadicInt.toZMod ((a.toAdd j).val : ℤ_[p]) = a.toAdd j
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have e : Z.subgroupOf W = (c.comp ab).ker := by
    ext y
    rw [Subgroup.mem_subgroupOf, hZ]
    exact ⟨fun H => funext fun j => (padicInt_toZMod_eq_zero_iff_dvd _).2 (H j), fun H j => (padicInt_toZMod_eq_zero_iff_dvd _).1 (congrFun H j)⟩
  have hcs : Function.Surjective (c.comp ab) := hc.comp hs
  rw [Subgroup.relIndex, e, Subgroup.index_ker, MonoidHom.range_eq_top.2 hcs, Subgroup.card_top]
  change Nat.card (Fin h → ZMod p) = _
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

variable (p)

theorem rank_divisibility_powerSeries : SemilinearDivisibilityOverGroupRing p := by
  intro hD G _ h W Z θ κ ab hc hs hκ hZW hn hZ hch
  haveI : IsDomain (padicIntMvPowerSeries p h) := NoZeroDivisors.to_isDomain _
  have hp : p.Prime := Fact.out
  have hpC : ∀ e : ℕ, (p : padicIntMvPowerSeries p h) ∈ constVarPowIdeal (p : ℤ_[p]) e (Finset.univ : Finset (Fin h)) := fun e =>
    map_natCast (C (σ := Fin h) (R := ℤ_[p])) p ▸ C_mem_constVarPowIdeal _ e _
  have hr := relIndex_eq_pow_of_surjective_padic ab hs hZ
  have hk : ∃ k : ℕ, Z.index = p ^ k := by
    obtain ⟨k, hk⟩ := index_eq_prime_pow_of_chain hch
    exact ⟨h + k, by rw [← Subgroup.relIndex_mul_index hZW, hr, hk, pow_add]⟩
  choose u hu using fun i : Fin h => hs (Multiplicative.ofAdd (Pi.single i 1))
  have hux : ∀ i : Fin h, (κ (u i) : padicIntMvPowerSeries p h) = X i + 1 := fun i => by
    rw [hκ, hu, toAdd_ofAdd, padicGroupLike_single_eq_X_add_one]
  have hsp : Ideal.span ({(p : padicIntMvPowerSeries p h)} ∪ {a : padicIntMvPowerSeries p h | ∃ w : W, a = (κ w : padicIntMvPowerSeries p h) - 1}) =
      IsLocalRing.maximalIdeal (padicIntMvPowerSeries p h) := by
    rw [← constVarPowIdeal_one_eq_maximalIdeal]
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ (rfl | ⟨w, rfl⟩)
      · exact hpC 1
      · rw [hκ]
        exact padicGroupLike_sub_one_mem_constVarPowIdeal _
    · rintro _ (rfl | ⟨i, -, rfl⟩)
      · exact Ideal.subset_span (Or.inl (map_natCast _ p))
      · exact Ideal.subset_span (Or.inr ⟨u i, by simp [hux]⟩)
  have hI : Ideal.span ({(p : padicIntMvPowerSeries p h)} ∪
      {a : padicIntMvPowerSeries p h | ∃ w : W, (w : G) ∈ Z ∧ a = (κ w : padicIntMvPowerSeries p h) - 1}) = constVarPowIdeal (p : ℤ_[p]) p Finset.univ := by
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ (rfl | ⟨z, hz, rfl⟩)
      · exact hpC p
      · choose c hc' using (hZ z).1 hz
        obtain ⟨w, hw⟩ := hs (Multiplicative.ofAdd c)
        have e1 : (ab z).toAdd = (ab (w ^ p)).toAdd := funext fun j => by
          rw [map_pow, hw, toAdd_pow, toAdd_ofAdd, hc', Pi.smul_apply, nsmul_eq_mul]
        have e2 : (κ z : padicIntMvPowerSeries p h) = ((κ w : padicIntMvPowerSeries p h) - 1 + 1) ^ p := by
          rw [hκ, e1, ← hκ, map_pow, Units.val_pow_eq_pow_val, sub_add_cancel]
        obtain ⟨r, hr'⟩ := exists_add_pow_prime_eq hp ((κ w : padicIntMvPowerSeries p h) - 1) 1
        rw [SetLike.mem_coe, e2, hr', one_pow, add_right_comm, add_sub_cancel_right, mul_assoc, mul_assoc]
        exact add_mem (pow_prime_mem_constVarPowIdeal hp _ (hκ w ▸ padicGroupLike_sub_one_mem_constVarPowIdeal _)) (Ideal.mul_mem_right _ _ (hpC p))
    · rintro _ (rfl | ⟨i, -, rfl⟩)
      · exact Ideal.subset_span (Or.inl (map_natCast _ p))
      · obtain ⟨r, hr'⟩ := exists_add_pow_prime_eq hp (X i : padicIntMvPowerSeries p h) 1
        have e1 : (X i : padicIntMvPowerSeries p h) ^ p = ((κ (u i ^ p) : padicIntMvPowerSeries p h) - 1) - (p : padicIntMvPowerSeries p h) * (X i * 1 * r) := by
          rw [map_pow, Units.val_pow_eq_pow_val, hux, hr']
          ring
        have hz : ((u i ^ p : W) : G) ∈ Z := (hZ _).2 fun j => by
          rw [map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul]
          exact Dvd.intro _ rfl
        change (X i : padicIntMvPowerSeries p h) ^ p ∈ (Ideal.span _ : Ideal (padicIntMvPowerSeries p h))
        rw [e1]
        exact sub_mem (Ideal.subset_span (Or.inr ⟨_, hz, rfl⟩))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl)))
  have h1 : Nat.card (padicIntMvPowerSeries p h ⧸ IsLocalRing.maximalIdeal (padicIntMvPowerSeries p h)) = p := by
    rw [← constVarPowIdeal_one_eq_maximalIdeal, card_quotient_constVarPowIdeal, one_pow, pow_one]
  have h2 := card_quotient_constVarPowIdeal (p := p) (h := h) p
  rw [← hI, ← hr] at h2
  exact ⟨hD G _ W Z θ κ _ hc hn hZW hk hch (isRegular_of_isSuccessivelyNonZeroDivisor El_prime_cons_X ofList_max) ofList_max hsp h1 h2,
    DvP_of_card_quotient_eq_pow_relIndex hD G _ W Z θ κ _ padicMvPowerSeries_prime_natCast hc hn hZW hk hch El_prime_cons_X ofList_max hsp h1 h2⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
