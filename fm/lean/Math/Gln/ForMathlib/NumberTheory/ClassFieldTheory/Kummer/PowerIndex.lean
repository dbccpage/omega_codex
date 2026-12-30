import Gln.ForMathlib.GroupTheory.PowerIndex
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.CongruenceSubgroups
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.SUnits
import Gln.ForMathlib.NumberTheory.NumberField.Approximation
import Gln.ForMathlib.NumberTheory.NumberField.PrimesAbove
import Gln.ForMathlib.NumberTheory.NumberField.RootsOfUnityValuation

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory GroupIndex
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section
open Polynomial
variable (v : NonzeroPrime K)

lemma card_pow_eq_one_units_quotient_le {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ∃ k₀, ∀ k, k₀ ≤ k → Nat.card {z : (𝓞 K ⧸ v.asIdeal ^ k)ˣ // z ^ n = 1} ≤
      n * Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)}) := by
  obtain ⟨D, hD⟩ := exists_exp_neg_le_valuation_sub_roots (v.valuation K) hn
  set e := multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)}) with he
  refine ⟨n * D + e + 1, fun k hk => ?_⟩
  have hle : v.asIdeal ^ k ≤ v.asIdeal ^ (k - e) := Ideal.pow_le_pow_right (Nat.sub_le k e)
  set f := (Ideal.Quotient.factor hle).toAddMonoidHom
  have hkey : ∀ z : {z : (𝓞 K ⧸ v.asIdeal ^ k)ˣ // z ^ n = 1}, ∃ p : nthRootsFinset n (1 : K),
      ∃ b : 𝓞 K, (b : K) = p ∧ (z.1 : 𝓞 K ⧸ v.asIdeal ^ k) - Ideal.Quotient.mk _ b ∈ f.ker := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z : 𝓞 K ⧸ v.asIdeal ^ k)
    have h1 : v.valuation K ((a : K) ^ n - 1) ≤ WithZero.exp (-(k : ℤ)) := by
      rw [← map_pow, show ((1 : K)) = ((1 : 𝓞 K) : K) by simp, ← map_sub, valuation_coe_le_exp_neg_iff,
        ← Ideal.Quotient.eq, map_pow, ha, ← Units.val_pow_eq_pow_val, hz, map_one, Units.val_one]
    obtain ⟨r, hr, -, hr'⟩ := exists_pow_eq_one_valuation_sub_mul_eq (v.valuation K) hn hζ (a : K) _ hD (h1.trans_lt (by
      rw [← WithZero.exp_nsmul, WithZero.exp_lt_exp, nsmul_eq_mul, mul_neg, ← Nat.cast_mul]
      omega))
    obtain ⟨b, hb⟩ : ∃ b : 𝓞 K, (b : K) = r :=
      ⟨⟨r, IsIntegral.of_pow hn (by rw [hr]; exact isIntegral_one)⟩, rfl⟩
    refine ⟨⟨r, (mem_nthRootsFinset hn 1).2 hr⟩, b, hb, ?_⟩
    rw [AddMonoidHom.mem_ker, ← ha, ← map_sub]
    show Ideal.Quotient.factor hle (Ideal.Quotient.mk _ _) = 0
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, ← valuation_coe_le_exp_neg_iff]
    show v.valuation K ((a : K) - (b : K)) ≤ _
    rw [hb]
    rw [← map_natCast (algebraMap (𝓞 K) K), valuation_coe_eq_exp_neg_multiplicity v (Nat.cast_ne_zero.2 hn.ne'), ← he] at hr'
    have h2 := hr'.trans_le h1
    rw [show (-((k - e : ℕ) : ℤ)) = -(k : ℤ) + (e : ℤ) by omega, WithZero.exp_add]
    rw [← le_mul_inv_iff₀ WithZero.exp_pos, ← WithZero.exp_neg, neg_neg] at h2
    exact h2
  choose p b hb hker using hkey
  refine (Nat.card_le_card_of_injective (fun z => (p z,
    (⟨_, hker z⟩ : f.ker))) ?_).trans ?_
  · intro z z' h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    have : b z = b z' := RingOfIntegers.ext (by rw [hb, hb, h.1])
    rw [this, sub_left_inj] at h
    exact Subtype.ext (Units.ext h.2)
  rw [Nat.card_prod]
  refine Nat.mul_le_mul (by simp [hζ.card_nthRootsFinset]) (le_of_eq ?_)
  have h1 := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_ker, (AddMonoidHom.range_eq_top (f := f)).2 (Ideal.Quotient.factor_surjective hle),
    AddSubgroup.card_top, card_quotient_asIdeal_pow, card_quotient_asIdeal_pow] at h1
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero
    (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))) (k - e))
  rw [h1, ← pow_add]; congr 1; omega

lemma index_nthPowers_sup_congruenceUnitsAt_le {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ∃ k₀, ∀ k, k₀ ≤ k → (nthPowers K n ⊔ congruenceUnitsAt v k).index ≠ 0 ∧ (nthPowers K n ⊔ congruenceUnitsAt v k).index ≤
      n ^ 2 * Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)}) := by
  obtain ⟨k₀, hk₀⟩ := card_pow_eq_one_units_quotient_le v hn hζ
  refine ⟨k₀, fun k hk => ?_⟩
  set H := nthPowers K n ⊔ congruenceUnitsAt v k with hH
  set ψ := unitResidueUnits v k
  set W := ψ.range
  set P := (powMonoidHom n : W →* W).range
  have h1 : P.comap ψ.rangeRestrict ≤ H.subgroupOf (unitsAt v) := by
    rintro x ⟨⟨_, y, rfl⟩, hy⟩
    have hy' : ψ (y⁻¹ ^ n * x) = 1 := by
      rw [map_mul, map_pow, map_inv, inv_pow, inv_mul_eq_one]
      exact congr_arg Subtype.val hy
    have := mem_congruenceUnitsAt_of_unitResidueUnits_eq_one v k _ hy'
    rw [Subgroup.mem_subgroupOf, hH,
      show (x : Kˣ) = (y : Kˣ) ^ n * ((y⁻¹ ^ n * x : unitsAt v) : Kˣ) by simp]
    exact Subgroup.mul_mem_sup ⟨(y : Kˣ), rfl⟩ this
  have h2 : (P.comap ψ.rangeRestrict).index = Nat.card (powMonoidHom n : W →* W).ker := by
    rw [Subgroup.index_comap_of_surjective _ ψ.rangeRestrict_surjective, Subgroup.index_range]
  have h3 : Nat.card (powMonoidHom n : W →* W).ker ≤
      n * Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)}) :=
    (Nat.card_le_card_of_injective
      (fun z : (powMonoidHom n : W →* W).ker =>
        (⟨((z.1 : W) : (𝓞 K ⧸ v.asIdeal ^ k)ˣ), congr_arg Subtype.val (MonoidHom.mem_ker.1 z.2)⟩ :
        {z : (𝓞 K ⧸ v.asIdeal ^ k)ˣ // z ^ n = 1}))
      (fun z z' h => Subtype.ext (Subtype.ext (congr_arg Subtype.val h :)))).trans (hk₀ k hk)
  have h4 : H.relIndex (unitsAt v) ∣ Nat.card (powMonoidHom n : W →* W).ker :=
    h2 ▸ Subgroup.index_dvd_of_le h1
  let l : Kˣ →* Multiplicative (ZMod n) :=
    { toFun := fun x => Multiplicative.ofAdd ((WithZero.log (v.valuation K (x : K)) : ℤ) : ZMod n)
      map_one' := by simp
      map_mul' := fun x y => by
        rw [Units.val_mul, map_mul, WithZero.log_mul (by simp) (by simp), Int.cast_add, ofAdd_add] }
  have h5 : l.ker ≤ H ⊔ unitsAt v := by
    intro x hx
    have hx' : ((WithZero.log (v.valuation K (x : K)) : ℤ) : ZMod n) = 0 :=
      Multiplicative.ofAdd.injective (MonoidHom.mem_ker.1 hx)
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 hx'
    obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer K
    have hp0 : p ≠ 0 := by rintro rfl; rw [map_zero] at hp; exact WithZero.exp_ne_zero hp.symm
    set P' := Units.mk0 p hp0 ^ (-t)
    rw [show x = P' ^ n * (P'⁻¹ ^ n * x) by simp]
    refine mul_mem ((le_sup_left : H ≤ _) ((le_sup_left : nthPowers K n ≤ _) ⟨P', rfl⟩))
      ((le_sup_right : unitsAt v ≤ _) (mem_unitsAt.2 ?_))
    simp only [P', Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
      Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, map_inv₀, map_zpow₀, hp]
    rw [← WithZero.exp_log (by simp : v.valuation K (x : K) ≠ 0), ht, ← WithZero.exp_zsmul,
      ← WithZero.exp_neg, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero]
    congr 1; simp
  have : NeZero n := ⟨hn.ne'⟩
  have h6 : l.ker.index ≠ 0 ∧ l.ker.index ≤ n := by
    rw [Subgroup.index_ker]
    exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq
      (Nat.card_zmod n)⟩
  have h7 := Subgroup.index_dvd_of_le h5
  rw [← Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ unitsAt v), sup_comm H (unitsAt v),
    Subgroup.relIndex_sup_right]
  rw [sup_comm H (unitsAt v)] at h7
  refine ⟨mul_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' h4)
    (ne_zero_of_dvd_ne_zero h6.1 h7), ?_⟩
  rw [sq, mul_assoc, mul_comm n]
  exact Nat.mul_le_mul ((Nat.le_of_dvd Nat.card_pos h4).trans h3)
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero h6.1) h7).trans h6.2)

end

theorem index_nthPowers_sup_congruence_le (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (T : Finset (NonzeroPrime K)) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → (nthPowers K n ⊔ congruenceClosure T k).index ≠ 0 ∧
      (nthPowers K n ⊔ congruenceClosure T k).index ≤
        ∏ v ∈ T, n ^ 2 * Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)}) := by
  choose k₁ hk₁ using fun v : NonzeroPrime K => index_nthPowers_sup_congruenceUnitsAt_le v hn hζ
  refine ⟨T.sup k₁ + 1, fun k hk => ?_⟩
  set H := nthPowers K n ⊔ congruenceClosure T k
  have hloc : ∀ v : T, k₁ v ≤ k := fun v => by
    have := Finset.le_sup (f := k₁) v.2; omega
  have hle : (⨅ v : T, (nthPowers K n ⊔ congruenceUnitsAt (v : NonzeroPrime K) k)) ≤ H := by
    intro x hx
    rw [Subgroup.mem_iInf] at hx
    have h1 : ∀ v : T, ∃ y : Kˣ, x / y ^ n ∈ congruenceUnitsAt (v : NonzeroPrime K) k := fun v => by
      obtain ⟨_, ⟨y, rfl⟩, c, hc, rfl⟩ := Subgroup.mem_sup.1 (hx v)
      exact ⟨y, by simpa using hc⟩
    choose y hy using h1
    obtain ⟨D, hD⟩ := exists_forall_exp_neg_le Finset.univ (fun v : T => (v : NonzeroPrime K).valuation K (y v : K))
    obtain ⟨a, ha0, ha, -⟩ := exists_valuation_sub_le_and_signs T (fun v => if h : v ∈ T then (y ⟨v, h⟩ : K) else 0) (k + D)
      (fun _ => true)
    have ha' : ∀ v : T, Units.mk0 a ha0 / y v ∈ congruenceUnitsAt (v : NonzeroPrime K) k := fun v => by
      have h := ha v v.2
      rw [dif_pos v.2, Nat.cast_add, neg_add, WithZero.exp_add] at h
      rw [mem_congruenceUnitsAt (by omega), Units.val_div_eq_div_val, Units.val_mk0,
        show a / (y v : K) - 1 = (a - y v) / (y v : K) by rw [sub_div, div_self (y v).ne_zero],
        map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simp))]
      exact h.trans (mul_le_mul_right (hD v (Finset.mem_univ _) (by simp)) _)
    rw [show x = Units.mk0 a ha0 ^ n * (x / Units.mk0 a ha0 ^ n) by simp]
    refine Subgroup.mul_mem_sup ⟨_, rfl⟩ (Subgroup.subset_closure fun v hv => ?_)
    refine ((mem_congruenceUnitsAt (by omega)).1 ?_)
    have h := div_mem (hy ⟨v, hv⟩) (pow_mem (ha' ⟨v, hv⟩) n)
    rwa [div_pow, div_div_div_cancel_right] at h
  have hne : (⨅ v : T, (nthPowers K n ⊔ congruenceUnitsAt (v : NonzeroPrime K) k)).index ≠ 0 :=
    Subgroup.index_iInf_ne_zero fun v => (hk₁ v k (hloc v)).1
  have hdvd := Subgroup.index_dvd_of_le hle
  refine ⟨ne_zero_of_dvd_ne_zero hne hdvd, ?_⟩
  refine (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd).trans ((Subgroup.index_iInf_le _).trans ?_)
  rw [← Finset.prod_coe_sort T]
  exact Finset.prod_le_prod' fun v _ => (hk₁ v k (hloc v)).2

set_option maxSynthPendingDepth 3 in
lemma powIndex_units_ringOfIntegers {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    powIndex (𝓞 K)ˣ n = n * n ^ Units.rank K := by
  let b := Units.basisModTorsion K
  let g : (𝓞 K)ˣ →* Multiplicative (Fin (Units.rank K) → ℤ) :=
    (AddMonoidHom.toMultiplicativeRight b.equivFun.toLinearMap.toAddMonoidHom).comp
      (QuotientGroup.mk' (Units.torsion K))
  have hg : Function.Surjective g := fun z => by
    obtain ⟨y, hy⟩ := b.equivFun.surjective z.toAdd
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (Units.torsion K) y.toMul
    refine ⟨u, ?_⟩
    show Multiplicative.ofAdd (b.equivFun (Additive.ofMul (QuotientGroup.mk' _ u))) = z
    rw [hu]; simp [hy]
  have hk : g.ker = Units.torsion K := by
    ext u
    rw [MonoidHom.mem_ker]
    show Multiplicative.ofAdd (b.equivFun (Additive.ofMul (QuotientGroup.mk' _ u))) = 1 ↔ _
    simp [QuotientGroup.eq_one_iff]
  rw [powIndex_eq_ker_mul_pow g (by rw [MonoidHom.range_eq_top.2 hg]; simp) hn, Fintype.card_fin, hk]
  congr 1
  have : NeZero n := ⟨hn.ne'⟩
  rw [powIndex, Subgroup.index_range]
  refine Eq.trans (Nat.card_eq_of_bijective
    (fun z : (powMonoidHom n : Units.torsion K →* _).ker =>
      (⟨Units.map (algebraMap (𝓞 K) K) (z.1 : (𝓞 K)ˣ), by
        rw [mem_rootsOfUnity, ← map_pow, ← Subgroup.coe_pow, show z.1 ^ n = 1 from z.2]; simp⟩ :
        rootsOfUnity n K)) ⟨?_, ?_⟩) hζ.card_rootsOfUnity
  · intro z z' h
    refine Subtype.ext (Subtype.ext (Units.coe_injective K ?_))
    exact congr_arg (fun r : rootsOfUnity n K => ((r : Kˣ) : K)) h
  · rintro ⟨u, hu⟩
    rw [mem_rootsOfUnity] at hu
    have hi : IsIntegral ℤ (u : K) := IsIntegral.of_pow hn (by
      rw [← Units.val_pow_eq_pow_val, hu]; exact isIntegral_one)
    obtain ⟨a, ha⟩ : ∃ a : 𝓞 K, (a : K) = u := ⟨⟨u, hi⟩, rfl⟩
    have hp : a ^ n = 1 := RingOfIntegers.ext (by
      show (a : K) ^ n = 1
      rw [ha]; exact congr_arg Units.val hu)
    have ht : (Units.ofPowEqOne _ n hp hn.ne') ∈ Units.torsion K := by
      rw [Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
      exact ⟨n, hn, Units.pow_ofPowEqOne hp hn.ne'⟩
    exact ⟨⟨⟨_, ht⟩, MonoidHom.mem_ker.2 (Subtype.ext (Units.pow_ofPowEqOne hp hn.ne'))⟩,
      Subtype.ext (Units.ext ha)⟩

lemma relIndex_nthPowers_sUnits [IsTotallyComplex K] {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    (nthPowers K n).relIndex (sUnits m) =
      n ^ (Nat.card {v : NonzeroPrime K // v.asIdeal ∣ m} + InfinitePlace.nrComplexPlaces K) := by
  let S := {v : NonzeroPrime K // v.asIdeal ∣ m}
  have : Finite S := (Ideal.finite_factors hm).to_subtype
  have : Fintype S := Fintype.ofFinite S
  have h1 : (nthPowers K n).subgroupOf (sUnits m) = (powMonoidHom n : sUnits m →* sUnits m).range := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hy' : y ^ n = x := hy
      refine ⟨⟨y, (mem_sUnits m y).2 fun v hv => ?_⟩, Subtype.ext hy'⟩
      have h : v.valuation K (y : K) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hy']; exact (mem_sUnits m _).1 x.2 v hv
      exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 h
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  rw [Subgroup.relIndex, h1, ← powIndex]
  let f : sUnits m →* Multiplicative (S → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd fun v => WithZero.log (v.1.valuation K ((x : Kˣ) : K))
      map_one' := Multiplicative.toAdd.injective (funext fun v => by simp)
      map_mul' := fun x y => Multiplicative.toAdd.injective (funext fun v => by
        simp [WithZero.log_mul]) }
  have hrange : f.range.index ≠ 0 := by
    choose h a hh ha ha' using fun v : S => exists_log_valuation_eq_neg_classNumber v.1
    let α : S → sUnits m := fun v => ⟨a v, (mem_sUnits m _).2 fun u hu =>
      (ha' v u (fun e => hu (e ▸ v.2))).2⟩
    have hle : (powMonoidHom (classNumber K) : Multiplicative (S → ℤ) →* _).range ≤ f.range := by
      rintro _ ⟨z, rfl⟩
      refine ⟨∏ v, α v ^ (-z.toAdd v), Multiplicative.toAdd.injective (funext fun u => ?_)⟩
      rw [map_prod, toAdd_prod, Finset.sum_apply, Finset.sum_eq_single u]
      · rw [map_zpow, toAdd_zpow, Pi.smul_apply]
        show -z.toAdd u • WithZero.log (u.1.valuation K (a u : K)) = _
        rw [ha u, hh u]; simp [mul_comm]
      · intro v _ hv
        rw [map_zpow, toAdd_zpow, Pi.smul_apply]
        show -z.toAdd v • WithZero.log (u.1.valuation K (a v : K)) = 0
        rw [(ha' v u.1 (fun e => hv (Subtype.ext e.symm))).2]; simp
      · simp
    refine ne_zero_of_dvd_ne_zero ?_ (Subgroup.index_dvd_of_le hle)
    rw [← powIndex, powIndex_pi_int]
    exact pow_ne_zero _ (classNumber_ne_zero K)
  let ι : (𝓞 K)ˣ →* sUnits m := (unitsAlgebraMap (𝓞 K) K).codRestrict _
    fun u => (mem_sUnits m _).2 fun v _ => valuation_unitsAlgebraMap u v
  have hι : Function.Injective ι := fun u u' h =>
    Units.coe_injective K (congr_arg (fun x : sUnits m => ((x : Kˣ) : K)) h)
  have hk : ι.range = f.ker := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      refine MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective (funext fun v => ?_))
      exact congrArg WithZero.log (valuation_unitsAlgebraMap u v.1)
    · intro hx
      have hv : ∀ v : NonzeroPrime K, v.valuation K ((x : Kˣ) : K) = 1 := fun v => by
        by_cases h : v.asIdeal ∣ m
        · rw [← WithZero.exp_log (by simp : v.valuation K ((x : Kˣ) : K) ≠ 0), show
            WithZero.log (v.valuation K ((x : Kˣ) : K)) = 0 from
              congr_fun (congr_arg Multiplicative.toAdd (MonoidHom.mem_ker.1 hx)) ⟨v, h⟩,
            WithZero.exp_zero]
        · exact (mem_sUnits m _).1 x.2 v h
      obtain ⟨u, hu⟩ := exists_unit_coe_eq_of_valuation_eq_one x.1 hv
      exact ⟨u, Subtype.ext (Units.ext hu)⟩
  rw [powIndex_eq_ker_mul_pow f hrange hn, ← powIndex_congr ((MonoidHom.ofInjective hι).trans (MulEquiv.subgroupCongr hk)),
    powIndex_units_ringOfIntegers hn hζ,
    show Fintype.card S = Nat.card {v : NonzeroPrime K // v.asIdeal ∣ m} from Nat.card_eq_fintype_card.symm,
    Units.rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
    zero_add, ← pow_succ', ← pow_add]
  congr 1
  have h0 : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
    zero_add] at h0
  omega

end ClassFieldTheory
