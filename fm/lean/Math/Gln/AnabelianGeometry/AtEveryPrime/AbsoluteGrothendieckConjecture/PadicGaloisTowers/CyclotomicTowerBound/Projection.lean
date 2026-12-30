import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Projection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.PadicNormLemmas

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Finset
variable {p : ℕ} [hp : Fact (Nat.Prime p)] {ζ : ℕ → ℂ_[p]}

theorem norm_le_of_no_constant_term_atEveryPrime (hp2 : 2 ≤ p) (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j))
    (hc : ∀ j, ζ (j + 1) ^ p = ζ j) (hT : isCyclotomicPowerBasisTower p ζ) {n i m : ℕ} (hn2 : 2 ≤ n) (hni : n ≤ i)
    (him : i + 1 ≤ m) (γ : padicInertiaSubgroup p) (hγ : ‖(inertiaCyclotomicChar p γ : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(n : ℤ)))
    {x : ℂ_[p]} (hx : x ∈ completedMaxUnramifiedAdjoin p (ζ (i + 1))) (hxV : hasNoConstantTerm ζ i m x) :
    ‖x‖ ≤ (p : ℝ) ^ 2 * ‖twistedPowerOperator γ 1 x - x‖ := by
  have hn := one_le_two.trans hn2
  have hi : 1 ≤ i := hn.trans hni
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hq0 : 0 < (p : ℝ)⁻¹ := by positivity
  have hV1 : hasNoConstantTerm ζ i (i + 1) x := by
    obtain ⟨r, hr, -, hxr⟩ := exists_hasNoConstantTerm_sub_norm_le hT hi (by omega) hx
    have hr0 : r = 0 := by
      apply hasNoConstantTerm_unique hT hi (by omega : i ≤ m) hr
      have := hasNoConstantTerm_sub hxV (hasNoConstantTerm_up hc him hxr)
      rwa [sub_sub_cancel] at this
    rwa [hr0, sub_zero] at hxr
  obtain ⟨a, ha, ha0, hxa⟩ := hV1
  rw [Nat.add_sub_cancel_left, pow_one] at hxa
  set N := p ^ (i - n) with hN
  have hχ' : ‖(inertiaCyclotomicChar p (γ ^ N) : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(i : ℤ)) := by
    rw [inertiaCyclotomicChar_pow, AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.lifting_the_exponent_norm_pow_prime_pow_sub_one_atEveryPrime hp2 hn2 hγ, Nat.add_sub_cancel' hni]
  have hfixi : (γ ^ N) • ζ i = ζ i := by
    rw [inertiaCyclotomicChar_cyc i (ζ i) (hζ i).pow_eq_one, toZMod_one hχ'.le, zmod_prime_pow_val_one hi, pow_one]
  have hfix : ∀ y ∈ completedMaxUnramifiedAdjoin p (ζ i), (γ ^ N) • y = y := fun y hy => smul_eq_self_of_mem_adjoinUnramifiedClosure (γ ^ N) hfixi hy
  set η := (γ ^ N) • ζ (i + 1) * (ζ (i + 1))⁻¹ with hηdef
  have hη : (γ ^ N) • ζ (i + 1) = η * ζ (i + 1) := by
    rw [hηdef, mul_assoc, inv_mul_cancel₀ (primitiveRoot_tower_ne_zero hζ _), mul_one]
  have hηp : η ^ p = 1 := by
    rw [hηdef, mul_pow, ← inertia_smul_pow, hc, hfixi, inv_pow, hc, mul_inv_cancel₀ (primitiveRoot_tower_ne_zero hζ _)]
  have hη1 : η ≠ 1 := by
    intro h1
    rw [h1, one_mul, inertiaCyclotomicChar_cyc (i + 1) (ζ (i + 1)) (hζ (i + 1)).pow_eq_one] at hη
    have : NeZero (p ^ (i + 1)) := ⟨(pow_pos hp.out.pos _).ne'⟩
    have hlt := ZMod.val_lt (PadicInt.toZModPow (i + 1) (inertiaCyclotomicChar p (γ ^ N) : ℤ_[p]))
    have h2 : (PadicInt.toZModPow (i + 1) (inertiaCyclotomicChar p (γ ^ N) : ℤ_[p])).val = 1 := by
      apply (hζ (i + 1)).pow_inj hlt (Nat.one_lt_pow (by omega) hp.out.one_lt)
      rw [pow_one]; exact hη
    have h3 : PadicInt.toZModPow (i + 1) (inertiaCyclotomicChar p (γ ^ N) : ℤ_[p]) = 1 := by
      apply ZMod.val_injective
      rw [h2, zmod_prime_pow_val_one (by omega)]
    have h4 := of_toZMod_one h3
    rw [hχ'] at h4
    have h5 : (p : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) < (p : ℝ) ^ (-(i : ℤ)) :=
      zpow_lt_zpow_right₀ hp1 (by push_cast; omega)
    linarith
  have hηprim : IsPrimitiveRoot η p := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hηp hη1)
  have hηK : η ∈ completedMaxUnramifiedAdjoin p (ζ i) := by
    have : NeZero (p ^ 1) := ⟨(pow_pos hp.out.pos _).ne'⟩
    obtain ⟨e, -, he⟩ := (hζ 1).eq_pow_of_pow_eq_one (by rw [pow_one]; exact hηp)
    rw [← he]
    exact completedMaxUnramifiedAdjoin_mono hc hi (pow_mem (self_mem_adjoinUnramifiedClosure _) _)
  set cN := cyclotomicCharacterValue γ ^ N with hcN
  have hcNK : cN ∈ completedMaxUnramifiedAdjoin p (ζ i) := pow_mem (algebraMap_mem_adjoinUnramifiedClosure _ _) _
  have hcN1 : ‖cN - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
    have e : cN - 1 = algebraMap ℚ_[p] ℂ_[p] (((inertiaCyclotomicChar p (γ ^ N) : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) := by
      rw [hcN, cyclotomicCharacterValue, inertiaCyclotomicChar_pow, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_one, map_sub,
        map_pow, map_one]
    rw [e, padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt, hχ']
    exact AbsoluteGrothendieck.Q2.prime_zpow_neg_le_inv_prime_sq (by omega)
  set z := twistedPowerOperator γ N x - x with hz
  have hzsum : z = ∑ k ∈ range p, ((cN * η ^ k - 1) * a k) * ζ (i + 1) ^ k := by
    rw [hz, twistedPowerOperator, hxa]
    have hs : (γ ^ N) • ∑ k ∈ range p, a k * ζ (i + 1) ^ k =
        ∑ k ∈ range p, (γ ^ N) • (a k * ζ (i + 1) ^ k) :=
      Finset.smul_sum (r := ((γ ^ N : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    rw [hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [padicInertiaSubgroup_smul_mul₂, inertia_smul_pow, hfix _ (ha k), hη, ← hcN]
    ring
  have hzK : z ∈ completedMaxUnramifiedAdjoin p (ζ (i + 1)) := sub_mem (twistedPowerOperator_mem hζ γ N _ hx) hx
  have hzn : ‖z‖ ≤ ‖twistedPowerOperator γ 1 x - x‖ := norm_twistedPowerOperator_sub_le γ N x
  obtain ⟨b, hb, hzb, hbn⟩ := exists_eq_sum_mul_pow_norm_coeff_le hT hi (by omega : i ≤ i + 1) hzK
  rw [Nat.add_sub_cancel_left, pow_one] at hzb
  have hba : ∀ k < p, b k = (cN * η ^ k - 1) * a k := by
    intro k hk
    have key := coeff_eq_zero_of_sum_mul_pow_eq_zero hT hi (by omega : i ≤ i + 1) (fun k => b k - (cN * η ^ k - 1) * a k)
      (fun k => sub_mem (hb k) (mul_mem (sub_mem (mul_mem hcNK (pow_mem hηK _)) (one_mem _)) (ha k)))
      (by
        rw [Nat.add_sub_cancel_left, pow_one]
        show ∑ k ∈ range p, (b k - (cN * η ^ k - 1) * a k) * ζ (i + 1) ^ k = 0
        rw [Finset.sum_congr rfl (fun k _ => sub_mul (b k) ((cN * η ^ k - 1) * a k) (ζ (i + 1) ^ k)),
          Finset.sum_sub_distrib, ← hzb, ← hzsum, sub_self]) k (by rwa [Nat.add_sub_cancel_left, pow_one])
    exact sub_eq_zero.1 key
  have hak : ∀ k ∈ range p, ‖a k * ζ (i + 1) ^ k‖ ≤ (p : ℝ) ^ 2 * ‖twistedPowerOperator γ 1 x - x‖ := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [norm_mul, norm_pow, norm_rootOfUnity_eq_one (pow_pos hp.out.pos _) (hζ (i + 1)).pow_eq_one, one_pow,
      mul_one]
    by_cases hk0 : k = 0
    · rw [hk0, ha0, norm_zero]; positivity
    have hcop : k.Coprime p :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2
        fun h => hk0 (Nat.eq_zero_of_dvd_of_lt h hk))
    have hprim := inv_prime_le_norm_primitiveRoot_sub_one_atEveryPrime hp2 (hηprim.pow_of_coprime k hcop)
    have hη1' : ‖η ^ k‖ = 1 := norm_rootOfUnity_eq_one hp.out.pos (by rw [← pow_mul, mul_comm, pow_mul, hηp, one_pow])
    have hlow : (p : ℝ)⁻¹ ≤ ‖cN * η ^ k - 1‖ := by
      have e : η ^ k - 1 = (cN * η ^ k - 1) - η ^ k * (cN - 1) := by ring
      have h1 : ‖η ^ k - 1‖ ≤ max ‖cN * η ^ k - 1‖ ‖η ^ k * (cN - 1)‖ := by
        rw [e, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
        rw [norm_neg]
      rw [norm_mul, hη1', one_mul] at h1
      rcases le_max_iff.1 h1 with h | h
      · exact hprim.trans h
      · linarith [AbsoluteGrothendieck.Q2.inv_prime_sq_lt_inv_prime (p := p)]
    have hbk := hbn k
    rw [hba k hk, norm_mul] at hbk
    have hz' : ‖z‖ ≤ ‖twistedPowerOperator γ 1 x - x‖ := hzn
    have ha_nn := norm_nonneg (a k)
    have h6 : ‖a k‖ * (p : ℝ)⁻¹ ≤ (p : ℝ) * ‖twistedPowerOperator γ 1 x - x‖ := by
      calc ‖a k‖ * (p : ℝ)⁻¹ ≤ ‖cN * η ^ k - 1‖ * ‖a k‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hlow ha_nn
        _ ≤ (p : ℝ) * ‖z‖ := hbk
        _ ≤ (p : ℝ) * ‖twistedPowerOperator γ 1 x - x‖ := by gcongr
    have hp0 : (0 : ℝ) < p := by positivity
    calc ‖a k‖ = (‖a k‖ * (p : ℝ)⁻¹) * p := by field_simp
      _ ≤ ((p : ℝ) * ‖twistedPowerOperator γ 1 x - x‖) * p := by gcongr
      _ = (p : ℝ) ^ 2 * ‖twistedPowerOperator γ 1 x - x‖ := by ring
  conv_lhs => rw [hxa]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hak

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
