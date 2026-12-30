import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

noncomputable section

open Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

namespace AbsoluteGrothendieck.SenDataFromTilt.Inst

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem padic_pow_prime_ne_prime (b : ℚ_[p]) : b ^ p ≠ (p : ℚ_[p]) := by
  intro h
  have hpp := hp.out
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hpp.ne_zero] at h
    exact hp0 h.symm
  have h1 := congrArg norm h
  rw [norm_pow, Padic.norm_eq_zpow_neg_valuation hb, Padic.norm_p, ← zpow_natCast, ← zpow_mul,
    ← zpow_neg_one] at h1
  have h2 := zpow_right_injective₀ (by exact_mod_cast hpp.pos : (0 : ℝ) < p)
    (by exact_mod_cast hpp.one_lt.ne' : (p : ℝ) ≠ 1) h1
  have h2' : -b.valuation * (p : ℤ) = -1 := h2
  have h3 : b.valuation * (p : ℤ) = 1 := by linarith [h2']
  have h4 : (p : ℤ) ∣ 1 := ⟨b.valuation, by rw [mul_comm]; exact h3.symm⟩
  have h5 := Int.eq_one_of_dvd_one (by positivity) h4
  have : p = 1 := by exact_mod_cast h5
  exact hpp.one_lt.ne' this

theorem padic_eq_one_of_pow_prime_eq_one (hp3 : 3 ≤ p) (q : ℚ_[p]) (hq : q ^ p = 1) : q = 1 := by
  have hpp := hp.out
  have hn : ‖q‖ = 1 := by
    have h1 : ‖q‖ ^ p = 1 := by rw [← norm_pow, hq, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpp.ne_zero).1 h1
  set x : ℤ_[p] := ⟨q, hn.le⟩ with hxdef
  have hx : x ^ p = 1 := by
    apply Subtype.ext
    show ((x ^ p : ℤ_[p]) : ℚ_[p]) = ((1 : ℤ_[p]) : ℚ_[p])
    rw [PadicInt.coe_pow, PadicInt.coe_one]
    exact hq
  suffices hx1 : x = 1 by
    have := congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) hx1
    simpa [x] using this
  by_contra hne
  have hg : ∑ i ∈ Finset.range p, x ^ i = 0 := by
    have := mul_geom_sum x p
    rw [hx, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have h1 : PadicInt.toZMod x = 1 := by
    have := congrArg PadicInt.toZMod hx
    rwa [map_pow, map_one, ZMod.pow_card] at this
  have hm : x - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨t, ht⟩ := hm
  set f := PadicInt.toZModPow (p := p) 2 with hf
  set w : ZMod (p ^ 2) := (p : ZMod (p ^ 2)) * f t with hw
  have hpp0 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  have hpw : (p : ZMod (p ^ 2)) * w = 0 := by
    rw [hw, ← mul_assoc, hpp0, zero_mul]
  have hw2 : w * w = 0 := by
    rw [hw, mul_mul_mul_comm, hpp0, zero_mul]
  have hfx : f x = 1 + w := by
    have e : x = 1 + (p : ℤ_[p]) * t := by rw [← ht]; ring
    rw [e, map_add, map_one, map_mul, map_natCast]
  have hpow : ∀ k : ℕ, (1 + w) ^ k = 1 + (k : ZMod (p ^ 2)) * w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (1 + w) k, ih]
      push_cast
      linear_combination (k : ZMod (p ^ 2)) * hw2
  have hs := congrArg f hg
  rw [map_sum, map_zero] at hs
  simp_rw [map_pow, hfx, hpow] at hs
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Nat.cast_sum] at hs
  have hodd : Odd p := hpp.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hodd
  have hsum : ∑ i ∈ Finset.range p, i = p * m := by
    have := Finset.sum_range_id_mul_two p
    rw [hm] at this ⊢
    have h2 : (2 * m + 1) * (2 * m + 1 - 1) = (2 * m + 1) * m * 2 := by
      rw [Nat.add_sub_cancel]; ring
    rw [h2] at this
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
  rw [hsum, Nat.cast_mul, mul_comm (p : ZMod (p ^ 2)), mul_assoc, hpw, mul_zero, add_zero] at hs
  rw [ZMod.natCast_eq_zero_iff] at hs
  have := Nat.le_of_dvd hpp.pos hs
  nlinarith

theorem padic_irreducible_X_pow_prime_sub_C : Irreducible (X ^ p - C (p : ℚ_[p])) :=
  X_pow_sub_C_irreducible_of_prime hp.out padic_pow_prime_ne_prime

theorem padicAbsGaloisGroup_comm_of_pow_eq_one (σ τ : padicAbsGaloisGroup p) (b : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (hb : b ^ m = 1) : σ (τ b) = τ (σ b) := by
  have hpos : 0 < orderOf b := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hb⟩)
  have : NeZero (orderOf b) := ⟨hpos.ne'⟩
  have hprim := IsPrimitiveRoot.orderOf b
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (ξ := σ b)
    (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one (ξ := τ b)
    (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  rw [← hi, ← hj, map_pow, map_pow, ← hi, ← hj, ← pow_mul, ← pow_mul, mul_comm]

theorem apply_eq_of_mem_adjoin_of_fixes (σ : padicAbsGaloisGroup p) (s : Set (PadicAlgCl p)) (hs : ∀ b ∈ s, σ b = b) :
    ∀ x ∈ IntermediateField.adjoin ℚ_[p] s, σ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

def rootsOfUnityAlgCl : Set (PadicAlgCl p) := {b | ∃ m : ℕ, 0 < m ∧ b ^ m = 1}

theorem move_bar (hp3 : 3 ≤ p) (a : PadicAlgCl p) (ha : a ^ p = (p : PadicAlgCl p)) :
    ∃ σ : padicAbsGaloisGroup p, (∀ b ∈ rootsOfUnityAlgCl, σ b = b) ∧ σ a ≠ a := by
  have hpp := hp.out
  by_contra hcon
  push Not at hcon
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hpp.ne_zero] at ha
    exact (Nat.cast_ne_zero.2 hpp.ne_zero) ha.symm
  have : HasEnoughRootsOfUnity (PadicAlgCl p) (p ^ 1) := hasEnoughRootsOfUnity_padicAlgCl_prime_pow 1
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ 1)
  rw [pow_one] at hζ
  have hmon : (X ^ p - C (p : ℚ_[p])).Monic := monic_X_pow_sub_C _ hpp.ne_zero
  have hroot : ∀ y : PadicAlgCl p, y ^ p = (p : PadicAlgCl p) →
      minpoly ℚ_[p] y = X ^ p - C (p : ℚ_[p]) := by
    intro y hy
    refine (minpoly.eq_of_irreducible_of_monic padic_irreducible_X_pow_prime_sub_C ?_ hmon).symm
    rw [map_sub, map_pow, aeval_X, aeval_C, map_natCast, hy, sub_self]
  have haz : (a * ζ) ^ p = (p : PadicAlgCl p) := by rw [mul_pow, hζ.pow_eq_one, mul_one, ha]
  have hmin : minpoly ℚ_[p] (a * ζ) = minpoly ℚ_[p] a := by rw [hroot _ haz, hroot _ ha]
  obtain ⟨σ0, hσ0⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ_[p]) (PadicAlgCl p)).1 hmin
  have hσ0' : σ0 a = a * ζ := hσ0
  have hfixζ : ∀ τ : padicAbsGaloisGroup p, τ a = a → τ ζ = ζ := by
    intro τ hτ
    have hρ : ∀ b ∈ rootsOfUnityAlgCl, ((τ * σ0)⁻¹ * (σ0 * τ)) b = b := by
      rintro b ⟨m, hm, hb⟩
      have hc : (σ0 * τ) b = (τ * σ0) b := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, padicAbsGaloisGroup_comm_of_pow_eq_one σ0 τ b m hm hb]
      rw [AlgEquiv.mul_apply, hc, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have h1 := hcon _ hρ
    have h2 := congrArg (τ * σ0) h1
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτ,
      hσ0', map_mul, hτ] at h2
    exact (mul_left_cancel₀ ha0 h2).symm
  have hmem : ζ ∈ IntermediateField.adjoin ℚ_[p] {a} := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ_[p] {a}),
      IntermediateField.mem_fixedField_iff]
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    exact hfixζ τ (hτ a (IntermediateField.mem_adjoin_simple_self ℚ_[p] a))
  have hai : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  have := IntermediateField.adjoin.finiteDimensional hai
  have hfr : Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {a}) = p := by
    rw [IntermediateField.adjoin.finrank hai, hroot a ha, natDegree_X_pow_sub_C]
  set ζ' : IntermediateField.adjoin ℚ_[p] {a} := ⟨ζ, hmem⟩
  have hdvd := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ')
  rw [hfr, IntermediateField.minpoly_eq ζ'] at hdvd
  change (minpoly ℚ_[p] ζ).natDegree ∣ p at hdvd
  have hcyc : minpoly ℚ_[p] ζ ∣ cyclotomic p ℚ_[p] := by
    apply minpoly.dvd
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hζ.isRoot_cyclotomic hpp.pos)
  have hle := natDegree_le_of_dvd hcyc (cyclotomic_ne_zero p ℚ_[p])
  rw [natDegree_cyclotomic, Nat.totient_prime hpp] at hle
  have hd1 : (minpoly ℚ_[p] ζ).natDegree = 1 := by
    rcases (Nat.dvd_prime hpp).1 hdvd with h | h
    · exact h
    · omega
  obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.1 hd1
  have hqp : q ^ p = 1 := by
    apply (algebraMap ℚ_[p] (PadicAlgCl p)).injective
    rw [map_pow, hq, hζ.pow_eq_one, map_one]
  have hq1 := padic_eq_one_of_pow_prime_eq_one hp3 q hqp
  rw [hq1, map_one] at hq
  exact hζ.ne_one hpp.one_lt hq.symm

theorem padicCyclotomicChar_eq_one_of_fixes_rootsOfUnity (σ : padicAbsGaloisGroup p) (hσ : ∀ b ∈ rootsOfUnityAlgCl, σ b = b) : padicCyclotomicChar σ = 1 := by
  apply Units.ext
  rw [Units.val_one]
  apply PadicInt.ext_of_toZModPow.1
  intro n
  have : HasEnoughRootsOfUnity (PadicAlgCl p) (p ^ n) := hasEnoughRootsOfUnity_padicAlgCl_prime_pow n
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  have : NeZero (p ^ n) := ⟨hpos.ne'⟩
  obtain ⟨b, hb⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ n)
  have h1 := padicCyclotomicChar_bar n b hb.pow_eq_one σ
  rw [hσ b ⟨p ^ n, hpos, hb.pow_eq_one⟩] at h1
  have h2 : b ^ (PadicInt.toZModPow n (padicCyclotomicChar σ : ℤ_[p])).val = b ^ 1 := by
    rw [pow_one]; exact h1.symm
  have hfin : IsOfFinOrder b := isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n, hpos, hb.pow_eq_one⟩
  rw [hfin.pow_eq_pow_iff_modEq, ← hb.eq_orderOf] at h2
  have h3 := (ZMod.natCast_eq_natCast_iff _ 1 (p ^ n)).2 h2
  rw [ZMod.natCast_zmod_val, Nat.cast_one] at h3
  rw [h3, map_one]

theorem mem_padicInertiaSubgroup_of_fixes_rootsOfUnity (σ : padicAbsGaloisGroup p) (hσ : ∀ b ∈ rootsOfUnityAlgCl, σ b = b) : σ ∈ padicInertiaSubgroup p := by
  rw [padicInertiaSubgroup, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  refine apply_eq_of_mem_adjoin_of_fixes σ (padicPrimeToPRootsOfUnity p) (fun b hb => hσ b ?_) x hx
  obtain ⟨m, hm, -, hbm⟩ := hb
  exact ⟨m, hm, hbm⟩

theorem exists_cyclotomicChar_eq_one_and_smul_root_ne (hp3 : 3 ≤ p) (π : ℂ_[p]) (hπ : π ^ p = p) :
    ∃ σ : padicInertiaSubgroup p, inertiaCyclotomicChar p σ = 1 ∧ σ • π ≠ π := by
  have hpos := hp.out.pos
  have hint : IsIntegral (PadicAlgCl p) π := by
    refine IsIntegral.of_pow hpos ?_
    rw [hπ, ← map_natCast (algebraMap (PadicAlgCl p) ℂ_[p])]
    exact isIntegral_algebraMap
  obtain ⟨a, rfl⟩ := exists_padicAlgCl_coe_eq_of_isIntegral π hint
  have ha : a ^ p = (p : PadicAlgCl p) := by
    apply UniformSpace.Completion.coe_injective
    rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, hπ, PadicComplex.coe_eq, map_natCast]
  obtain ⟨σ, hσ, hσa⟩ := move_bar hp3 a ha
  refine ⟨⟨σ, mem_padicInertiaSubgroup_of_fixes_rootsOfUnity σ hσ⟩, padicCyclotomicChar_eq_one_of_fixes_rootsOfUnity σ hσ, ?_⟩
  intro h
  apply hσa
  have h' : (σ : padicAbsGaloisGroup p) • (a : ℂ_[p]) = (a : ℂ_[p]) := h
  rw [padicAbsGalois_smul_coe] at h'
  exact UniformSpace.Completion.coe_injective _ h'

end AbsoluteGrothendieck.SenDataFromTilt.Inst
