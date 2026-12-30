import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFamily
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.BrauerHassePrinciple
set_option autoImplicit false
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
noncomputable section
namespace ArtinGaloisProofs.KummerLocalPowers

variable {O : ValuationSubring Qb}

theorem v_pow_one {z : Qb} {l : ℕ} (hl : 0 < l) (h : z ^ l = 1) : O.valuation z = 1 :=
  (pow_eq_one_iff.1 (by rw [← map_pow, h, map_one])).resolve_right hl.ne'

theorem root_near {l : ℕ} (hl : 0 < l) {ζ : Qb} (hζ : IsPrimitiveRoot ζ l) {u : Qb}
    (hu : O.valuation (u - 1) < O.valuation (l : Qb) ^ l) :
    ∃ y : Qb, y ^ l = u ∧ O.valuation (y - 1) < O.valuation (l : Qb) := by
  obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq u hl
  have hprod : u - 1 = ∏ z ∈ Polynomial.nthRootsFinset l (1 : Qb), (y0 - z) := by
    have := congrArg (Polynomial.eval y0) (Polynomial.X_pow_sub_one_eq_prod hl hζ)
    simpa [Polynomial.eval_prod, hy0] using this
  by_contra hne
  push Not at hne
  have : O.valuation (l : Qb) ^ l ≤ O.valuation (u - 1) := by
    rw [hprod, map_prod, show O.valuation (l : Qb) ^ l = O.valuation (l : Qb) ^ (Polynomial.nthRootsFinset l (1 : Qb)).card by
      rw [hζ.card_nthRootsFinset]]
    apply Finset.pow_card_le_prod
    intro z hz
    have hz1 : z ^ l = 1 := (Polynomial.mem_nthRootsFinset hl _).1 hz
    have z0 : z ≠ 0 := by rintro rfl; simp [zero_pow hl.ne'] at hz1
    have vz : O.valuation z = 1 := v_pow_one hl hz1
    have h1 := hne (y0 / z) (by rw [div_pow, hy0, hz1, div_one])
    have e : y0 / z - 1 = (y0 - z) / z := by field_simp
    rw [e, map_div₀, vz, div_one] at h1
    exact h1
  exact absurd hu (not_lt.2 this)

theorem valuation_natCast_le_one₁₁ {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) (l : ℕ) : O.valuation (l : Qb) ≤ 1 := by
  have := (hO (l : Zb)).1
  have e : ((l : Zb) : Qb) = (l : Qb) := by simp
  rw [e] at this
  exact (O.valuation_le_one_iff _).2 this

theorem valuation_natCast_ne_zero₂ (l : ℕ) (hl : 0 < l) : O.valuation (l : Qb) ≠ 0 := by
  simpa using hl.ne'

theorem v_one_of_near {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) {l : ℕ} {y : Qb}
    (hy : O.valuation (y - 1) < O.valuation (l : Qb)) : O.valuation y = 1 := by
  have h1 : O.valuation (y - 1) < O.valuation (1 : Qb) := by
    rw [map_one]; exact lt_of_lt_of_le hy (valuation_natCast_le_one₁₁ hO l)
  have := O.valuation.map_add_eq_of_lt_left h1
  rwa [add_sub_cancel, map_one] at this

theorem fix_of_near {P : Ideal Zb} (hP : P.IsMaximal) (hO : EllipticTateModule.IsValuationRingOf O P) {l : ℕ} (hl : 0 < l) {g : AbsGaloisRat}
    (hg : g ∈ DecompositionGroupAt P) {y : Qb} (hy : O.valuation (y - 1) < O.valuation (l : Qb)) (he : (g y) ^ l = y ^ l) :
    g y = y := by
  have vy := v_one_of_near hO hy
  have y0 : y ≠ 0 := fun e => by simp [e] at vy
  have ginv : ∀ x : Qb, (g⁻¹) (g x) = x := fun x => by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hgy : O.valuation (g y - 1) < O.valuation (l : Qb) := by
    by_contra h
    push Not at h
    have := TotallyRealModularity.P.U.val_mono hP hO (inv_mem hg) h
    rw [map_natCast, map_sub, map_one, ginv] at this
    exact absurd hy (not_lt.2 this)
  set w := g y / y with hw
  have w1 : w ^ l = 1 := by rw [hw, div_pow, he, div_self (pow_ne_zero _ y0)]
  have vw : O.valuation w = 1 := v_pow_one hl w1
  have vw1 : O.valuation (w - 1) < O.valuation (l : Qb) := by
    have e : w - 1 = ((g y - 1) + -(y - 1)) / y := by rw [hw]; field_simp; ring
    rw [e, map_div₀, vy, div_one]
    exact O.valuation.map_add_lt hgy (by rwa [Valuation.map_neg])
  by_contra hne
  have wne : w ≠ 1 := fun e => hne (by rw [hw, div_eq_one_iff_eq y0] at e; exact e)
  have sum0 : ∑ i ∈ Finset.range l, w ^ i = 0 := by
    have := geom_sum_mul w l
    rw [w1, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 wne)
  have key : ∑ i ∈ Finset.range l, (w ^ i - 1) = -(l : Qb) := by
    rw [Finset.sum_sub_distrib, sum0]; simp
  have each : ∀ i ∈ Finset.range l, O.valuation (w ^ i - 1) < O.valuation (l : Qb) := fun i _ => by
    rw [← geom_sum_mul, map_mul]
    have hs : O.valuation (∑ k ∈ Finset.range i, w ^ k) ≤ 1 :=
      O.valuation.map_sum_le fun k _ => by rw [map_pow, vw, one_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hs) vw1
  have := O.valuation.map_sum_lt (valuation_natCast_ne_zero₂ l hl) each
  rw [key, Valuation.map_neg] at this
  exact lt_irrefl _ this

theorem fin_local {F : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hO : EllipticTateModule.IsValuationRingOf O P) {l : ℕ} (hl : 0 < l) {ζ : Qb}
    (hζ : IsPrimitiveRoot ζ l) {a b : Qb} (ha : a ∈ F) (b0 : b ≠ 0) (hb : ∀ g ∈ DecompositionGroupAt P ⊓ Gal F, g b = b)
    (hab : O.valuation (a - b) < O.valuation b * O.valuation (l : Qb) ^ l) :
    ∃ y : Qb, y ≠ 0 ∧ (∀ g ∈ DecompositionGroupAt P ⊓ Gal F, g y = y) ∧ a = b * y ^ l := by
  set u := a / b with hu
  have vb : O.valuation b ≠ 0 := by simpa using b0
  have hu1 : O.valuation (u - 1) < O.valuation (l : Qb) ^ l := by
    have e : (u - 1) * b = a - b := by rw [hu]; field_simp
    have : O.valuation (u - 1) * O.valuation b < O.valuation (l : Qb) ^ l * O.valuation b := by
      rw [← map_mul, e, mul_comm (O.valuation (l : Qb) ^ l)]; exact hab
    exact lt_of_mul_lt_mul_right' this
  obtain ⟨y, hy, hy1⟩ := root_near hl hζ hu1
  have vy := v_one_of_near hO hy1
  refine ⟨y, fun e => by simp [e] at vy, fun g hg => ?_, ?_⟩
  · have ga : g a = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.mem_inf.1 hg).2 a ha
    refine fix_of_near hP hO hl (Subgroup.mem_inf.1 hg).1 hy1 ?_
    rw [← map_pow, hy, hu, map_div₀, ga, hb g hg]
  · rw [hy, hu, mul_div_cancel₀ _ b0]

end ArtinGaloisProofs.KummerLocalPowers
