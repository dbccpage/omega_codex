import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.TraceDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DiscretePlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section Gen

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F]

theorem derivation_div_mem_of_pow_mul_mem (O : ValuationSubring F) (D : Derivation k F F) {t : F} (ht0 : t ≠ 0)
    (ht1 : O.valuation t < 1)
    (hunif : ∀ a : F, O.valuation a < 1 → O.valuation a ≤ O.valuation t)
    (hDt : D t ≠ 0)
    (hval : ∀ g ∈ O, ∃ c : k, O.valuation (g - algebraMap k F c) < 1)
    {N : ℕ} (hN : ∀ w ∈ O, t ^ N * (D w / D t) ∈ O) :
    ∀ z ∈ O, D z / D t ∈ O := by
  have htO : t ∈ O := (O.valuation_le_one_iff t).1 ht1.le
  have step : ∀ m : ℕ, ∀ z ∈ O, t ^ (N - m) * (D z / D t) ∈ O := by
    intro m
    induction m with
    | zero => simpa using hN
    | succ m ih =>
      intro z hz
      by_cases hm : N ≤ m
      · have e0 : N - (m + 1) = N - m := by omega
        rw [e0]; exact ih z hz
      · obtain ⟨c, hc⟩ := hval z hz
        have hw : (z - algebraMap k F c) / t ∈ O := by
          rw [← O.valuation_le_one_iff, map_div₀,
            div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))]
          exact hunif _ hc
        have e1 : t * ((z - algebraMap k F c) / t) = z - algebraMap k F c := by
          field_simp
        have hzw : z = algebraMap k F c + t * ((z - algebraMap k F c) / t) := by
          rw [e1]; ring
        have hD : D z / D t = (z - algebraMap k F c) / t +
            t * (D ((z - algebraMap k F c) / t) / D t) := by
          conv_lhs => rw [hzw]
          rw [map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz, smul_eq_mul,
            smul_eq_mul]
          field_simp
          ring
        have he : N - m = (N - (m + 1)) + 1 := by omega
        have h1 := ih _ hw
        rw [he, pow_succ] at h1
        rw [hD, mul_add]
        refine add_mem (mul_mem (pow_mem htO _) hw) ?_
        rw [← mul_assoc]
        exact h1
  simpa using step N

end Gen

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem exists_ne_zero_mul_derivation_mem_place (V : Place k F) (A : ValuationSubring (RatFunc k))
    (hδ : ∀ a ∈ A, ratDeriv a ∈ A) {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D)
    (hVA : ∀ a ∈ A, algebraMap (RatFunc k) F a ∈ V.1)
    (hint : ∀ y : F, (∀ W : Place k F, W.1.comap (algebraMap (RatFunc k) F) =
      V.1.comap (algebraMap (RatFunc k) F) → y ∈ W.1) → char_IntAt A y)
    {t : F} (ht0 : t ≠ 0) (ht1 : V.1.valuation t < 1) :
    ∃ s : RatFunc k, s ≠ 0 ∧ ∀ z ∈ V.1, algebraMap (RatFunc k) F s * D z ∈ V.1 := by
  obtain ⟨s, -, hs0, hsD⟩ := char_der_bdd hδ hD
  refine ⟨s, hs0, fun z hz => ?_⟩
  obtain ⟨e, he⟩ := exists_isCut_finset V {t⁻¹, z, 1}
  have h1 := he t⁻¹ (by simp)
  have h2 := he z (by simp)
  have h3 := he 1 (by simp)
  have heV : e ∈ V.1 := by
    have := add_mem h3.1.1 V.1.one_mem
    rwa [mul_one, sub_add_cancel] at this
  have hint_e : char_IntAt A e := hint e fun W hW => by
    by_cases hWV : W = V
    · rw [hWV]; exact heV
    · have := (h3.2 W hWV hW).1
      rwa [mul_one] at this
  have hint_ez : char_IntAt A (e * z) := hint _ fun W hW => by
    by_cases hWV : W = V
    · rw [hWV]; exact mul_mem heV hz
    · exact (h2.2 W hWV hW).1
  have hVmem : ∀ y, char_IntAt A y → y ∈ V.1 := fun y hy => hy V.1 hVA
  have a1 := hVmem _ (hsD e hint_e)
  have a2 := hVmem _ (hsD _ hint_ez)
  rw [Algebra.smul_def] at a1 a2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at a2
  have a3 : algebraMap (RatFunc k) F s * D z * e ∈ V.1 := by
    have := sub_mem a2 (mul_mem hz a1)
    convert this using 1
    ring
  have hm : V.1.valuation (e - 1) < 1 := by
    have e0 : e - 1 = (e - 1) * t⁻¹ * t := by field_simp
    rw [e0, map_mul]
    calc V.1.valuation ((e - 1) * t⁻¹) * V.1.valuation t ≤ 1 * V.1.valuation t :=
          mul_le_mul_of_nonneg_right ((V.1.valuation_le_one_iff _).2 h1.1.1) zero_le
      _ < 1 := by rw [one_mul]; exact ht1
  have hunit : V.1.valuation e = 1 := by
    have := Valuation.map_one_add_of_lt V.1.valuation hm
    have e2 : 1 + (e - 1) = e := by ring
    rwa [e2] at this
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero] at hunit; exact zero_ne_one hunit
  have heinv : e⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀, hunit, inv_one]
  have := mul_mem a3 heinv
  rwa [mul_assoc (algebraMap (RatFunc k) F s * D z), mul_inv_cancel₀ he0, mul_one] at this

theorem exists_ne_zero_mul_dx_mem_place (V : Place k F) {t : F} (ht0 : t ≠ 0) (ht1 : V.1.valuation t < 1) :
    ∃ s : RatFunc k, s ≠ 0 ∧ ∀ z ∈ V.1, algebraMap (RatFunc k) F s * dx k F z ∈ V.1 := by
  by_cases hinf : LiesOverInfty V
  · exact exists_ne_zero_mul_derivation_mem_place V (cutInf : ValuationSubring (RatFunc k))
      (fun a ha => char_ratDeriv_cutInf ha) extendsRatFuncDeriv_dx
      (fun a ha => char_mem_of_intAt_inf (char_intAt_alg ha) hinf)
      (fun y hy => char_intAt_inf_of fun W hW => hy W (comap_eq_of_liesOverInfty hW hinf))
      ht0 ht1
  · obtain ⟨p, hp, hirr, hV⟩ := not_not.mp ((not_congr (liesOverInfty_iff_thm V)).mp hinf)
    exact exists_ne_zero_mul_derivation_mem_place V (cutFin p hirr.prime)
      (fun a ha => char_ratDeriv_denom hirr.prime ha) extendsRatFuncDeriv_dx
      (fun a ha => char_mem_of_intAt_fin hp hirr (char_intAt_alg ha) hV)
      (fun y hy => char_intAt_fin_of hp hirr fun W hW => hy W (comap_eq_of_liesOver hp hirr hW hV))
      ht0 ht1

theorem dx_div_dx_mem_of_isUnif [IsAlgClosed k] (V : Place k F) :
    ∀ t : F, IsUnif V t → dx k F t ≠ 0 → ∀ z ∈ V.1, dx k F z / dx k F t ∈ V.1 := by
  intro t ht hDt
  obtain ⟨ht0, ht1, hunif⟩ := ht
  obtain ⟨s, hs0, hs⟩ := exists_ne_zero_mul_dx_mem_place V ht0 ht1
  have hS0 : algebraMap (RatFunc k) F s * dx k F t ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).2 hs0) hDt
  obtain ⟨N, hN⟩ := cutex_arch V t _ ht1 hS0
  refine derivation_div_mem_of_pow_mul_mem V.1 (dx k F) ht0 ht1 hunif hDt (fun g hg => exists_value_thm V hg)
    (N := N) ?_
  intro w hw
  have e : t ^ N * (dx k F w / dx k F t) =
      (t ^ N / (algebraMap (RatFunc k) F s * dx k F t)) *
        (algebraMap (RatFunc k) F s * dx k F w) := by
    have hs' : algebraMap (RatFunc k) F s ≠ 0 := (_root_.map_ne_zero _).2 hs0
    field_simp
  rw [e]
  refine mul_mem ?_ (hs w hw)
  rw [← V.1.valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hS0)), map_pow]
  exact hN

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
