import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PowerSeriesExpansion.ParameterExpansion

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem expansion_at_place_holds : FirstAuxiliaryStatement k F := by
  intro V t ht
  have htV : t ∈ V.1 := (V.1.valuation_le_one_iff t).mp ht.2.1.le
  let c : k →+* V.1 := (algebraMap k F).codRestrict V.1 V.2.1
  let τ : V.1 := ⟨t, htV⟩
  have hτ : τ ≠ 0 := fun h => ht.1 (congrArg Subtype.val h)
  have h1 : ∀ z : V.1, ∃ (a : k) (w : V.1), z = c a + τ * w := by
    intro z
    obtain ⟨a, ha⟩ := exists_value_thm V z.2
    have hw : ((z : F) - algebraMap k F a) / t ∈ V.1 := by
      rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ (or_pos V ht)]
      exact ht.2.2 _ ha
    refine ⟨a, ⟨_, hw⟩, Subtype.ext ?_⟩
    show (z : F) = algebraMap k F a + t * (((z : F) - algebraMap k F a) / t)
    rw [mul_div_cancel₀ _ ht.1]
    ring
  have h2 : ∀ (a : k) (w : V.1), c a = τ * w → a = 0 := by
    intro a w h
    by_contra ha
    have h3 : algebraMap k F a = t * w := congrArg Subtype.val h
    have h4 := places_val_const V ha
    rw [h3, map_mul] at h4
    exact (mul_lt_one_of_lt_of_le ht.2.1 (V.1.valuation_le_one w)).ne h4
  obtain ⟨j, hj, hu⟩ := existsUnique_parameter_expansion_ringHom c τ hτ h1 h2
  refine ⟨j, ⟨hj.1, fun _ => hj.2, fun z hz => ?_⟩, fun i hi => hu i ⟨hi.1, hi.2.1 htV⟩⟩
  have hz0 : (z : F) ≠ 0 := fun h => hz (Subtype.ext h)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((mem_iff_ord V _).mp z.2)
  have htn : t ^ n ≠ 0 := pow_ne_zero n ht.1
  have hou : ord V ((z : F) / t ^ n) = 0 := by
    rw [ord_div V hz0 htn, ord_pow, ord_unif V ht, hn]; ring
  let u : V.1 := ⟨(z : F) / t ^ n, (mem_iff_ord V _).mpr hou.ge⟩
  have hzu : z = τ ^ n * u := Subtype.ext (by
    show (z : F) = t ^ n * ((z : F) / t ^ n)
    rw [mul_div_cancel₀ _ htn])
  obtain ⟨a, w, hw⟩ := h1 u
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_add] at hw
    have h3 : (z : F) / t ^ n = t * w := congrArg Subtype.val hw
    have h4 : V.1.valuation ((z : F) / t ^ n) < 1 := by
      rw [h3, map_mul]
      exact mul_lt_one_of_lt_of_le ht.2.1 (V.1.valuation_le_one w)
    have h5 := ((val_lt_one_iff V _).mp h4).resolve_left (div_ne_zero hz0 htn)
    omega
  have h6 : (j u).order = (0 : ℕ) := PowerSeries.order_eq_nat.mpr ⟨by
    rw [hw, map_add, map_mul, hj.1, hj.2]
    simpa using ha, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rw [hn, Int.toNat_natCast]
  conv_lhs => rw [hzu]
  rw [map_mul, map_pow, hj.2, PowerSeries.order_mul, PowerSeries.order_X_pow, h6]
  simp

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
