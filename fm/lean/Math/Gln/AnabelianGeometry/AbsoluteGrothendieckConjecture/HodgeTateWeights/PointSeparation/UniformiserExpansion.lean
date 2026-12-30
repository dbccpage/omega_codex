import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem div_uniformiser_mem_of_valuation_lt_one (V : Place k F) {t e : F} (ht : IsUnif V t) (he : V.1.valuation e < 1) : e / t ∈ V.1 := by
  have hvt : V.1.valuation t ≠ 0 := by simpa using ht.1
  rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hvt)]
  exact ht.2.2 _ he

theorem exists_uniformiser_expansion (V : Place k F) {t : F} (ht : IsUnif V t) :
    ∀ (N : ℕ) (w : F), w ∈ V.1 → ∃ (P : k[X]) (w' : F), w' ∈ V.1 ∧ w = aeval t P + t ^ N * w' := by
  intro N
  induction N with
  | zero => intro w hw; exact ⟨0, w, hw, by simp⟩
  | succ N ih =>
    intro w hw
    obtain ⟨P, w', hw', hP⟩ := ih w hw
    obtain ⟨c, hc⟩ := exists_value_thm V hw'
    refine ⟨P + C c * X ^ N, (w' - algebraMap k F c) / t, div_uniformiser_mem_of_valuation_lt_one V ht hc, ?_⟩
    have ht0 : t ≠ 0 := ht.1
    rw [hP, map_add, map_mul, aeval_C, map_pow, aeval_X, pow_succ]
    field_simp
    ring

theorem sub_residue_div_mem_of_simple_pole (V : Place k F) {t g : F} (ht : IsUnif V t) (hdt : dx k F t = 1) (hg : -1 ≤ formOrder₂ V g) :
    g - algebraMap k F (placeResidue V g) / t ∈ V.1 := by
  have ht0 : t ≠ 0 := ht.1
  have he : g * t ∈ V.1 := by
    by_cases hg0 : g = 0
    · rw [hg0, zero_mul]; exact zero_mem _
    rw [ordw_eq_ord_div_dx_uniformizer V ht, hdt, div_one] at hg
    rw [mem_iff_ord, ord_mul V hg0 ht0, ord_unif V ht]
    omega
  obtain ⟨c, hc⟩ := exists_value_thm V he
  have hr : placeResidue V g = c := by
    have := resF_mul_dlog_uniformiser V ht hc
    rwa [hdt, mul_one, mul_div_assoc, div_self ht0, mul_one] at this
  rw [hr]
  have : g - algebraMap k F c / t = (g * t - algebraMap k F c) / t := by field_simp
  rw [this]
  exact div_uniformiser_mem_of_valuation_lt_one V ht hc

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
