import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem valuation_eq_one_of_mem_of_inv_mem₄ {E : Type} [Field E] (A : ValuationSubring E) {a : E} (ha0 : a ≠ 0)
    (ha : a ∈ A) (hi : a⁻¹ ∈ A) : A.valuation a = 1 := by
  have h1 : A.valuation a ≤ 1 := (A.valuation_le_one_iff a).2 ha
  have h2 : A.valuation a⁻¹ ≤ 1 := (A.valuation_le_one_iff _).2 hi
  have hp : 0 < A.valuation a := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 ha0
  rw [map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ hp).1 h2)

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem valuation_algebraMap_lt_one (x : HPlace k1 F1) (V : HPlace KK F)
    (hV : V.1.comap (algebraMap F1 F) = x.1) {a : F1} (ha : x.1.valuation a < 1) :
    V.1.valuation (algebraMap F1 F a) < 1 := by
  by_cases h0 : a = 0
  · simp [h0]
  by_contra h
  rw [not_lt] at h
  have hp : 0 < V.1.valuation (algebraMap F1 F a) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (by simpa using h0)
  have hi : algebraMap F1 F a⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀, map_inv₀]
    exact (inv_le_one₀ hp).2 h
  have hx : a⁻¹ ∈ x.1 := by rw [← hV]; exact hi
  have := (x.1.valuation_le_one_iff _).2 hx
  have hq : 0 < x.1.valuation a := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h0
  rw [map_inv₀, inv_le_one₀ hq] at this
  exact absurd ha (not_lt.2 this)

theorem valuation_sum_constant_basis_eq_max [IsAlgClosed k1] (hF1 : IsFunField k1 F1) (x : HPlace k1 F1)
    (V : HPlace KK F) (hV : V.1.comap (algebraMap F1 F) = x.1) {ι : Type} (e : ι → KK)
    (he : LinearIndependent k1 e) (s : Finset ι) (n : ι → F1) {b : ι} (hb : b ∈ s)
    (hnb : n b ≠ 0) (hle : ∀ i ∈ s, x.1.valuation (n i) ≤ x.1.valuation (n b)) :
    V.1.valuation (∑ i ∈ s, algebraMap KK F (e i) * algebraMap F1 F (n i)) =
      V.1.valuation (algebraMap F1 F (n b)) := by
  classical
  have hpos : 0 < x.1.valuation (n b) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hnb
  have hg : ∀ i ∈ s, n i / n b ∈ x.1 := fun i hi => by
    rw [← x.1.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ hpos).2 (hle i hi)
  have hc0 : ∀ i, ∃ c : k1, i ∈ s → x.1.valuation (n i / n b - algebraMap k1 F1 c) < 1 :=
    fun i => if hi : i ∈ s then
      (let ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hF1 x (hg i hi); ⟨c, fun _ => hc⟩)
    else ⟨0, fun h => absurd h hi⟩
  choose c hc using hc0
  have hcb : c b = 1 := by
    by_contra hne
    have h1 := hc b hb
    rw [div_self hnb, ← map_one (algebraMap k1 F1), ← map_sub] at h1
    have hd : (1 : k1) - c b ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have := valuation_eq_one_of_mem_of_inv_mem₄ x.1 (by simpa using hd) (x.2.1 _) (by rw [← map_inv₀]; exact x.2.1 _)
    exact absurd h1 (by rw [this]; exact lt_irrefl 1)
  set κ : KK := ∑ i ∈ s, c i • e i with hκ
  have hκ0 : κ ≠ 0 := by
    intro h0
    have := (linearIndependent_iff'.1 he) s c h0.symm.symm b hb
    rw [hcb] at this; exact one_ne_zero this
  have hκv : V.1.valuation (algebraMap KK F κ) = 1 :=
    valuation_eq_one_of_mem_of_inv_mem₄ V.1 (by simpa using hκ0) (V.2.1 _) (by rw [← map_inv₀]; exact V.2.1 _)
  have hr : V.1.valuation (∑ i ∈ s, algebraMap KK F (e i) *
      algebraMap F1 F (n i / n b - algebraMap k1 F1 (c i))) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i hi
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 _))).trans_lt
      (valuation_algebraMap_lt_one x V hV (hc i hi))
  have hsum : ∑ i ∈ s, algebraMap KK F (e i) * algebraMap F1 F (n i) =
      algebraMap F1 F (n b) * (algebraMap KK F κ + ∑ i ∈ s, algebraMap KK F (e i) *
        algebraMap F1 F (n i / n b - algebraMap k1 F1 (c i))) := by
    rw [hκ, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : n i = n b * (n i / n b) := (mul_div_cancel₀ _ hnb).symm
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, map_sub,
      ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k1 F1 F]
    conv_lhs => rw [hn]
    rw [map_mul]
    ring
  rw [hsum, map_mul, Valuation.map_add_eq_of_lt_left _ (by rw [hκv]; exact hr), hκv, mul_one]

end G
end PadicSections
