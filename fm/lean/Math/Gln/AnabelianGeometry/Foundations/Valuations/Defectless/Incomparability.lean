import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldLifts.Part02
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem valuation_algebraMap_le_one_iff_norm (i : Fin M.n) (a : Ω) :
    (M.V i).valuation (algebraMap Ω F a) ≤ 1 ↔ ‖b.j a‖ ≤ 1 :=
  ((M.V i).valuation_le_one_iff _).trans ((algebraMap_mem_valuationRing_iff M i).trans (b.ok.2.2.1 a))

theorem valuation_algebraMap_lt_one_iff_norm (i : Fin M.n) (a : Ω) :
    (M.V i).valuation (algebraMap Ω F a) < 1 ↔ ‖b.j a‖ < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  have h1 : (M.V i).valuation (algebraMap Ω F a) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 ha
  have h2 : ‖b.j a‖ ≠ 0 := by rw [norm_ne_zero_iff]; exact (_root_.map_ne_zero _).2 ha
  have := valuation_algebraMap_le_one_iff_norm M i a⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀, norm_inv, inv_le_one₀ (zero_lt_iff.2 h1),
    inv_le_one₀ (lt_of_le_of_ne (norm_nonneg _) h2.symm)] at this
  rw [← not_le, ← not_le, this]

theorem exists_valuation_pow_lt_archimedean (i : Fin M.n) {x y : F} (hy : y ≠ 0) (hx : (M.V i).valuation x < 1) :
    ∃ N : ℕ, (M.V i).valuation x ^ N < (M.V i).valuation y := by
  have hvy : 0 < (M.V i).valuation y := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  by_cases hx0 : x = 0
  · exact ⟨1, by rw [hx0, map_zero, pow_one]; exact hvy⟩
  obtain ⟨c, hc⟩ := LtL_holds M i x hx0
  obtain ⟨d, hd⟩ := LtL_holds M i y hy
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have ex : ∀ {c : Ω} {x : F}, c ≠ 0 → (M.V i).valuation (algebraMap Ω F c * x) = 1 →
      (M.V i).valuation x = (M.V i).valuation (algebraMap Ω F c⁻¹) := by
    intro c x hc h
    have hc' : (M.V i).valuation (algebraMap Ω F c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
    rw [map_mul] at h
    rw [map_inv₀, map_inv₀]; exact eq_inv_of_mul_eq_one_right h
  rw [ex hc0 hc] at hx ⊢
  rw [ex hd0 hd]
  have hn := (valuation_algebraMap_lt_one_iff_norm M i _).1 hx
  have hpos : 0 < ‖b.j d⁻¹‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 (inv_ne_zero hd0))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hn
  refine ⟨N, ?_⟩
  have hq : ‖b.j (c⁻¹ ^ N / d⁻¹)‖ < 1 := by
    rw [map_div₀, norm_div, map_pow, norm_pow, div_lt_one hpos]; exact hN
  have := (valuation_algebraMap_lt_one_iff_norm M i _).2 hq
  have hdv : (M.V i).valuation (algebraMap Ω F d⁻¹) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 (inv_ne_zero hd0)
  rw [map_div₀, map_div₀, map_pow, map_pow, div_lt_one₀ (zero_lt_iff.2 hdv)] at this
  exact this

theorem valuation_eq_one_of_mem_of_inv_mem₁₈ {i : Fin M.n} {u : F} (hu : u ≠ 0) (h1 : u ∈ M.V i) (h2 : u⁻¹ ∈ M.V i) :
    (M.V i).valuation u = 1 := by
  have a := ((M.V i).valuation_le_one_iff _).2 h1
  have c := ((M.V i).valuation_le_one_iff _).2 h2
  rw [map_inv₀] at c
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))).1 c)

theorem gaussPlace_eq_of_subset {i j : Fin M.n} (h : ∀ x ∈ M.V i, x ∈ M.V j) : i = j := by
  apply M.ff.2.2.1
  have hji : ∀ x ∈ M.V j, x ∈ M.V i := by
    intro x hx
    by_contra hxi
    have hx0 : x ≠ 0 := by rintro rfl; exact hxi (M.V i).zero_mem
    have hinv : x⁻¹ ∈ M.V i := ((M.V i).mem_or_inv_mem x).resolve_left hxi
    have hlt : (M.V i).valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      have : 1 < (M.V i).valuation x := lt_of_not_ge (fun h' => hxi (((M.V i).valuation_le_one_iff _).1 h'))
      exact inv_lt_one_of_one_lt₀ this
    obtain ⟨c', hc'⟩ := LtL_holds M i x⁻¹ (inv_ne_zero hx0)
    have hc0 : c' ≠ 0 := by rintro rfl; simp at hc'
    set u := algebraMap Ω F c' * x⁻¹ with hu
    have hu0 : u ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).2 hc0) (inv_ne_zero hx0)
    have hui : u ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 hc'.le
    have hui' : u⁻¹ ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 (by rw [map_inv₀, hc', inv_one])
    have huj := valuation_eq_one_of_mem_of_inv_mem₁₈ M hu0 (h _ hui) (h _ hui')
    have hci : (M.V i).valuation (algebraMap Ω F c'⁻¹) < 1 := by
      have : x⁻¹ = algebraMap Ω F c'⁻¹ * u := by
        rw [hu, map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero _).2 hc0), one_mul]
      rw [this, map_mul, hc', mul_one] at hlt; exact hlt
    have hcj := (valuation_algebraMap_lt_one_iff_norm M j _).2 ((valuation_algebraMap_lt_one_iff_norm M i _).1 hci)
    have : x⁻¹ = algebraMap Ω F c'⁻¹ * u := by
      rw [hu, map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero _).2 hc0), one_mul]
    have hxj : (M.V j).valuation x⁻¹ < 1 := by rw [this, map_mul, huj, mul_one]; exact hcj
    have hxj' := ((M.V j).valuation_le_one_iff _).2 hx
    rw [map_inv₀] at hxj
    have := (inv_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))).1 hxj
    exact absurd hxj' (not_le.2 this)
  ext x; exact ⟨h x, hji x⟩

end
end PadicSections.G.LocalCurveModels
