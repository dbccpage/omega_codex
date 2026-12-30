import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.SeparatingElements
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem exists_approximate_idempotent (hc : CharP κ l) (i : Fin M.n) : ∃ s : F, (∀ j, s ∈ M.V j) ∧
    (M.V i).valuation (s - 1) < 1 ∧ ∀ j, j ≠ i → (M.V j).valuation s < 1 := by
  obtain ⟨x, hxi, hxS⟩ := exists_separating_gaussPlace_finset M hc i (Finset.univ.erase i) (by simp)
  have hx0 : (M.V i).valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hxi)
  have norms_le_uniformBound : (M.V i).valuation (1 + x) = (M.V i).valuation x :=
    Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hxi)
  have hxS' : ∀ j, j ≠ i → (M.V j).valuation x < 1 := fun j hj => hxS j (by simp [hj])
  have hsmall : ∀ j, j ≠ i → (M.V j).valuation (1 + x) = 1 := fun j hj => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hxS' j hj), map_one]
  have h1x : 1 + x ≠ 0 := by intro h; rw [h, map_zero] at norms_le_uniformBound; exact hx0 norms_le_uniformBound.symm
  refine ⟨x / (1 + x), fun j => ?_, ?_, fun j hj => ?_⟩
  · rw [← ValuationSubring.valuation_le_one_iff]
    by_cases hj : j = i
    · subst hj; rw [map_div₀, norms_le_uniformBound, div_self hx0]
    · rw [map_div₀, hsmall j hj, div_one]; exact (hxS' j hj).le
  · have : x / (1 + x) - 1 = -1 / (1 + x) := by field_simp; ring
    rw [this, map_div₀, Valuation.map_neg, map_one, norms_le_uniformBound, div_lt_one₀ (zero_lt_iff.2 hx0)]
    exact hxi
  · rw [map_div₀, hsmall j hj, div_one]; exact hxS' j hj

theorem exists_weak_approximation_integral (hc : CharP κ l) (i : Fin M.n) {z : F} (hz : z ∈ M.V i) :
    ∃ w : F, (∀ j, w ∈ M.V j) ∧ (M.V i).valuation (w - z) < 1 ∧
      ∀ j, j ≠ i → (M.V j).valuation w < 1 := by
  by_cases hz0 : z = 0
  · exact ⟨0, fun j => (M.V j).zero_mem, by simp [hz0], fun j _ => by simp⟩
  obtain ⟨s, hsV, hs1, hsj⟩ := exists_approximate_idempotent M hc i
  obtain ⟨N, hN⟩ := exists_uniform_valuation_pow_mul_lt_one M (Finset.univ.erase i) hz0
    (fun j hj => hsj j (Finset.ne_of_mem_erase hj))
  refine ⟨s ^ (N + 1) * z, fun j => ?_, ?_, fun j hj => ?_⟩
  · by_cases hj : j = i
    · subst hj; exact mul_mem (pow_mem (hsV j) _) hz
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_pow]
      exact (hN j (by simp [hj]) (N + 1) (by omega)).le
  · have hg : s ^ (N + 1) - 1 = (s - 1) * ∑ k ∈ Finset.range (N + 1), s ^ k := by
      rw [mul_comm, geom_sum_mul]
    have hsum : (M.V i).valuation (∑ k ∈ Finset.range (N + 1), s ^ k) ≤ 1 :=
      ((M.V i).valuation_le_one_iff _).2 (sum_mem (fun k _ => pow_mem (hsV i) k))
    have hzle := ((M.V i).valuation_le_one_iff _).2 hz
    rw [show s ^ (N + 1) * z - z = (s ^ (N + 1) - 1) * z by ring, hg, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hzle)
      (lt_of_le_of_lt (mul_le_of_le_one_right' hsum) hs1)
  · rw [map_mul, map_pow]; exact hN j (by simp [hj]) (N + 1) (by omega)

theorem exists_primitive_fraction_form (i : Fin M.n) {r : F} (hr : r ∈ Ω⟮M.t⟯) (h0 : r ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ ∃ P Q : Polynomial b.O, P.map b.r ≠ 0 ∧ Q.map b.r ≠ 0 ∧
      r * aeval M.t (Q.map b.O.subtype) = algebraMap Ω F c * aeval M.t (P.map b.O.subtype) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff Ω _).1 hr
  have hp : p ≠ 0 := by rintro rfl; simp at h0
  have hq : q ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨c, hc, p', hp', rfl⟩ := exists_eq_C_mul_map_reduction_ne_zero₂ b p hp
  obtain ⟨d, hd, q', hq', rfl⟩ := exists_eq_C_mul_map_reduction_ne_zero₂ b q hq
  refine ⟨c / d, div_ne_zero hc hd, p', q', hp', hq', ?_⟩
  have hQ : aeval M.t (q'.map b.O.subtype) ≠ 0 := by
    rw [← polynomialEvalValuationRing_coe M i]; exact polynomialEvalValuationRing_ne M i hq'
  have hd0 : algebraMap Ω F d ≠ 0 := (_root_.map_ne_zero _).2 hd
  simp only [map_mul, aeval_C, map_div₀]
  field_simp

end
end PadicSections.G.LocalCurveModels
