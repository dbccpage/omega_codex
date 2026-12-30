import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.HeightZero

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_valuation_lt_one_iff_inv_notMem (V : HPlace k F) (y : F) :
    V.1.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ V.1 := by
  by_cases hy : y = 0
  · simp [hy]
  have hpos : 0 < V.1.valuation y := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 hy))
  rw [← V.1.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ hpos]
  simp [hy]

theorem place_valuation_algebraMap_eq_one₁₂ (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have hne : algebraMap k F c ≠ 0 := (map_ne_zero _).2 hc
  have hpos : 0 < V.1.valuation (algebraMap k F c) :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 hne))
  rw [map_inv₀, map_inv₀, inv_le_one₀ hpos] at h2
  exact le_antisymm h1 h2

theorem residue_const_unique (V : HPlace k F) {y : F} {c c' : k}
    (h : V.1.valuation (y - algebraMap k F c) < 1) (h' : V.1.valuation (y - algebraMap k F c') < 1) :
    c = c' := by
  by_contra hne
  have hd : c' - c ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have e : algebraMap k F (c' - c) = (y - algebraMap k F c) - (y - algebraMap k F c') := by
    rw [map_sub]; ring
  have := V.1.valuation.map_sub (y - algebraMap k F c) (y - algebraMap k F c')
  rw [← e, place_valuation_algebraMap_eq_one₁₂ V hd] at this
  exact absurd (lt_of_le_of_lt this (max_lt h h')) (lt_irrefl _)

theorem exists_residue_const_of_deg_eq_one (V : HPlace k F) (hdeg : V.deg = 1) {y : F} (hy : y ∈ V.1) :
    ∃ c : k, V.1.valuation (y - algebraMap k F c) < 1 := by
  unfold HPlace.deg at hdeg
  let o : V.ring := ⟨1, V.1.one_mem⟩
  let yy : V.ring := ⟨y, hy⟩
  have hnz : (Submodule.Quotient.mk o : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    show ¬ V.1.valuation 1 < 1
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).1 hdeg (Submodule.Quotient.mk yy)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  refine ⟨c, ?_⟩
  have hc' : V.1.valuation (c • (1 : F) - y) < 1 := hc
  rw [Algebra.smul_def, mul_one] at hc'
  rw [← Valuation.map_neg, neg_sub]
  exact hc'

end

end Sa
end G
end PadicSections
