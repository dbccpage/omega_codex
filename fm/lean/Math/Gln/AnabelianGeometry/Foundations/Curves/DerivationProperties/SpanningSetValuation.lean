import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.PoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.ExactPoleOrder

noncomputable section

open Classical

namespace PadicSections.G
namespace CanonicalSpanGenerators

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem span_fin (C : Cv K Ω) (hM : C.IsCurveModel) (N : ℕ) :
    ∃ s : Finset C.F, (∀ b ∈ s, b ∈ B.LSp (C.nInf N) ∧ b ∈ C.F₀) ∧
      B.LSp (C.nInf N) ≤ Submodule.span Ω (s : Set C.F) := by
  have hsp := hM.2.2.2.2.2.2.2.2.2.2 N
  haveI := (hM.2.1.1 (C.nInf N)).1
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_finiteDimensional (B.LSp (C.nInf N))).2 inferInstance
  have hy : ∀ y ∈ t, ∃ T : Finset C.F, (T : Set C.F) ⊆ (B.LSp (C.nInf N) : Set C.F) ∩ C.F₀ ∧
      y ∈ Submodule.span Ω (T : Set C.F) := fun y hyt => by
    have : y ∈ Submodule.span Ω ((B.LSp (C.nInf N) : Set C.F) ∩ C.F₀) := by
      rw [← hsp, ← ht]; exact Submodule.subset_span hyt
    exact Submodule.mem_span_finite_of_mem_span this
  choose T hT using hy
  refine ⟨t.attach.biUnion fun y => T y.1 y.2, fun b hb => ?_, ?_⟩
  · obtain ⟨y, -, hby⟩ := Finset.mem_biUnion.1 hb
    exact (hT y.1 y.2).1 hby
  · rw [← ht, Submodule.span_le]
    intro y hyt
    refine Submodule.span_mono ?_ (hT y hyt).2
    intro z hz
    exact Finset.mem_biUnion.2 ⟨⟨y, hyt⟩, Finset.mem_attach _ _, hz⟩

theorem v_const {F : Type} [Field F] [Algebra Ω F] (V : B.HPlace Ω F) {c : Ω} (hc : c ≠ 0) :
    V.1.valuation (algebraMap Ω F c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h3 : V.1.valuation (algebraMap Ω F c) * V.1.valuation (algebraMap Ω F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = V.1.valuation (algebraMap Ω F c) * V.1.valuation (algebraMap Ω F c⁻¹) := h3.symm
    _ ≤ V.1.valuation (algebraMap Ω F c) * 1 := by gcongr
    _ = _ := mul_one _

theorem der_sum {F : Type} [Field F] [Algebra Ω F] (dr : Derivation Ω F F) (τ : F) (s : Finset F)
    (c : F → Ω) : dr (∑ b ∈ s, c b • b) / dr τ = ∑ b ∈ s, algebraMap Ω F (c b) * (dr b / dr τ) := by
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Derivation.map_smul, Algebra.smul_def, mul_div_assoc]

theorem find_gen {F : Type} [Field F] [Algebra Ω F] (V : B.HPlace Ω F) (dr : Derivation Ω F F)
    (τ : F) (s : Finset F) (x : F) (hx : x ∈ Submodule.span Ω (s : Set F)) (T : V.1.ValueGroup)
    (hT : T ≠ 0) (hle : ∀ b ∈ s, V.1.valuation (dr b / dr τ) ≤ T)
    (hxT : V.1.valuation (dr x / dr τ) = T) : ∃ b ∈ s, V.1.valuation (dr b / dr τ) = T := by
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hx
  by_contra h
  push_neg at h
  have hlt : ∀ b ∈ s, V.1.valuation (algebraMap Ω F (c b) * (dr b / dr τ)) < T := fun b hb => by
    rw [map_mul]
    have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 (c b))
    calc V.1.valuation (algebraMap Ω F (c b)) * V.1.valuation (dr b / dr τ)
        ≤ 1 * V.1.valuation (dr b / dr τ) := by gcongr
      _ = V.1.valuation (dr b / dr τ) := one_mul _
      _ < T := lt_of_le_of_ne (hle b hb) (h b hb)
  have := V.1.valuation.map_sum_lt hT hlt
  rw [← der_sum, hc, hxT] at this
  exact lt_irrefl _ this

end CanonicalSpanGenerators
end PadicSections.G
