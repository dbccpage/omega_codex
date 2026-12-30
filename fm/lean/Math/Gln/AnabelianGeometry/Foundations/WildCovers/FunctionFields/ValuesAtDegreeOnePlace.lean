import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

universe u

namespace PadicSections
namespace Y

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem degreeOnePlaceValue_const_le (V : HPlace k F) (c : k) : V.1.valuation (algebraMap k F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem degreeOnePlaceValue_res₂ (V : HPlace k F) (hdeg : V.deg = 1) {x y : F} (hx : x ≠ 0)
    (hxy : V.1.valuation y = V.1.valuation x) :
    ∃ c : k, V.1.valuation (y - algebraMap k F c * x) < V.1.valuation x := by
  have hvx : V.1.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hu : y / x ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_div₀, hxy, div_self hvx]
  have h1 : (1 : F) ∈ V.ring := V.1.one_mem
  have hq : (Submodule.Quotient.mk (⟨1, h1⟩ : V.ring) :
      V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    show ¬ V.1.valuation 1 < 1
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hq).1 hdeg
    (Submodule.Quotient.mk (⟨y / x, hu⟩ : V.ring))
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have hc' : V.1.valuation (c • (1 : F) - y / x) < 1 := hc
  rw [← Algebra.algebraMap_eq_smul_one] at hc'
  refine ⟨c, ?_⟩
  have e : y - algebraMap k F c * x = -((algebraMap k F c - y / x) * x) := by
    field_simp; ring
  rw [e, Valuation.map_neg, map_mul]
  calc _ < 1 * V.1.valuation x := mul_lt_mul_of_pos_right hc' (zero_lt_iff.2 hvx)
    _ = _ := one_mul _

def ValuationBelowSubspace (V : HPlace k F) (a : V.1.ValueGroup) (ha : a ≠ 0) : Submodule k F where
  carrier := {x | V.1.valuation x < a}
  zero_mem' := by simp [zero_lt_iff.2 ha]
  add_mem' := fun {x y} hx hy => lt_of_le_of_lt (V.1.valuation.map_add x y) (max_lt hx hy)
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (degreeOnePlaceValue_const_le V c)) hx

theorem degreeOnePlaceValue_count (V : HPlace k F) (hdeg : V.deg = 1) (S : Finset V.1.ValueGroup) :
    ∀ U : Submodule k F, FiniteDimensional k U →
      (∀ x ∈ U, x ≠ 0 → V.1.valuation x ∈ S) → Module.finrank k U ≤ S.card := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    intro U _ hU
    have : U = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      by_contra h
      exact absurd (hU x hx h) (Finset.notMem_empty _)
    subst this; simp
  | insert a s hlt ih =>
    intro U hfin hU
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem has]
    by_cases ha : a = 0
    · have : U = ⊥ := by
        rw [eq_bot_iff]; intro x hx
        by_contra h
        have h1 := hU x hx h
        rw [Finset.mem_insert] at h1
        rcases h1 with h1 | h1
        · exact (Valuation.ne_zero_iff _).2 h (h1.trans ha)
        · exact absurd (hlt _ h1) (by rw [ha]; exact not_lt.2 zero_le)
      subst this; simp
    set U' := U ⊓ ValuationBelowSubspace V a ha with hU'
    have hfin' : FiniteDimensional k U' := Submodule.finiteDimensional_of_le inf_le_left
    have hU'v : ∀ x ∈ U', x ≠ 0 → V.1.valuation x ∈ s := by
      intro x hx h
      have h1 := hU x (Submodule.mem_inf.1 hx).1 h
      have h2 : V.1.valuation x < a := (Submodule.mem_inf.1 hx).2
      rw [Finset.mem_insert] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 (ne_of_lt h2)
      · exact h1
    have hih := ih U' hfin' hU'v
    by_cases hall : ∀ x ∈ U, V.1.valuation x < a
    · have hle : U ≤ U' := fun x hx => Submodule.mem_inf.2 ⟨hx, hall x hx⟩
      have := Submodule.finrank_mono hle
      omega
    push Not at hall
    obtain ⟨x₀, hx₀, hx₀a⟩ := hall
    have hx₀0 : x₀ ≠ 0 := by
      rintro rfl; exact ha (le_antisymm (by simpa using hx₀a) zero_le)
    have hvx₀ : V.1.valuation x₀ = a := by
      have h1 := hU x₀ hx₀ hx₀0
      rw [Finset.mem_insert] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd (hlt _ h1) (not_lt.2 hx₀a)
    have hle : U ≤ U' ⊔ Submodule.span k {x₀} := by
      intro y hy
      by_cases hya : V.1.valuation y < a
      · exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hy, hya⟩)
      have hy0 : y ≠ 0 := by
        rintro rfl; exact hya (by simp [zero_lt_iff.2 ha])
      have hvy : V.1.valuation y = V.1.valuation x₀ := by
        rw [hvx₀]
        have h1 := hU y hy hy0
        rw [Finset.mem_insert] at h1
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd (hlt _ h1) hya
      obtain ⟨c, hc⟩ := degreeOnePlaceValue_res₂ V hdeg hx₀0 hvy
      have hmem : y - c • x₀ ∈ U' := by
        refine Submodule.mem_inf.2 ⟨U.sub_mem hy (U.smul_mem c hx₀), ?_⟩
        show V.1.valuation (y - c • x₀) < a
        rw [Algebra.smul_def, ← hvx₀]; exact hc
      have : y = (y - c • x₀) + c • x₀ := by abel
      rw [this]
      exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x₀))
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank U' (Submodule.span k {x₀})
    have h3 : Module.finrank k (Submodule.span k {x₀}) = 1 := finrank_span_singleton hx₀0
    omega

theorem degreeOnePlaceValue_exists (V : HPlace k F) (hdeg : V.deg = 1) (U : Submodule k F)
    [FiniteDimensional k U] : ∃ A : Finset (V.1.ValueGroup)ˣ, A.card = Module.finrank k U ∧
      ∀ a ∈ A, ∃ x ∈ U, x ≠ 0 ∧ V.1.valuation x = a := by
  classical
  set T : Set (V.1.ValueGroup)ˣ := {a | ∃ x ∈ U, x ≠ 0 ∧ V.1.valuation x = a} with hT
  by_cases hTf : T.Finite
  · have hc := degreeOnePlaceValue_count V hdeg (hTf.toFinset.image Units.val) U inferInstance (by
      intro x hx h
      rw [Finset.mem_image]
      refine ⟨Units.mk0 _ ((Valuation.ne_zero_iff _).2 h), ?_, rfl⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨x, hx, h, rfl⟩)
    have hc2 := le_trans hc Finset.card_image_le
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hc2
    refine ⟨A, hAc, fun a ha => ?_⟩
    have := hA ha
    rw [Set.Finite.mem_toFinset] at this
    exact this
  · obtain ⟨A, hA, hAc⟩ := Set.Infinite.exists_subset_card_eq hTf (Module.finrank k U)
    exact ⟨A, hAc, fun a ha => hA ha⟩

end Y
end PadicSections
