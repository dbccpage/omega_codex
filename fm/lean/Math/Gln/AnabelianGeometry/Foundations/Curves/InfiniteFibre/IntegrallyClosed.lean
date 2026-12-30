import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.GenericPointsIndependent
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.FreePointsIntersection
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.ValueCriterion

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section FiB

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem ClosedFieldValuationLemmas.exists_closure_point_field_over (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) (hL : Algebra.trdeg K L < Cardinal.aleph0) (P : C.CurvePlace₂) :
    ∃ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' ∧ C.ptF L P ≤ L' ∧
      ∀ a ∈ L', IsAlgebraic (C.ptF L P) a := by
  have hC0 := c0_of p K k Ω hp hU
  have htr := trdeg_pointField_lt_aleph0 gn_holds₃ genericValuesStatement_holds hp hU C hC L hL P
  obtain ⟨L', hL', hle, halg⟩ := hC0.2.2.1 _ _ htr htr
  exact ⟨L', hL', le_sup_left.trans hle, fun a ha => AlgebraicAscentPullback.alg_up (sup_le le_rfl le_rfl) (halg a ha)⟩

theorem ClosedFieldValuationLemmas.fieldOfDefinition_le_of_fixed (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {X : T.M} (hX : T.IsFixedOverSubfield L X) : T.fl X ≤ L := by
  intro c hc
  refine ((PadicSections.G.Products₂.c0 p K k Ω hp hU).2.1 L hL).2 c fun σ hσ => ?_
  have h0 : σ • X - X ∈ T.Λ := by rw [hX σ hσ, sub_self]; exact T.Λ.zero_mem
  exact hT.o5f X σ h0 c hc

theorem ClosedFieldValuationLemmas.definitionField_add_le_sup {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (a b : T.M) :
    T.fl (a + b) ≤ T.fl a ⊔ T.fl b := by
  have h1 : T.fl (a - -b) ≤ T.fl a ⊔ T.fl (-b) := hT.o5d a (-b)
  have h2 : T.fl (0 - b) ≤ T.fl 0 ⊔ T.fl b := hT.o5d 0 b
  have h3 : T.fl (0 : T.M) = ⊥ := hT.o5c 0 T.Λ.zero_mem
  rw [zero_sub, h3, bot_sup_eq] at h2
  rw [sub_neg_eq_add] at h1
  exact h1.trans (sup_le_sup_left h2 _)

theorem ClosedFieldValuationLemmas.poles (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (f : C.F) :
    {W : C.CurvePlace₂ | f ∉ W.1}.Finite := by
  have : IsAlgClosed Ω := hU.2.2.1
  by_cases hf : f = 0
  · subst hf; exact Set.finite_empty.subset fun W hW => hW W.1.zero_mem
  have hbase := PadicSections.V.CBaseT_base Ω C.F hC.1
  obtain ⟨D, hD⟩ := hbase.2.2.1 f hf
  refine (D.support.finite_toSet).subset fun W hW => ?_
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  apply hW
  obtain ⟨t, ht⟩ := hbase.2.1 W
  have := hD W t ht
  rw [h0, zpow_zero] at this
  exact (W.1.valuation_le_one_iff f).mp this.le

theorem ClosedFieldValuationLemmas.to_eq {s : Sp Ω} {a b b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a b') : b = b' := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  rw [← e1, ← e2]

theorem ClosedFieldValuationLemmas.unit_false {s : Sp Ω} {a a' b' : Ω} (h : s.SpecializesTo₂ a 0) (h' : s.SpecializesTo₂ a' b')
    (e : a * a' = 1) : False := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  have hm : s.ρ (⟨a, h1⟩ * ⟨a', h2⟩) = 1 := by
    have : (⟨a, h1⟩ * ⟨a', h2⟩ : s.w) = 1 := Subtype.ext e
    rw [this, map_one]
  rw [map_mul, e1, zero_mul] at hm
  exact zero_ne_one hm

theorem ClosedFieldValuationLemmas.placeValue_zero₃ (C : Cv K Ω) (V : C.CurvePlace₂) : C.vl V 0 = 0 := by
  apply Cv.placeValue_eq_of_valuation_sub_lt_one
  rw [map_zero, sub_zero, map_zero]; exact zero_lt_one

theorem ClosedFieldValuationLemmas.placeValue_one₅ (C : Cv K Ω) (V : C.CurvePlace₂) : C.vl V 1 = 1 := by
  apply Cv.placeValue_eq_of_valuation_sub_lt_one
  rw [map_one, sub_self, map_zero]; exact zero_lt_one

theorem ClosedFieldValuationLemmas.mem_valuationSubring_of_monic_root₆ (w : ValuationSubring Ω) {M : IntermediateField K Ω} {a : Ω}
    {q : Polynomial M} (hm : q.Monic) (hq : Polynomial.aeval a q = 0)
    (hc : ∀ i, ((q.coeff i : M) : Ω) ∈ w) : a ∈ w := by
  by_contra ha
  have hv : 1 < w.valuation a := by
    rw [← not_le]; exact fun h => ha ((w.valuation_le_one_iff a).mp h)
  by_cases hn : q.natDegree = 0
  · rw [Polynomial.Monic.natDegree_eq_zero hm] at hn
    rw [hn, map_one] at hq
    exact one_ne_zero hq
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul,
    add_eq_zero_iff_neg_eq] at hq
  apply_fun w.valuation at hq
  rw [Valuation.map_neg] at hq
  refine ne_of_lt (Valuation.map_sum_lt _ ?_ ?_) hq
  · rw [map_pow]
    exact (pow_pos (zero_lt_one.trans hv) _).ne'
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Algebra.smul_def, map_mul, map_pow, map_pow]
    have h1 : w.valuation (algebraMap M Ω (q.coeff i)) ≤ 1 := (w.valuation_le_one_iff _).mpr (hc i)
    exact mul_lt_of_le_one_of_lt h1 (pow_lt_pow_right₀ hv hi)

end FiB

end PadicSections.G.Mv
