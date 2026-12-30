import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.InertiaClusterPoint
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE IsCompactTestForm TestFunctionFixedPoints
theorem aeval_eq_zero_iff_below_valuation_lt_one {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : FunctionFieldLanglands.CoordinateChart K} {S : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S) {s z} (hz : ValuationLiesOverPoint C s z) (P : MvPolynomial (Fin C.m) ka) :
    aeval z P = 0 ↔ (below s).valuation (aeval C.t P) < 1 := by
  obtain ⟨l, h1, h2⟩ := Nat.exists_infinite_primes (C.p + 1)
  have := Fact.mk h2
  have := Fact.mk h.1
  exact ev_zero (l := l) h (by omega) hz P
theorem cutE_holds : CutE := by
  intro ka K _ _ _ C S S₁ v₁ h h1 h0
  have := h.2.2.1
  have := Fact.mk h.1
  have hf := h.2.2.2.2.1.union h1
  obtain ⟨v, hv0, hv⟩ := vanish h _ hf
  refine ⟨(S ∪ S₁) ∪ {V | V.valuation (aeval C.t (v₁ * v)) ≠ 1}, v₁ * v, Set.subset_union_left,
    hf.union (fin_ne h.2.2.2.1 (by rw [map_mul]; exact mul_ne_zero h0 hv0)), dvd_mul_right _ _, fun s z hz => ?_⟩
  rw [Ne, aeval_eq_zero_iff_below_valuation_lt_one h hz]
  have hm := fun P : MvPolynomial (Fin C.m) ka => ((below s).valuation_le_one_iff _).2 (ev_mem _ _ (t_mem hz) P)
  refine not_congr ⟨fun e => Or.inr e.ne, ?_⟩
  rintro (e | e)
  · rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' (hm _)).trans_lt (hv _ e (CapGL1AConvA.below_ne_top s hz.1) (t_mem hz))
  · exact lt_of_le_of_ne (hm _) e
theorem dic_of_equidistributionPlaceCorrespondence (h2 : EquidistributionPlaceCorrespondence) : CurveAsChartDictionary := by
  intro ka kb ka' K _ _ _ _ _ _ _ _ _ _ C S j c h hc hr
  obtain ⟨A, i1, i2, i3, t, i, a1, a2, a3, a4, a5, a6⟩ := h2 ka kb ka' K C S j c h hc hr
  refine ⟨A, i1, i2, i3, t, i, a1, a2, a3, a4, fun S₁ a₁ b1 b2 => ?_⟩
  obtain ⟨v₁, c1, c2⟩ := a5 a₁ b2
  obtain ⟨S', v, d1, d2, d3, d4⟩ := cutE_holds ka K C S S₁ v₁ h b1 c1
  exact ⟨S', _, d1, d2, c2.trans (map_dvd (eval₂Hom _ t) d3), a6 S' v _ (Set.subset_union_left.trans d1) d2 d4 rfl⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
