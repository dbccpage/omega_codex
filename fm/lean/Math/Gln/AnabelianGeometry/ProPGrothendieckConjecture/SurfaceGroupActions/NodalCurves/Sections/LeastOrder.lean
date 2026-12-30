import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k]

def leastSectionOrderAt (X : NodalCurve k) (w : X.Pt) : ℤ := if ∃ η, X.nd η = w ∧ ¬ X.G.Br η then -1 else 0

theorem sy_cb_eq_sum {h n : ℕ} (γ : Fin n → Ix h → k) (a : Fin n → k) (α : Ix h → k) :
    sy (cb γ a) α = ∑ j, a j * sy (γ j) α := by
  simp only [sy, cb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem sy_add_smul_right₂ {h : ℕ} (n a b : Ix h → k) (t : k) : sy n (a + t • b) = sy n a + t * sy n b := by
  simp only [sy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mem_sections_iff_exists_combination {X : NodalCurve k} {h : ℕ} {ω : Fin h → X.Fn} (hω : NodalCurve.FormTupleCondition ω) (f : X.Fn) :
    f ∈ X.W ↔ ∃ a : Fin h → k, ∑ j, a j • ω j = f := by
  rw [← hω.2, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]

variable [CharZero k] [IsAlgClosed k]

theorem leastSectionOrderAt_le_ordw (hF : FlowExistence) (hG : DualisingSheafSections) {X : NodalCurve k} (w : X.Pt) {f : X.Fn} (hf : f ∈ X.W) :
    f w.1 = 0 ∨ leastSectionOrderAt X w ≤ formOrder₂ w.2 (f w.1) := by
  obtain ⟨-, g2, g3, -⟩ := hG k X
  have h1 := hf.1 w
  unfold leastSectionOrderAt
  unfold NodalCurve.lo at h1
  by_cases hw : w ∈ Set.range X.nd
  · split_ifs with hb
    · rw [if_pos hw] at h1
      exact h1.imp id fun h => by omega
    · obtain ⟨η, rfl⟩ := hw
      have hb' : X.G.Br η := by_contra fun hn => hb ⟨η, rfl, hn⟩
      have h2 := ((hF X.G k).1 η).mp hb' _ ((g2 _).mpr ⟨f, hf, rfl⟩)
      have h3 := (g3 f hf η).mpr h2
      unfold NodalCurve.NodalVanishesAt NodalCurve.lo at h3
      rw [if_pos ⟨η, rfl⟩] at h3
      exact h3.imp id fun h => by omega
  · rw [if_neg hw] at h1
    rw [if_neg fun ⟨η, h, _⟩ => hw ⟨η, h⟩]
    exact h1.imp id fun h => by omega

theorem exists_section_ordw_eq_leastSectionOrderAt (hF : FlowExistence) (hG : DualisingSheafSections) (hB : NoBasePoint) {X : NodalCurve k} (w : X.Pt) (hw : X.G.GraphVertexCondition w.1) :
    ∃ g ∈ X.W, g w.1 ≠ 0 ∧ formOrder₂ w.2 (g w.1) = leastSectionOrderAt X w := by
  by_cases hb : ∃ η, X.nd η = w ∧ ¬ X.G.Br η
  · obtain ⟨-, g2, g3, -⟩ := hG k X
    have hm : leastSectionOrderAt X w = -1 := if_pos hb
    obtain ⟨η, rfl, hη⟩ := hb
    rw [(hF X.G k).1 η] at hη
    push Not at hη
    obtain ⟨a, ha, h0⟩ := hη
    obtain ⟨f, hf, rfl⟩ := (g2 a).mp ha
    have h3 := mt (g3 f hf η).mp h0
    have h4 := leastSectionOrderAt_le_ordw hF hG (X.nd η) hf
    unfold NodalCurve.NodalVanishesAt NodalCurve.lo at h3
    rw [if_pos ⟨η, rfl⟩] at h3
    push Not at h3
    refine ⟨f, hf, h3.1, ?_⟩
    have := h4.resolve_left h3.1
    have := h3.2
    omega
  · have hm : leastSectionOrderAt X w = 0 := if_neg hb
    rw [hm]
    exact hB k X w hw fun η h => by_contra fun hn => hb ⟨η, h, hn⟩

theorem ord_div_eq_ordw_sub_ordw {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) {f g : M.F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord P (f / g) = formOrder₂ P f - formOrder₂ P g := by
  rw [ord_div P hf hg, ordw_eq_ord_add_ordw_one P hf, ordw_eq_ord_add_ordw_one P hg]; ring

theorem exists_linearForm_leastSectionOrderAt (hF : FlowExistence) (hG : DualisingSheafSections) (hB : NoBasePoint) {X : NodalCurve k} {h : ℕ} {ω : Fin h → X.Fn} (hω : NodalCurve.FormTupleCondition ω) (w : X.Pt)
    (hw : X.G.GraphVertexCondition w.1) : ∃ l : Fin h → k, l ≠ 0 ∧ ∀ a : Fin h → k, ∑ j, l j * a j ≠ 0 ↔
      (∑ j, a j • ω j) w.1 ≠ 0 ∧ formOrder₂ w.2 ((∑ j, a j • ω j) w.1) = leastSectionOrderAt X w := by
  obtain ⟨g, hg, g0, g1⟩ := exists_section_ordw_eq_leastSectionOrderAt hF hG hB w hw
  have hm : ∀ j, ω j w.1 / g w.1 ∈ w.2.1 := fun j => by
    have hj : ω j ∈ X.W := by rw [← hω.2]; exact Submodule.subset_span ⟨j, rfl⟩
    by_cases h0 : ω j w.1 = 0
    · rw [h0, zero_div]; exact zero_mem _
    · have := (leastSectionOrderAt_le_ordw hF hG w hj).resolve_left h0
      rw [mem_iff_ord, ord_div_eq_ordw_sub_ordw _ h0 g0]; omega
  have key : ∀ a : Fin h → k, ∑ j, CoordinatisedFunctionField.ev w.2 (ω j w.1 / g w.1) * a j ≠ 0 ↔
      (∑ j, a j • ω j) w.1 ≠ 0 ∧ formOrder₂ w.2 ((∑ j, a j • ω j) w.1) = leastSectionOrderAt X w := fun a => by
    have e : ∑ j, CoordinatisedFunctionField.ev w.2 (ω j w.1 / g w.1) * a j = CoordinatisedFunctionField.ev w.2 ((∑ j, a j • ω j) w.1 / g w.1) := by
      rw [Finset.sum_apply, Finset.sum_div]
      simp only [Pi.smul_apply, smul_div_assoc]
      rw [place_ev_sum₂ _ _ fun j _ => smul_mem_place _ _ (hm j)]
      exact Finset.sum_congr rfl fun j _ => by rw [place_ev_smul _ _ (hm j), mul_comm]
    rw [e, place_ev_ne_zero_iff]
    by_cases h0 : (∑ j, a j • ω j) w.1 = 0
    · simp [h0]
    · rw [ord_div_eq_ordw_sub_ordw _ h0 g0, g1, sub_eq_zero]
      simp only [ne_eq, div_eq_zero_iff, h0, g0, or_self]
  refine ⟨_, fun h0 => ?_, key⟩
  obtain ⟨a, rfl⟩ := (mem_sections_iff_exists_combination hω g).mp hg
  refine (key a).mpr ⟨g0, g1⟩ (Finset.sum_eq_zero fun j _ => ?_)
  rw [congrFun h0 j, Pi.zero_apply, zero_mul]

theorem exists_ne_zero_iff_ordw_eq_leastSectionOrderAt (hF : FlowExistence) (hG : DualisingSheafSections) (hB : NoBasePoint) {X : NodalCurve k} {h : ℕ} {ω : Fin h → X.Fn} (hω : NodalCurve.FormTupleCondition ω)
    {γ : Fin h → Ix h → k} (hγ : LinearIndependent k γ) (w : X.Pt) (hw : X.G.GraphVertexCondition w.1) :
    ∃ n : Ix h → k, n ≠ 0 ∧ ∀ α, sy n α ≠ 0 ↔
      (∑ j, sy (γ j) α • ω j) w.1 ≠ 0 ∧ formOrder₂ w.2 ((∑ j, sy (γ j) α • ω j) w.1) = leastSectionOrderAt X w := by
  obtain ⟨l, h0, hl⟩ := exists_linearForm_leastSectionOrderAt hF hG hB hω w hw
  refine ⟨cb γ l, fun h1 => h0 (funext (Fintype.linearIndependent_iff.mp hγ l h1)), fun α => ?_⟩
  rw [sy_cb_eq_sum, hl]

theorem finite_ordw_ne_zero {X : NodalCurve k} (f : X.Fn) : {w : X.Pt | formOrder₂ w.2 (f w.1) ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun v => (finite_support_ordw (k := k) (f v)).image (Sigma.mk v)).subset ?_
  rintro ⟨v, P⟩ hw
  exact Set.mem_iUnion.mpr ⟨v, P, hw, rfl⟩

end ProPGrothendieck.NodalCurveReduction
