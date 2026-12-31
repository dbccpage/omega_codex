import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k]

def sectionLeastOrder {X : NodalCurve k} (w : X.Pt) : ℤ := if ∃ η, X.nd η = w ∧ ¬ X.G.Br η then -1 else 0

theorem sectionLeastOrder_nonpos {X : NodalCurve k} (w : X.Pt) : sectionLeastOrder w ≤ 0 := by unfold sectionLeastOrder; split_ifs <;> omega

theorem sy_cb_left_eq_sum {h n : ℕ} (γ : Fin n → Ix h → k) (a : Fin n → k) (α : Ix h → k) :
    sy (cb γ a) α = ∑ j, sy (γ j) α * a j := by
  simp only [sy, cb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ge_mono₂ {h : ℕ} {A B : Set (Ix h → k)} (hA : VectorSetCondition A) (hAB : A ⊆ B) : VectorSetCondition B := by
  obtain ⟨N, h0, h1⟩ := hA
  refine ⟨N, h0, fun b hb => ?_⟩
  obtain ⟨N', h2, h3⟩ := h1 b hb
  exact ⟨N', h2, fun a ha => (h3 a ha).mono fun _ ht => hAB ht⟩

theorem cb_ne_zero_of_linearIndependent {h n : ℕ} {γ : Fin n → Ix h → k} (hγ : LinearIndependent k γ) {a : Fin n → k} (ha : a ≠ 0) : cb γ a ≠ 0 :=
  fun h0 => ha (funext (Fintype.linearIndependent_iff.mp hγ a h0))

theorem lg_cb_of_linearIndependent {h n m : ℕ} {γ : Fin n → Ix h → k} (hγ : LinearIndependent k γ) {y : Fin m → Fin n → k} (hy : HasOneQuadraticRelationHalfRank y) :
    HasOneQuadraticRelationHalfRank fun l => cb γ (y l) := by
  obtain ⟨h1, h2, c, h3, h4⟩ := hy
  refine ⟨fun j => cb_ne_zero_of_linearIndependent hγ (h1 j), ?_, c, h3, fun i l => ?_⟩
  · have hi : Function.Injective (Fintype.linearCombination k γ) := (injective_iff_map_eq_zero _).mpr fun a h0 => by_contra fun ha => cb_ne_zero_of_linearIndependent hγ ha h0
    have e : (Set.range fun l => cb γ (y l)) = Fintype.linearCombination k γ '' Set.range y := by
      rw [← Set.range_comp]; rfl
    rw [e, ← Submodule.map_span, ← (Submodule.equivMapOfInjective _ hi _).finrank_eq, h2]
  · have e : ∀ j, c j * cb γ (y j) i * cb γ (y j) l = ∑ a, ∑ b, γ a i * γ b l * (c j * y j a * y j b) := by
      intro j
      simp only [cb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.mul_sum, h4, mul_zero]

theorem finrank_span_le_finrank_span_combination {h n : ℕ} {γ : Fin n → Ix h → k} (hγ : LinearIndependent k γ) {F : Type} [AddCommGroup F] [Module k F] (g : Fin n → F) :
    Module.finrank k (Submodule.span k (Set.range g)) ≤ Module.finrank k (Submodule.span k (Set.range fun i => ∑ j, γ j i • g j)) := by
  have hi : Function.Injective (Fintype.linearCombination k γ) := (injective_iff_map_eq_zero _).mpr fun a h0 => by_contra fun ha => cb_ne_zero_of_linearIndependent hγ ha h0
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  have := Module.Finite.span_of_finite k (Set.finite_range fun i => ∑ j, γ j i • g j)
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨l, rfl⟩
  have h1 : ∀ j, ∑ i, γ j i * L (Pi.single i 1) l = if j = l then 1 else 0 := by
    intro j
    have h2 : L (γ j) = Pi.single j 1 := by simpa using LinearMap.congr_fun hL (Pi.single j 1)
    have h3 : γ j = ∑ i, γ j i • (Pi.single i 1 : Ix h → k) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [h3, map_sum] at h2
    simpa [Finset.sum_apply, Pi.single_apply, eq_comm] using congrFun h2 l
  have h2 : g l = ∑ i, L (Pi.single i 1) l • ∑ j, γ j i • g j := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, mul_comm (L _ l), h1]
    simp
  rw [h2]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem iterate_deriv_apply_component {X : NodalCurve k} (e : ℕ) (f : X.Fn) (v : X.V) : NodalCurve.d^[e] f v = (dx k (X.C v).F)^[e] (f v) := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

theorem iterate_dx_sum_smul {M : CoordinatisedFunctionField k} {n : ℕ} (e : ℕ) (a : Fin n → k) (g : Fin n → M.F) :
    (dx k M.F)^[e] (∑ j, a j • g j) = ∑ j, a j • (dx k M.F)^[e] (g j) := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [Function.iterate_succ_apply', ih, map_sum, Derivation.map_smul]

theorem mem_sections_iff_exists_basis_sum {X : NodalCurve k} {h : ℕ} {ω : Fin h → X.Fn} (hω : NodalCurve.FormTupleCondition ω) (f : X.Fn) : f ∈ X.W ↔ ∃ a : Fin h → k, ∑ j, a j • ω j = f := by
  rw [← hω.2, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]

theorem mem_W_of_bs {X : NodalCurve k} {h : ℕ} {ω : Fin h → X.Fn} (hω : NodalCurve.FormTupleCondition ω) (j : Fin h) : ω j ∈ X.W := by
  rw [← hω.2]; exact Submodule.subset_span ⟨j, rfl⟩

variable [CharZero k] [IsAlgClosed k]

theorem ordw_eq_ord_of_ordw_one_eq_zero {M : CoordinatisedFunctionField k} {P : M.FunctionFieldPlace} (hP : formOrder₂ P (1 : M.F) = 0) (f : M.F) : formOrder₂ P f = ord P f := by
  by_cases hf : f = 0
  · rw [hf, ordw_zero_eq_zero, ord_zero]
  · rw [ordw_eq_ord_add_ordw_one P hf, hP, add_zero]

theorem iterate_deriv_mem_place {M : CoordinatisedFunctionField k} {P : M.FunctionFieldPlace} (hP : formOrder₂ P (1 : M.F) = 0) {f : M.F} (hf : f ∈ P.1) (e : ℕ) : (dx k M.F)^[e] f ∈ P.1 := by
  induction e with
  | zero => exact hf
  | succ e ih =>
    rw [Function.iterate_succ_apply', mem_iff_ord, ← ordw_eq_ord_of_ordw_one_eq_zero hP]
    exact ordw_dx_nonneg_of_mem P ih

theorem eval_place_sum_smul {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) {n : ℕ} (a : Fin n → k) {g : Fin n → M.F} (hg : ∀ j, g j ∈ P.1) :
    CoordinatisedFunctionField.ev P (∑ j, a j • g j) = ∑ j, a j * CoordinatisedFunctionField.ev P (g j) := by
  rw [place_ev_sum₂ P _ fun j _ => smul_mem_place P _ (hg j)]
  exact Finset.sum_congr rfl fun j _ => place_ev_smul P _ (hg j)

theorem eval_eq_zero_iff_ordw_ne_zero {M : CoordinatisedFunctionField k} {P : M.FunctionFieldPlace} (hP : formOrder₂ P (1 : M.F) = 0) {f : M.F} (h0 : f ≠ 0) : CoordinatisedFunctionField.ev P f = 0 ↔ formOrder₂ P f ≠ 0 := by
  rw [ordw_eq_ord_of_ordw_one_eq_zero hP, ← not_iff_not, ← Ne, place_ev_ne_zero_iff]; simp [h0]

theorem eval_and_deriv_eq_zero_iff_ordw_ne_zero_one {M : CoordinatisedFunctionField k} {P : M.FunctionFieldPlace} (hP : formOrder₂ P (1 : M.F) = 0) {f : M.F} (h0 : f ≠ 0) :
    CoordinatisedFunctionField.ev P f = 0 ∧ CoordinatisedFunctionField.ev P (dx k M.F f) = 0 ↔ formOrder₂ P f ≠ 0 ∧ formOrder₂ P f ≠ 1 := by
  rw [eval_eq_zero_iff_ordw_ne_zero hP h0]
  refine and_congr_right fun h1 => ?_
  rw [ordw_eq_ord_of_ordw_one_eq_zero hP] at h1
  obtain ⟨h2, h3⟩ := ordw_dx_eq_ord_sub_one P h1
  rw [eval_eq_zero_iff_ordw_ne_zero hP h2, h3, ordw_eq_ord_of_ordw_one_eq_zero hP]; omega

theorem sectionLeastOrder_le_ordw (hF : FlowExistence) (hG : DualisingSheafSections) {X : NodalCurve k} {f : X.Fn} (hf : f ∈ X.W) (w : X.Pt) : sectionLeastOrder w ≤ formOrder₂ w.2 (f w.1) := by
  obtain ⟨-, h2, h3, -⟩ := hG k X
  by_cases h0 : f w.1 = 0
  · rw [h0, ordw_zero_eq_zero]; exact sectionLeastOrder_nonpos w
  have h1 := (hf.1 w).resolve_left h0
  unfold sectionLeastOrder
  unfold NodalCurve.lo at h1
  split_ifs with h4
  · split_ifs at h1 <;> omega
  · split_ifs at h1 with h5
    · obtain ⟨η, rfl⟩ := h5
      have hb : X.G.Br η := by_contra fun hb => h4 ⟨η, rfl, hb⟩
      have := ((h3 f hf η).mpr (((hF X.G k).1 η).mp hb _ ((h2 _).mpr ⟨f, hf, rfl⟩))).resolve_left h0
      unfold NodalCurve.lo at this
      rw [if_pos ⟨η, rfl⟩] at this
      omega
    · omega

theorem exists_ordw_eq_sectionLeastOrder (hF : FlowExistence) (hG : DualisingSheafSections) (hN : NoBasePoint) {X : NodalCurve k} (w : X.Pt) (hw : X.G.GraphVertexCondition w.1) :
    ∃ f ∈ X.W, f w.1 ≠ 0 ∧ formOrder₂ w.2 (f w.1) = sectionLeastOrder w := by
  by_cases h4 : ∃ η, X.nd η = w ∧ ¬ X.G.Br η
  · obtain ⟨-, h2, h3, -⟩ := hG k X
    obtain ⟨η, rfl, hb⟩ := id h4
    rw [(hF X.G k).1 η] at hb
    push Not at hb
    obtain ⟨a, ha, h5⟩ := hb
    obtain ⟨f, hf, rfl⟩ := (h2 a).mp ha
    have h6 := mt (h3 f hf η).mp h5
    have h7 := sectionLeastOrder_le_ordw hF hG hf (X.nd η)
    unfold NodalCurve.NodalVanishesAt NodalCurve.lo at h6
    rw [if_pos ⟨η, rfl⟩, not_or] at h6
    unfold sectionLeastOrder at h7 ⊢
    rw [if_pos h4] at h7 ⊢
    exact ⟨f, hf, h6.1, by omega⟩
  · unfold sectionLeastOrder
    rw [if_neg h4]
    exact hN k X w hw fun η e => by_contra fun hb => h4 ⟨η, e, hb⟩

theorem exists_functional_ne_zero_iff_ordw_eq_sectionLeastOrder (hF : FlowExistence) (hG : DualisingSheafSections) (hN : NoBasePoint) {X : NodalCurve k} {h : ℕ} {ω : Fin h → X.Fn} (hω : NodalCurve.FormTupleCondition ω) (w : X.Pt) (hw : X.G.GraphVertexCondition w.1) :
    ∃ l : Fin h → k, l ≠ 0 ∧ ∀ a : Fin h → k, ∑ j, a j * l j ≠ 0 ↔ (∑ j, a j • ω j) w.1 ≠ 0 ∧ formOrder₂ w.2 ((∑ j, a j • ω j) w.1) = sectionLeastOrder w := by
  obtain ⟨g, hg, g0, g1⟩ := exists_ordw_eq_sectionLeastOrder hF hG hN w hw
  have ho : ∀ f : (X.C w.1).F, f ≠ 0 → ord w.2 (f / g w.1) = formOrder₂ w.2 f - sectionLeastOrder w := by
    intro f hf
    rw [ord_div _ hf g0, ← g1, ordw_eq_ord_add_ordw_one _ hf, ordw_eq_ord_add_ordw_one _ g0]; ring
  have hm : ∀ j, ω j w.1 / g w.1 ∈ w.2.1 := by
    intro j
    by_cases h0 : ω j w.1 = 0
    · rw [h0, zero_div]; exact zero_mem _
    · rw [mem_iff_ord, ho _ h0, sub_nonneg]; exact sectionLeastOrder_le_ordw hF hG (mem_W_of_bs hω j) w
  have key : ∀ a : Fin h → k, ∑ j, a j * CoordinatisedFunctionField.ev w.2 (ω j w.1 / g w.1) ≠ 0 ↔
      (∑ j, a j • ω j) w.1 ≠ 0 ∧ formOrder₂ w.2 ((∑ j, a j • ω j) w.1) = sectionLeastOrder w := by
    intro a
    have e : ∑ j, a j • (ω j w.1 / g w.1) = (∑ j, a j • ω j) w.1 / g w.1 := by
      simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_div, smul_div_assoc]
    rw [← eval_place_sum_smul w.2 a hm, e, place_ev_ne_zero_iff, div_ne_zero_iff, and_iff_left g0]
    exact and_congr_right fun h0 => by rw [ho _ h0, sub_eq_zero]
  refine ⟨_, fun h0 => ?_, key⟩
  obtain ⟨a, rfl⟩ := (mem_sections_iff_exists_basis_sum hω g).mp hg
  refine (key a).mpr ⟨g0, g1⟩ (Finset.sum_eq_zero fun j _ => ?_)
  rw [congrFun h0 j]; simp

theorem ordw_eq_sectionLeastOrder_of_dp_nonpos (hF : FlowExistence) (hG : DualisingSheafSections) {X : NodalCurve k} {f : X.Fn} (hf : f ∈ X.W) (w : X.Pt) (h0 : f w.1 ≠ 0) (hd : X.G.dp w.1 ≤ 0) :
    formOrder₂ w.2 (f w.1) = sectionLeastOrder w := by
  obtain ⟨v, Q⟩ := w
  let A : Set (X.C v).FunctionFieldPlace := {P | ∃ η, X.nd η = ⟨v, P⟩ ∧ ¬ X.G.Br η}
  have hi := sigma_mk_injective (β := fun v => (X.C v).FunctionFieldPlace) (i := v)
  have e : Sigma.mk v '' A = X.nd '' {η | X.G.s η = v ∧ ¬ X.G.Br η} := by
    ext z
    constructor
    · rintro ⟨P, ⟨η, h1, h2⟩, rfl⟩
      exact ⟨η, ⟨congrArg Sigma.fst h1, h2⟩, h1⟩
    · rintro ⟨η, ⟨h1, h2⟩, rfl⟩
      subst h1
      exact ⟨(X.nd η).2, ⟨η, rfl, h2⟩, rfl⟩
  have hA : A.Finite := Set.Finite.of_finite_image (e ▸ (Set.toFinite _).image _) hi.injOn
  have hc : A.ncard = {η | X.G.s η = v ∧ ¬ X.G.Br η}.ncard := by
    rw [← Set.ncard_image_of_injective A hi, e, Set.ncard_image_of_injective _ X.inj]; rfl
  have hs := finite_support_ordw (k := k) (f v)
  let T : Finset (X.C v).FunctionFieldPlace := insert Q (hA.toFinset ∪ hs.toFinset)
  have h1 : ∑ P ∈ T, formOrder₂ P (f v) = 2 * (gen k (X.C v).F : ℤ) - 2 := by
    rw [← ((rr (0 : Dv k (X.C v).F)).2.2.2 (f v) h0).2, finsum_eq_sum_of_support_subset]
    intro P hP
    simp only [T, Finset.coe_insert, Finset.coe_union, Set.Finite.coe_toFinset]
    exact Or.inr (Or.inr hP)
  have h2 : ∑ P ∈ T, sectionLeastOrder (⟨v, P⟩ : X.Pt) = -(A.ncard : ℤ) := by
    have : T.filter (fun P => ∃ η, X.nd η = ⟨v, P⟩ ∧ ¬ X.G.Br η) = hA.toFinset := by
      ext P
      simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr (Or.inl h), h⟩⟩
    unfold sectionLeastOrder
    rw [← Finset.sum_filter, this, Set.ncard_eq_toFinset_card A hA]; simp
  have h3 : 2 * (gen k (X.C v).F : ℤ) - 2 + A.ncard ≤ 0 := by rw [hc]; exact hd
  have h4 : ∀ P ∈ T, sectionLeastOrder (⟨v, P⟩ : X.Pt) ≤ formOrder₂ P (f v) := fun P _ => sectionLeastOrder_le_ordw hF hG hf ⟨v, P⟩
  have h5 := Finset.sum_le_sum h4
  exact ((Finset.sum_eq_sum_iff_of_le h4).mp (by omega) Q (Finset.mem_insert_self _ _)).symm

end ProPGrothendieck.NodalCurveReduction
