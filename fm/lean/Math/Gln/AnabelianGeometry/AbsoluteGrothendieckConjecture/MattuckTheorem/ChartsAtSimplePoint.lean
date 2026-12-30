import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.LocalRing.Main
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord)
noncomputable section

theorem exists_hasStrictFDerivAt_evalEval {K : Type} [NontriviallyNormedField K] (p : K[X][X]) (v : K × K) : ∃ L : K × K →L[K] K,
    HasStrictFDerivAt (fun w : K × K => p.evalEval w.1 w.2) L v ∧ L (0, 1) = (derivative p).evalEval v.1 v.2 := by
  induction p using Polynomial.induction_on with
  | C c =>
    refine ⟨_, ((c.hasStrictDerivAt v.1).hasStrictFDerivAt.comp v hasStrictFDerivAt_fst).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [evalEval_C]), by simp⟩
  | add p q hp hq =>
    obtain ⟨L, h1, h2⟩ := hp
    obtain ⟨L', h3, h4⟩ := hq
    refine ⟨L + L', (h1.add h3).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [evalEval_add]), ?_⟩
    rw [_root_.add_apply, h2, h4, derivative_add, evalEval_add]
  | monomial n c h =>
    obtain ⟨L, h1, h2⟩ := h
    refine ⟨_, (h1.mul hasStrictFDerivAt_snd).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_), ?_⟩
    · rw [pow_succ, ← mul_assoc]
      simp only [Pi.mul_apply, evalEval_mul, evalEval_X]
    · rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, evalEval_add, evalEval_mul _ _ _ X, evalEval_X,
        ← h2]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      ring

theorem exists_implicit_function_evalEval {K : Type} [NontriviallyNormedField K] [CompleteSpace K] (G : K[X][X]) (h0 : G.evalEval 0 0 = 0)
    (h1 : (derivative G).evalEval 0 0 ≠ 0) : ∃ β : K → K, β 0 = 0 ∧
      (∀ p : K[X][X], ∃ d : K, HasStrictDerivAt (fun a : K => p.evalEval a (β a)) d 0) ∧
      (∀ᶠ a : K in 𝓝 0, G.evalEval a (β a) = 0) ∧ ∀ᶠ v : K × K in 𝓝 0,
        (G.evalEval v.1 v.2 = 0 → β v.1 = v.2) ∧ (derivative G).evalEval v.1 v.2 ≠ 0 := by
  obtain ⟨L, h2, h3⟩ := exists_hasStrictFDerivAt_evalEval G 0
  have h4 : (L ∘L ContinuousLinearMap.inr K K K).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut K (Units.mk0 _ h1), ?_⟩
    ext
    simpa using h3.symm
  have h5 := h2.eventually_apply_eq_iff_implicitFunctionOfProdDomain h4
  have h6 : h2.implicitFunctionOfProdDomain h4 0 = 0 := h5.self_of_nhds.1 rfl
  refine ⟨h2.implicitFunctionOfProdDomain h4, h6, fun p => ?_, ?_, ?_⟩
  · obtain ⟨L', h7, -⟩ := exists_hasStrictFDerivAt_evalEval p (0, h2.implicitFunctionOfProdDomain h4 0)
    exact ⟨_, (h7.comp (0 : K) ((hasStrictFDerivAt_id (0 : K)).prodMk
      (h2.hasStrictFDerivAt_implicitFunctionOfProdDomain h4))).hasStrictDerivAt⟩
  · filter_upwards [h2.eventually_apply_implicitFunctionOfProdDomain h4] with a ha using ha.trans h0
  · obtain ⟨L', h7, -⟩ := exists_hasStrictFDerivAt_evalEval (derivative G) 0
    filter_upwards [h5, h7.continuousAt.eventually_ne h1] with v e1 e2 using ⟨fun e => e1.1 (e.trans h0.symm), e2⟩

variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  (X : Cv C)

theorem placeChartsExist_holds : PlaceChartsExist X := by
  classical
  intro Z u y h
  obtain ⟨G, h0, hG, hex, hW⟩ := local_ring_at_simple_point X Z u y h
  have hz : ∀ (W : Place C X.F) (a b : C), Val W u a → Val W y b → G.evalEval a b = 0 := fun W a b hu hy =>
    place_val_unique₃ (lc_val hu hy G) ((hG G).2 dvd_rfl ▸ place_val_zero W)
  obtain ⟨β, b0, b1, b2, b3⟩ := exists_implicit_function_evalEval G (hz Z 0 0 h.u0 h.y0) h0
  obtain ⟨pl, hpl⟩ : ∃ pl : C → Place C X.F, ∀ a : C, G.evalEval a (β a) = 0 → Val (pl a) u a ∧ Val (pl a) y (β a) := by
    refine ⟨fun a => if e : G.evalEval a (β a) = 0 then (hex a _ e).choose else Z, fun a e => ?_⟩
    simp only [dif_pos e]
    exact (hex a _ e).choose_spec
  obtain ⟨z1, z2, z3⟩ := (hW Z 0 0 h.u0 h.y0).2 h0
  have p0 : pl 0 = Z := z3 _ (hpl 0 b2.self_of_nhds).1 (by
    have e := (hpl 0 b2.self_of_nhds).2
    rwa [b0] at e)
  have reg : ∀ f ∈ Z.1, (∀ᶠ a : C in 𝓝 0, f ∈ (pl a).1) ∧
      ∃ d : C, HasStrictDerivAt (fun a : C => vl (pl a) f) d 0 := by
    intro f hf
    obtain ⟨p, q, e1, e2⟩ := z1 f hf
    obtain ⟨d, e3⟩ := b1 p
    obtain ⟨d', e4⟩ := b1 q
    have e5 : q.evalEval 0 (β 0) ≠ 0 := b0.symm ▸ e1
    have e6 : ∀ᶠ a : C in 𝓝 0, Val (pl a) f (p.evalEval a (β a) / q.evalEval a (β a)) := by
      filter_upwards [b2, e4.hasDerivAt.continuousAt.eventually_ne e5] with a e7 e8
      obtain ⟨e9, e10⟩ := hpl a e7
      have e11 := place_val_mul₃ (lc_val e9 e10 p) (place_val_inv₂ (lc_val e9 e10 q) e8)
      rwa [← e2, mul_inv_cancel_right₀ (ne_zero_and_ord_eq_zero_of_val_ne_zero (lc_val e9 e10 q) e8).1, ← div_eq_mul_inv] at e11
    exact ⟨e6.mono fun a e => mem_place_of_val₈ e, _,
      (e3.div e4 e5).congr_of_eventuallyEq (e6.mono fun a e => (vl_eq_of_val e).symm)⟩
  refine ⟨pl, p0, p0 ▸ h.y0, b2.mono fun a e => (hpl a e).1, fun f hf => ?_, ?_⟩
  · rw [p0] at hf ⊢
    refine ⟨(reg f hf).1, ?_⟩
    by_cases ho : ord Z f = 1
    · rw [map_zero, sub_zero] at z2
      have f0 : f ≠ 0 := by
        rintro rfl
        rw [FunctionFieldAdelesRiemannRoch.ord_zero] at ho
        exact zero_ne_one ho
      have e1 : ord Z (f / u) = 0 := by rw [FunctionFieldAdelesRiemannRoch.ord_div Z f0 h.ne, ho, z2, sub_self]
      have e2 : f / u ∈ Z.1 := (FunctionFieldAdelesRiemannRoch.mem_iff_ord Z _).2 e1.ge
      obtain ⟨e3, d, e4⟩ := reg _ e2
      refine ⟨_, ((hasStrictDerivAt_id (0 : C)).mul e4).congr_of_eventuallyEq ?_, fun _ e => ?_⟩
      · filter_upwards [b2, e3] with a e5 e6
        have e7 := place_val_mul₃ (hpl a e5).1 (val_vl_of_mem e6)
        rw [mul_div_cancel₀ _ h.ne] at e7
        exact (vl_eq_of_val e7).symm
      · simp only [id, one_mul, zero_mul, add_zero, p0] at e
        have e7 := val_vl_of_mem e2
        rw [e, place_val_zero_iff, e1] at e7
        exact e7.elim (div_ne_zero f0 h.ne) (by omega)
    · obtain ⟨d, e⟩ := (reg f hf).2
      exact ⟨d, e, fun e' => absurd e' ho⟩
  · obtain ⟨δ, d0, d1⟩ := Metric.eventually_nhds_iff.1 b3
    refine ⟨δ, d0, fun W a b hu hy ha hb => ?_⟩
    obtain ⟨e1, e2⟩ := @d1 (a, b) (by rw [dist_zero_right, Prod.norm_def]; exact max_lt ha hb)
    have e3 := hz W a b hu hy
    have e4 : β a = b := e1 e3
    obtain ⟨e5, e6⟩ := hpl a (e4.symm ▸ e3)
    exact (((hW W a b hu hy).2 e2).2.2 _ e5 (e4 ▸ e6)).symm

end
end AbsoluteGrothendieck.CurvePlaceCharts
