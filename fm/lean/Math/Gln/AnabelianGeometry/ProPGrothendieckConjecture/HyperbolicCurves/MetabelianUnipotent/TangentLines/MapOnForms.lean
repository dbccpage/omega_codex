import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.GeometricAutomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.AutomorphismLimit

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q}
theorem exists_mem_range_qd_of_qd_smul (tg : A.IsProPGroupOfCurve₂) {L : Y.Q → ℂ_[p]} (w : A.HasWeight₂ ⊤ 1 L) {τ : Qb p} (t0 : τ ≠ 0) {V U W : A.P} (j : A.AreConjugatePlaces₂ ⊤ U W) {u} (h : A.IsBoundaryOfFourPointClass ⊤ ((τ : ℂ_[p]) • L) ![V, W, V, V] (τ * L u)) :
    ∃ c ∈ Set.range L, A.IsBoundaryOfFourPointClass ⊤ L ![V, U, V, V] c := by
  obtain ⟨a, ⟨m, -⟩, e⟩ := j
  refine ⟨_, ⟨u * A.π a, rfl⟩, nearOne_mono (nearOne_and (nearOne_and h (nearOne_res_smul_eq τ)) (nearOne_and (near_exists_galois_action_top tg) w.2)) fun s ⟨⟨q, f⟩, ⟨κ, k, _⟩, z⟩ g o => ?_⟩
  have b := k.2 a m
  have c := mul_mem b.1 (o 1).1.1
  have := q ![g 0, s * a * s⁻¹ * g 1 * a⁻¹, g 2, g 3] (Fin.forall_fin_succ.2 ⟨o 0, Fin.forall_fin_succ.2 ⟨⟨⟨mul_mem c (inv_mem m), trivial⟩, by
    have : s • U.1 = g 1 • U.1 := (o 1).2
    show s • W.1 = (s * a * s⁻¹ * g 1 * a⁻¹) • W.1
    simp only [← e, mul_smul, inv_smul_smul, ← this]⟩, Fin.forall_fin_two.2 ⟨o 2, o 3⟩⟩⟩)
  have d := fun a b => trivial_cocycle_map_mul w.1 (a := a) (b := b) trivial trivial
  simp only [Matrix.cons_val, Pi.smul_apply, smul_eq_mul, A.mp.mul _ c _ (inv_mem m), A.mp.mul _ b.1 _ (o 1).1.1, b.2.2, d, co_inv A.mp m, additive_cocycle_inv w.1 trivial, z κ k _ trivial, galois_smul_mul_padicComplex₂, f] at this
  rw [d, show ∀ x y : ℂ_[p], X.res s • (x + y) = X.res s • x + X.res s • y from smul_add _]
  exact mul_left_cancel₀ ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 t0) (by rw [← coe_Qb_eq_algebraMap]; linear_combination this)
theorem gd_of_valuation_le {G : X.Ω} (lw : A.Lw ⊤ G) (a : ∀ W w w', IsParameterWithDlog A.t A.B W w w' → ∃ H, A.Lw ⊤ H ∧ A.IsRegularAtPlace ⊤ H W ∧ W.valuation H ≤ W.valuation G)
    (b : ∀ W : A.P, X.ev W G = 0 → W.1.valuation (A.t - X.c (X.ev W A.t)) ≤ W.1.valuation G) : A.Gd ⊤ G := by
  refine ⟨lw, fun W w w' pm => ?_, fun W z => (b W z).antisymm' ?_⟩
  · obtain ⟨H, h, o, l⟩ := a W w w' pm
    have v := pl_of_pm_homomorphismSpace pm
    replace l := mul_le_mul_right l (W.valuation w')
    rw [← map_mul, ← map_mul] at l
    have q := lw.2.2 W w w' pm
    refine (o w w' pm).imp (fun o z => (((valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨(h.2.2 W w w' pm).1, o⟩).ge.trans l).not_gt ((ev_eq_zero_iff_valuation_lt_one v q.1).1 z))
      fun o => ⟨o.1, fun s k => ?_, q.2.resolve_left o.1, fun y a b => (o.2.2.2 y a b).trans l⟩
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 (mv_geo k)
    rw [map_mul, lw.1 s k]
    rcases pm with ⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [a1, a2]
  · obtain ⟨D, d⟩ := exists_derivation_parameter_eq_one ev_holds₂ Y.odd A.mp.rc.1
    simpa [derivationTaylorPolynomial, z] using taylorPoly_ord Y.odd A.mp.rc A.mp.ft W.2 D d 1 (fun s k => lw.1 s ⟨k, trivial⟩) (lw.2.1 W)
theorem valuation_eq_of_simple_zero {D : Derivation (Qb p) X.Ω X.Ω} (d : D A.t = 1) {G : X.Ω} (lw : A.Lw ⊤ G) {W : A.P} (z : X.ev W G = 0) (n : X.ev W (D G) ≠ 0) :
    W.1.valuation G = W.1.valuation (A.t - X.c (X.ev W A.t)) := by
  have o := taylorPoly_ord Y.odd A.mp.rc A.mp.ft W.2 D d 2 (fun s k => lw.1 s ⟨k, trivial⟩) (lw.2.1 W)
  have q : W.1.valuation (X.c (X.ev W (D G)) * (A.t - X.c (X.ev W A.t))) = W.1.valuation (A.t - X.c (X.ev W A.t)) := by
    rw [map_mul, valuation_c_eq_one W.2.1 n, one_mul]
  refine (Valuation.map_eq_of_sub_lt _ (q ▸ lt_of_le_of_lt (by simpa [derivationTaylorPolynomial, Finset.sum_range_succ, z] using o) ?_)).trans q
  exact pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ A.mp.rc.1 _))) (valuation_sub_placeValue_lt_one W.2.1 W.2.2.1) one_lt_two
theorem ev_sum_mul {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {n : ℕ} {f H : Fin n → X.Ω} (a : ∀ r, f r ∈ V) (b : ∀ r, H r ∈ V) : X.ev V (∑ r, f r * H r) = ∑ r, X.ev V (f r) * X.ev V (H r) :=
  (place_ev_sum v _ _ fun r _ => mul_mem (a r) (b r)).trans (Finset.sum_congr rfl fun r _ => place_ev_mul v (a r) (b r))
theorem valuation_le_moving_form {n : ℕ} {f H : Fin n → X.Ω} (lf : LinearIndependent (Qb p) f) (li : LinearIndependent (Qb p) H) (lo : ∀ r, H r ∈ A.LayerFunctionSet ⊤) {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W) (r : Fin n) :
    ∀ᶠ (V : A.P) in A.𝓩, ∀ s ∈ A.J, (s • W).valuation (H r) ≤ (s • W).valuation (∑ r, X.ev V (f r) • H r) := by
  have : Nonempty (Fin n) := ⟨r⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => W.valuation (H i)
  have o := li.ne_zero j
  have m : ∀ i, H i / H j ∈ W := fun i => (W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (hj i) zero_le)
  refine ((eventually_all.2 fun r => eventually_places_of_eventually_cofinite (eventually_cofinite_mem_of_mem_PP A.mp.rc.1 (f r))).and ((neBot_and_eventually_eval_ne_zero Y.odd).2 _ fun z => by
    simpa [o, placeValue_one v] using Fintype.linearIndependent_iff.1 lf (fun i => X.ev W (H i / H j)) z j)).mono fun V k s c => ?_
  have v' := Pl_smul_valuationSubring v s
  have fx : ∀ i, H i / H j ∈ A.LayerFunctionSet ⊤ := fun i g q => by rw [map_div₀, lo i g q, lo j g q]
  have m' : ∀ i, H i / H j ∈ s • W := fun i => fx i s ⟨c, trivial⟩ ▸ apply_mem_smul_valuationSubring_iff.2 (m i)
  have u := (valuation_eq_one_iff_mem_and_ev_ne_zero v').2 ⟨(sum_smul_mem_and_eval_sum v' (fun r => X.ev V (f r)) m').1, fun z => k.2 (by
    simpa only [(sum_smul_mem_and_eval_sum v' _ m').2, (sum_smul_mem_and_eval_sum V.2.1 _ k.1).2, fun i => eval_smul_eq_of_mem_fibreSums (O := ⊤) ⟨c, trivial⟩ (fx i) W, mul_comm] using z)⟩
  have e : ∑ i, X.ev V (f i) • H i = H j * ∑ i, X.ev V (f i) • (H i / H j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, mul_div_cancel₀ _ o]
  rw [e, map_mul, u, mul_one, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 o)), ← map_div₀]
  exact (ValuationSubring.valuation_le_one_iff _ _).2 (m' r)
theorem exists_linear_map_on_forms (tg : A.IsProPGroupOfCurve₂) {ξ : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (h : isWeightPreservingLinear A A ξ) : (∀ G, A.Lw ⊤ G → ∃ l, A.HasWeight₂ ⊤ 1 l ∧ ∀ V, A.bz 1 l V = X.ev V G) ∧ (∃ S : Submodule (Qb p) X.Ω, ∀ G, A.Lw ⊤ G ↔ G ∈ S) ∧
    ∃ Ξ : X.Ω →ₗ[Qb p] X.Ω, ∀ G, A.Lw ⊤ G → A.Lw ⊤ (Ξ G) ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (∀ V, A.bz 1 l V = X.ev V G) → ∀ V, A.bz 1 (ξ l) V = X.ev V (Ξ G) := by
  obtain ⟨n, l, g, li, sp, hl, rt, dc⟩ := exists_coeffs_formValue_weightPreserving A tg
  choose M hM using fun i => rt _ (h.2 1 _ (hl i).1)
  obtain ⟨Ξ, hΞ⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr (Qb p) fun i => ∑ j, M i j • g j)
  replace hΞ : ∀ i, Ξ (g i) = ∑ j, M i j • g j := fun i => by simpa [Module.Basis.span_apply, Finsupp.single_apply] using LinearMap.congr_fun hΞ (Module.Basis.span li i)
  have lx : ∀ i, A.Lw ⊤ (Ξ (g i)) := fun i => (sp _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (hΞ i).symm⟩)
  refine ⟨fun G m => ?_, ⟨_, sp⟩, Ξ, fun G m => ?_⟩ <;> obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 m)
  · exact ⟨_, wv_sum_and_bz_sum_eq_ev_sum hl b⟩
  simp only [map_sum, map_smul]
  refine ⟨(sp _).2 (sum_mem fun i _ => Submodule.smul_mem _ _ ((sp _).1 (lx i))), fun c z e V => ?_⟩
  obtain ⟨b', k⟩ := dc c z
  obtain rfl : b' = fun i => (b i : ℂ_[p]) := funext fun i => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun φ =>
    Fintype.linearIndependent_iff.1 li (fun i => φ (b' i - b i)) (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ Y.odd A.mp.rc.1 A.mp.rc.2.1 fun W w => by
      have := congrArg φ (sub_eq_zero.2 ((k Y A id tg ⟨fun _ _ _ _ _ => rfl, fun _ _ => id⟩ ⟨W, w⟩).symm.trans (e _)))
      have m := fun i => (hl i).2.1.2.1 ⟨W, w⟩
      simp only [id, (hl _).2.2, (sum_smul_mem_and_eval_sum w.1 _ m).2, coe_Qb_eq_algebraMap, map_sum (algebraMap _ _), map_mul, ← Finset.sum_sub_distrib, ← sub_mul] at this ⊢
      rw [map_sum, map_zero] at this
      exact (Finset.sum_congr rfl fun i _ => by rw [mul_comm (_ - _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]).trans this) i)
  rw [k Y A ξ tg h, (sum_smul_mem_and_eval_sum V.2.1 _ fun i => (lx i).2.1 V).2]
  simp only [hM, hΞ, (wv_sum_and_bz_sum_eq_ev_sum hl _).2]
  simp only [coe_Qb_eq_algebraMap, map_sum, map_mul]
end ProPGrothendieck.HyperbolicCurves
