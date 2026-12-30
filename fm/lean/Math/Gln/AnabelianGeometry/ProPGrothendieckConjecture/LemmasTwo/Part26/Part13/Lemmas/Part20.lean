import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MotivicMarkedExtensions.T1.H ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem exists_approx_regular_of_simple_poles {F : Type} [Field F] [Algebra (Qb p) F] {u r : F} (ut : Transcendental (Qb p) u) (m : r ∈ (Qb p)⟮u⟯) {ε : ℝ} (e0 : 0 ≤ ε) (h : ∀ V (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖c‖ ≤ 1 → hasValueAt₃ V u c → ∃ a : Qb p, ‖a‖ ≤ ε ∧ hasValueAt₃ V ((u - algebraMap _ F c) * r) a) :
    ∃ r' ∈ (Qb p)⟮u⟯, (∀ V (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖c‖ ≤ 1 → hasValueAt₃ V u c → r' ∈ V) ∧ ∀ w ρ, H.LiesOverDiscRadiusGe p w u ρ → w (r - r') * ρ ≤ ε := by
  classical
  have t0 (c) : u - algebraMap (Qb p) F c ≠ 0 := fun e => ut (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap c)
  have tm (c) : u - algebraMap (Qb p) F c ∈ (Qb p)⟮u⟯ := sub_mem (mem_adjoin_simple_self _ u) (IntermediateField.algebraMap_mem _ c)
  choose a a1 a2 using fun c : Qb p => show ∃ a : Qb p, ‖a‖ ≤ ε ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ‖c‖ ≤ 1 → hasValueAt₃ V u c → r - algebraMap _ F a / (u - algebraMap _ F c) ∈ V by
    by_contra! n
    obtain ⟨V, b, d, e, -⟩ := n 0 (by simpa)
    obtain ⟨a, a1, a2⟩ := h V c b d e
    obtain ⟨V', b', -, e', o⟩ := n a a1
    exact o (by simpa [sub_div, t0] using div_sub_algebraMap_mem_of_valuation_lt_one (t0 c) b e b' e' (sub_mem (mul_mem (tm c) m) (IntermediateField.algebraMap_mem _ a)) a2)
  obtain ⟨α, β, e⟩ := (mem_adjoin_simple_iff _ _).1 m
  refine ⟨r - ∑ c ∈ β.roots.toFinset, algebraMap _ F (a c) / (u - algebraMap _ F c), sub_mem m (sum_mem fun c _ => div_mem (IntermediateField.algebraMap_mem _ _) (tm c)), fun V c b d E => ?_, fun w ρ I => ?_⟩
  · have k (c') (o : c' ≠ c) : algebraMap _ F (a c') / (u - algebraMap _ F c') ∈ V := div_mem_of_valuation_eq_one (place_algebraMap_mem b _) (valuation_eq_one_of_hasValueAt b (by simpa [hasValueAt₃] using E) (sub_ne_zero.2 o.symm))
    by_cases o : c ∈ β.roots.toFinset
    · rw [← Finset.add_sum_erase _ _ o, ← sub_sub]
      exact sub_mem (a2 c V b d E) (sum_mem fun _ n => k _ (Finset.ne_of_mem_erase n))
    refine sub_mem ?_ (sum_mem fun _ n => k _ (ne_of_mem_of_not_mem n o))
    obtain rfl | β0 := eq_or_ne β 0
    · simp [e]
    exact e ▸ div_mem_of_valuation_eq_one (place_aeval_mem b (mem_place_of_valuation_sub_lt_one₃ b E) α) (valuation_eq_one_of_hasValueAt b (hasValueAt_aeval b E β) (by simpa [β0] using o))
  rw [sub_sub_cancel, ← le_div_iff₀ I.2.2.1]
  refine Finset.sum_induction _ (w · ≤ _) (fun x y i j => (I.1.1 x y).trans (max_le i j)) (by simpa using div_nonneg e0 I.2.2.1.le) fun c _ => ?_
  rw [map_div₀, I.1.2]
  exact div_le_div₀ e0 (a1 c) I.2.2.1 (I.2.2.2 c)
variable {Y : Fr p} {O : OpenSubgroup Y.P} {u s : Y.T.KK} {V : ValuationSubring Y.T.KK} {c : Qb p}
theorem isAlgebraic_polynomial_of_transcendental_fixed [Algebra (Qb p)[X] Y.T.KK] (hu : ∀ q, algebraMap (Qb p)[X] Y.T.KK q = aeval u q) (uL : u ∈ fx (Qb p) Y.T.af O) (ut : Transcendental (Qb p) u) : Algebra.IsAlgebraic (Qb p)[X] Y.T.KK :=
  ⟨fun a => let ⟨_, l, m⟩ := exists_le_mem_fixedField Y.T O a; (exists_finite_span_and_integral_generator_mem hu ut _ (finiteDimensional_adjoin_fixedField Y.T (fixedField_le_of_le Y.T l uL) ut)).1 a m⟩
theorem exists_valuation_uniformizer_pow_le (h : IsPlaceTrivialOnConstants (Qb p) V) (un : IsParameterAt (fx (Qb p) Y.T.af O) V s) {y} (y0 : y ≠ 0) : ∃ M : ℕ, V.valuation s ^ M ≤ V.valuation y := by
  obtain rfl | s0 := eq_or_ne s 0
  · exact ⟨1, by simp⟩
  let _ : Algebra (Qb p)[X] Y.T.KK := (aeval s).toRingHom.toAlgebra
  have := isAlgebraic_polynomial_of_transcendental_fixed (fun _ => rfl) un.1 fun o => (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 un.2.1)).resolve_left s0 (h.2 _ o.inv)
  simpa using exists_valuation_sub_algebraMap_pow_le (u := s) (c := 0) (fun _ => rfl) h (by simpa [hasValueAt₃] using un.2.1) y0
theorem exists_valuation_eq_pow_and_residue_logDeriv [Algebra (Qb p)[X] Y.T.KK] (hu : ∀ q, algebraMap (Qb p)[X] Y.T.KK q = aeval u q) (uL : u ∈ fx (Qb p) Y.T.af O) (ut : Transcendental (Qb p) u) {θ : Derivation (Qb p) Y.T.KK Y.T.KK} (θ1 : θ u = 1)
    (θL : ∀ a ∈ fx (Qb p) Y.T.af O, θ a ∈ fx (Qb p) Y.T.af O) {δ : Y.T.KK} (δ0 : δ ≠ 0) (d : ∀ a ∈ V, δ * θ a ∈ V) (h : IsPlaceTrivialOnConstants (Qb p) V) (E : hasValueAt₃ V u c) (un : IsParameterAt (fx (Qb p) Y.T.af O) V s) :
    ∀ y ∈ V, y ≠ 0 → ∃ n : ℕ, V.valuation y = V.valuation s ^ n ∧ hasValueAt₃ V (s / θ s * (θ y / y)) (n : Qb p) := by
  classical
  have := isAlgebraic_polynomial_of_transcendental_fixed hu uL ut
  have uV := mem_place_of_valuation_sub_lt_one₃ h E
  have s0 : s ≠ 0 := fun o => ut (sub_eq_zero.1 (by simpa [o] using un.2.2 _ (sub_mem uL (IntermediateField.algebraMap_mem _ c)) E : u - algebraMap _ _ c = 0) ▸ isAlgebraic_algebraMap c)
  have sV := (V.valuation_le_one_iff _).1 un.2.1.le
  have k (M : ℕ) : ∀ a ∈ fx (Qb p) Y.T.af O, a ∈ V → ∃ α ∈ V, ∃ β ∈ V, δ * θ a = δ * θ s * α + s ^ M * β := M.rec (fun a _ o => ⟨0, zero_mem _, _, d a o, by simp⟩) fun M i a m o => by
    obtain ⟨e, l⟩ := exists_hasValueAt_of_mem hu ut h o
    have m' := sub_mem m (IntermediateField.algebraMap_mem _ e)
    have o' := div_mem_of_valuation_le₃ (un.2.2 _ m' l)
    obtain ⟨α, a1, β, b1, q⟩ := i _ (div_mem m' un.1) o'
    have := θ.leibniz ((a - algebraMap _ _ e) / s) s
    rw [div_mul_cancel₀ _ s0, map_sub, θ.map_algebraMap, sub_zero, smul_eq_mul, smul_eq_mul] at this
    exact ⟨_, add_mem o' (mul_mem sV a1), β, b1, by rw [pow_succ]; linear_combination δ * this + s * q⟩
  have θ0 : θ s ≠ 0 := fun o => by
    obtain ⟨M, l⟩ := exists_valuation_uniformizer_pow_le h un δ0
    obtain ⟨α, -, β, b, q⟩ := k (M + 1) u uL uV
    refine (valuation_mul_lt_one_of_mem₄ (mul_mem (div_mem_of_valuation_le₃ (map_pow V.valuation s M ▸ l)) b) un.2.1).ne ((congrArg _ ?_).trans (map_one _))
    rw [o, θ1] at q
    field_simp
    linear_combination -q
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : Derivation (Qb p) Y.T.KK Y.T.KK, ∀ a, ϑ a = θ a / θ s := ⟨(θ s)⁻¹ • θ, fun a => by simp [div_eq_inv_mul]⟩
  have ϑ1 : ϑ s = 1 := by rw [hϑ, div_self θ0]
  have f (a) (m : a ∈ fx (Qb p) Y.T.af O) (o : a ∈ V) : ∃ t, IsIntegral (Qb p)[X] t ∧ IsIntegral (Qb p)[X] (t * ϑ a) ∧ V.valuation t = 1 := by
    obtain ⟨M, l⟩ := exists_valuation_uniformizer_pow_le h un (mul_ne_zero δ0 θ0)
    obtain ⟨α, a1, β, b, q⟩ := k M a m o
    refine (exists_integral_unit_denominator₃ hu ut h E uL (hϑ a ▸ div_mem (θL a m) (θL s un.1)) ?_).imp fun _ o => o.2
    convert add_mem a1 (mul_mem (div_mem_of_valuation_le₃ (map_pow V.valuation s M ▸ l)) b) using 1
    rw [hϑ]; field_simp; linear_combination q
  obtain ⟨-, ⟨S, s1, s2⟩, -⟩ := exists_finite_span_and_integral_generator_mem hu ut uL (finiteDimensional_adjoin_fixedField Y.T uL ut)
  choose t t1 t2 t3 using fun a : S => f a ((s2 0 (zero_mem _) isIntegral_zero).2 a.2) (mem_valuationSubring_of_isIntegral₁₄ hu h uV (s1 a a.2))
  obtain ⟨t', u1, u2, u3⟩ := f u uL uV
  have g (a) (m : a ∈ V) : ϑ a ∈ V := by
    have o : V.valuation ((∏ i, t i) * t') = 1 := by simp [t3, u3]
    have := div_mem_of_valuation_eq_one (mul_derivation_mem_place Y.T hu uL ut Y.auxiliaryFullCondition ϑ (δ := (∏ i, t i) * t') (fun x m i => And.right (a := IsIntegral (Qb p)[X] x) ?_) h uV m) o
    · rwa [mul_div_cancel_left₀ _ fun q => by rw [q, map_zero] at o; exact zero_ne_one o] at this
    refine Submodule.span_induction (p := fun x _ => IsIntegral (Qb p)[X] x ∧ IsIntegral (Qb p)[X] (_ * ϑ x)) (fun x m => ⟨s1 x m, ?_⟩) (by simp [isIntegral_zero]) (fun x y _ _ i j => ⟨i.1.add j.1, by simpa [mul_add] using i.2.add j.2⟩)
      (fun q x _ i => ⟨i.1.smul q, ?_⟩) (s2 x m i).1
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ ⟨x, m⟩), mul_right_comm _ _ t', mul_assoc]
      exact ((IsIntegral.prod t fun i _ => t1 i).mul u1).mul (t2 _)
    refine (congrArg _ ?_).mp ((i.2.smul q).add (((IsIntegral.prod t fun i (_ : i ∈ Finset.univ) => t1 i).mul (i.1.smul (derivative q))).mul u2))
    simp only [Algebra.smul_def, hu, ϑ.leibniz, ϑ.map_aeval, Algebra.algebraMap_self, RingHom.id_apply]; ring
  intro y m y0
  obtain ⟨M, l⟩ := exists_valuation_uniformizer_pow_le h un y0
  have o : 0 < V.valuation s := by simpa [pos_iff_ne_zero] using s0
  obtain ⟨n, e⟩ := exists_eq_pow_of_pow_le_of_max_lt_one o (V.valuation_surjective.forall.2 fun a l => by simpa using valuation_le_valuation_sub_of_eval_ne_zero ϑ1 (δ := 1) (c := 0) (by simpa using g) h (by simpa [hasValueAt₃] using un.2.1) (by simp) l) M _ ((V.valuation_le_one_iff _).2 m) l
  obtain ⟨z, rfl⟩ := mul_left_surjective₀ (pow_ne_zero n s0) y
  have z1 : V.valuation z = 1 := by simpa [s0] using e
  refine ⟨n, e, ?_⟩
  convert valuation_mul_lt_one_of_mem₄ (div_mem_of_valuation_eq_one (g z ((V.valuation_le_one_iff _).1 z1.le)) z1) un.2.1 using 2
  have := right_ne_zero_of_mul y0
  rcases n with _ | n <;> simp only [θ.leibniz, θ.leibniz_pow, hϑ, smul_eq_mul, nsmul_eq_mul, map_natCast, Nat.add_sub_cancel] <;> push_cast <;> field_simp <;> ring
theorem rationalFunction_holds : RegularFormsStatement := by
  intro p hp Y O u uL ut
  by_cases D0 : Y.D u = 0
  · exact ⟨0, 0, fun m y _ => ⟨0, zero_mem _, by simp, by simp [D0]⟩⟩
  let _ : Algebra (Qb p)[X] Y.T.KK := (aeval u).toRingHom.toAlgebra
  have hu : ∀ q, algebraMap (Qb p)[X] Y.T.KK q = aeval u q := fun _ => rfl
  have := isAlgebraic_polynomial_of_transcendental_fixed hu uL ut
  have fd := finiteDimensional_adjoin_fixedField Y.T uL ut
  obtain ⟨θ, hθ⟩ : ∃ θ : Derivation (Qb p) Y.T.KK Y.T.KK, ∀ a, θ a = Y.D a / Y.D u := ⟨(Y.D u)⁻¹ • Y.D, fun a => by simp [div_eq_inv_mul]⟩
  have θ1 : θ u = 1 := by rw [hθ, div_self D0]
  obtain ⟨δ, δ0, d1, -⟩ := exists_conductor_dvd_derivative hu ut uL fd θ1
  have p1 {V c} (h : IsPlaceTrivialOnConstants (Qb p) V) (E : hasValueAt₃ V u c) (a) (n : a ∈ V) : aeval u δ * θ a ∈ V := mul_derivation_mem_place Y.T hu uL ut Y.auxiliaryFullCondition θ d1 h (mem_place_of_valuation_sub_lt_one₃ h E) n
  have k (a) (r : a ∈ fx (Qb p) Y.T.af O) : Y.D a ∈ fx (Qb p) Y.T.af O := (tower_mem_fixedField_iff _ _ _).2 fun d n => by rw [← derivation_action_comm₂, (tower_mem_fixedField_iff _ _ _).1 r d n]
  have θL (a) (r : a ∈ fx (Qb p) Y.T.af O) : θ a ∈ fx (Qb p) Y.T.af O := hθ a ▸ div_mem (k a r) (k u uL)
  have d0 : aeval u δ ≠ 0 := fun e => ut ⟨δ, δ0, e⟩
  have t0 (c) : u - algebraMap (Qb p) _ c ≠ 0 := fun e => ut (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap c)
  obtain ⟨T, f, hT⟩ := finite_places_inter_over_roots hu ut uL fd δ0
  obtain ⟨J, J1, J2⟩ := ((eventually_ge_atTop 1).and ((eventually_all_finite f).2 fun t _ => show ∀ᶠ J in atTop, ∀ V s (e : ℕ), IsPlaceTrivialOnConstants (Qb p) V → IsParameterAt (fx (Qb p) Y.T.af O) V s → s ≠ 0 → ↑V ∩ ↑(fx (Qb p) Y.T.af O) = t → aeval u δ / s ^ e ∈ V → e ≤ J by
    by_contra n
    obtain ⟨_, n'⟩ := (not_eventually.1 n).exists
    push Not at n'
    obtain ⟨W, z, -, a, b, z0, rfl, -⟩ := n'
    obtain ⟨M, l⟩ := exists_valuation_uniformizer_pow_le a b d0
    refine n ((eventually_ge_atTop M).mono fun J i V s e _ un s0 q o => .trans ?_ i)
    have := (W.valuation_le_one_iff _).2 (q.le ⟨o, div_mem (aeval_mem_intermediateField uL δ) (pow_mem un.1 e)⟩).1
    rw [map_div₀, div_le_one₀ (by simp [pos_iff_ne_zero, s0]), map_pow] at this
    exact (pow_le_pow_iff_right_of_lt_one₀ (by simpa [pos_iff_ne_zero]) b.2.1).1 (l.trans (this.trans (pow_le_pow_left' (b.2.2 s un.1 (W.mem_nonunits_iff.1 (W.mem_nonunits_iff_or.2 (.inr fun i =>
      (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 un.2.1)).resolve_left s0 (q.ge ⟨i, inv_mem un.1⟩).1)))) e))))).exists
  have lo {V c s} (h : IsPlaceTrivialOnConstants (Qb p) V) (E : hasValueAt₃ V u c) (un : IsParameterAt (fx (Qb p) Y.T.af O) V s) : ∃ e : ℕ, e ∣ J.factorial ∧ hasValueAt₃ V (s / θ s / (u - algebraMap (Qb p) _ c)) (e : Qb p) := by
    obtain ⟨e, e1, e2⟩ := exists_valuation_eq_pow_and_residue_logDeriv hu uL ut θ1 θL d0 (p1 h E) h E un _ ((V.valuation_le_one_iff _).1 E.le) (t0 c)
    have e0 : e ≠ 0 := fun o => E.ne (by simpa [o] using e1)
    have s0 : s ≠ 0 := fun o => t0 c (by simpa [o, e0] using e1)
    refine ⟨e, Nat.dvd_factorial e0.bot_lt ?_, by simpa [θ1, div_eq_mul_inv] using e2⟩
    by_cases n : δ.eval c = 0
    · exact J2 _ (hT V c h E n) V s e h un s0 rfl (div_mem_of_valuation_le₃ ((valuation_aeval_le_valuation_sub_of_root h E n).trans_eq (e1.trans (map_pow ..).symm)))
    exact ((pow_le_pow_iff_right_of_lt_one₀ (by simpa [pos_iff_ne_zero]) un.2.1).1 ((pow_one _).trans_le ((valuation_le_valuation_sub_of_eval_ne_zero θ1 (p1 h E) h E n un.2.1).trans_eq e1))).trans J1
  have va {V c} (h : IsPlaceTrivialOnConstants (Qb p) V) (E : hasValueAt₃ V u c) (y) : ∃ ρ : Qb p, ‖ρ‖ ≤ ‖(J.factorial : Qb p)⁻¹‖ ∧ hasValueAt₃ V ((u - algebraMap (Qb p) _ c) * (θ y / y)) ρ := by
    obtain rfl | y0 := eq_or_ne y 0
    · exact ⟨0, by simp, by simp [hasValueAt₃]⟩
    wlog m : y ∈ V generalizing y
    · obtain ⟨ρ, a, b⟩ := this y⁻¹ (inv_ne_zero y0) ((V.mem_or_inv_mem y).resolve_left m)
      refine ⟨-ρ, by simpa using a, ((congrArg _ ?_).trans (V.valuation.map_neg _)).trans_lt b⟩
      rw [θ.leibniz_inv, smul_eq_mul, map_neg]; field_simp; ring
    obtain ⟨s, un⟩ := exists_uniformizer_mem_of_rgE hu ut uL fd h E
    obtain ⟨e, ⟨j, e1⟩, e2⟩ := lo h E un
    obtain ⟨n, -, n2⟩ := exists_valuation_eq_pow_and_residue_logDeriv hu uL ut θ1 θL d0 (p1 h E) h E un y m y0
    have e0 : (e : Qb p) * j ≠ 0 := by exact_mod_cast e1 ▸ J.factorial_ne_zero
    have o := valuation_eq_one_of_hasValueAt h e2 (left_ne_zero_of_mul e0)
    rw [← mul_div_cancel_left₀ (_ * _) (t0 c), mul_left_comm, mul_comm, mul_div_assoc] at n2
    obtain ⟨ρ, a⟩ := exists_hasValueAt_of_mem hu ut h (div_mem_of_valuation_eq_one (mem_place_of_valuation_sub_lt_one₃ h n2) o)
    rw [mul_div_cancel_right₀ _ fun q => by simp [q] at o] at a
    refine ⟨ρ, ?_, a⟩
    rw [← mul_inv_cancel_right₀ e0 ρ, ← mul_assoc, place_residue_unique h (place_valuation_mul_sub_lt_one h a e2) n2, e1, Nat.cast_mul, norm_mul, ← Nat.cast_mul n]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  generalize ‖(J.factorial : Qb p)⁻¹‖ = A at va
  have le := adjoin_simple_le_iff.2 uL
  have : FiniteDimensional (Qb p)⟮u⟯ (extendScalars le) := by
    refine Module.finite_of_finrank_pos ?_
    have e := relfinrank_map_map (Qb p)⟮(⟨u, uL⟩ : fx (Qb p) Y.T.af O)⟯ ⊤ (fx (Qb p) Y.T.af O).val
    rw [relfinrank_top_right, show IntermediateField.map (fx (Qb p) Y.T.af O).val _ = (Qb p)⟮u⟯ from lift_adjoin_simple _ _ ⟨u, uL⟩, show IntermediateField.map (fx (Qb p) Y.T.af O).val ⊤ = _ from lift_top _ _] at e
    rw [← relfinrank_eq_finrank_of_le le, e]
    exact Module.finrank_pos
  obtain ⟨τ, n, b, η, b1, ex, pk⟩ := dual_basis_preserves_simple_pole_residue hu ut (extendScalars le)
  classical
  obtain ⟨β, β0, βi⟩ := exists_common_smul_mem_submodule (Subalgebra.toSubmodule (integralClosure (Qb p)[X] Y.T.KK)) (Finset.univ.image fun i => (η i).1) id fun s _ => (Algebra.IsAlgebraic.isAlgebraic _).exists_integral_multiple
  choose B B1 _ B2 using fun i => exists_norm_value_le_of_isIntegral hu (b1 i)
  choose G G1 G2 _ using fun i => exists_norm_value_le_of_isIntegral hu (βi _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine ⟨(∑ i, |A| * B i * G i) / ‖β.leadingCoeff‖, β.natDegree + 1, fun m y ym => ?_⟩
  have gL : (p : Y.T.KK) ^ m * (θ y / y) ∈ fx (Qb p) Y.T.af O := by
    obtain rfl | y0 := eq_or_ne y 0
    · simp
    convert div_mem (θL _ ym) ym using 1
    rw [Derivation.leibniz_pow, ← pow_sub_one_mul (pow_ne_zero m hp.out.ne_zero) y]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_pow]; field_simp
  have e0 (i) : 0 ≤ ((p : ℝ) ^ m)⁻¹ * |A| * B i := by have := B1 i; positivity
  choose r r1 r2 r3 using fun i => exists_approx_regular_of_simple_poles ut (τ (⟨_, gL⟩ * b i)).2 (e0 i) fun V c h o E => (pk V c h E).2 ⟨⟨{a | ‖a‖ ≤ _}, fun i j => (IsUltrametricDist.norm_add_le_max ..).trans (max_le i j)⟩, norm_zero.trans_le (e0 i)⟩ _ fun V h E => by
    obtain ⟨ρ, a1, a2⟩ := va h E y
    obtain ⟨a, a3⟩ := exists_hasValueAt_of_mem hu ut h (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) (b1 i))
    refine ⟨_, ?_, (congrArg (hasValueAt₃ V · _) ((congrArg (· * _) (mul_left_comm ..)).trans (mul_assoc ..))).mp (place_valuation_mul_sub_lt_one h (place_valuation_mul_sub_lt_one h (c := (p : Qb p) ^ m) (x := (p : Y.T.KK) ^ m) (by simp) a2) a3)⟩
    change ‖_ * _ * _‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, inv_pow]
    gcongr
    exacts [a1.trans (le_abs_self A), B2 i V c a h o E a3]
  refine ⟨Y.D u * ∑ i, r i * η i, mul_mem (k u uL) (sum_mem fun i _ => mul_mem (le (r1 i)) (η i).2), fun V c s h o E un => ?_, fun w ρ I => ?_⟩
  · obtain ⟨e, -, e2⟩ := lo h E un
    obtain rfl | s0 := eq_or_ne s 0
    · simp
    convert mul_mem (mem_place_of_valuation_sub_lt_one₃ h e2) (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (r2 i V c h o E) (div_mem_of_valuation_le₃ (un.2.2 _ (mul_mem (sub_mem uL (IntermediateField.algebraMap_mem _ c)) (η i).2) ((pk V c h E).1 i)))) using 1
    rw [hθ, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    have := t0 c
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have l0 := norm_pos_iff.2 (leadingCoeff_ne_zero.2 β0)
  have r0 := I.2.2.1
  rw [sub_div, mul_div_cancel_left₀ _ D0, (show (p : Y.T.KK) ^ m * Y.D y / y / Y.D u = p ^ m * (θ y / y) by rw [hθ]; ring).trans (ex ⟨_, gL⟩), ← Finset.sum_sub_distrib, div_right_comm, le_div_iff₀ l0, Finset.sum_div, mul_assoc]
  refine (mul_le_mul_of_nonneg_right (w.sum_le _ _) (by positivity)).trans ((Finset.sum_mul ..).trans_le (Finset.sum_le_sum fun i _ => ?_))
  have := G2 i w I.1 I.2.1
  rw [id, Algebra.smul_def, hu, map_mul] at this
  rw [← sub_mul, map_mul]
  exact (le_of_eq (by ring)).trans ((mul_le_mul (r3 i w ρ I) ((mul_le_mul_of_nonneg_right (norm_leadingCoeff_mul_pow_le_abs_aeval I β) (w.nonneg _)).trans this) (by positivity) (e0 i)).trans_eq (by ring))
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
