import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.NearbyPlaces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {V : A.P} {ψ ψ' c c' l : Y.Q → ℂ_[p]} {j : ℕ} {L : ℂ_[p]} (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises)
section
variable {I : Type} {Ψ γ : I → Y.Q → ℂ_[p]} (z : ∀ a, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ a) (γ a)) {K : ℝ} (n1 : ∀ a u, ‖γ a u‖ ≤ K)
include z n1
theorem exists_rescaled_cocycles_norm_le_one : ∃ t ≠ (0 : ℂ_[p]), ∃ γ' : I → Y.Q → ℂ_[p], (∀ a, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ a) (γ' a)) ∧ (∀ a u, ‖γ' a u‖ ≤ 1) ∧ (∀ a W, A.bz (Ψ a) (γ a) W = t * A.bz (Ψ a) (γ' a) W) ∧
    ∀ a i, isJetCoefficient V (Ψ a) (γ a) i 0 → isJetCoefficient V (Ψ a) (γ' a) i 0 := by
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℂ_[p] (max K 0)
  have t0 : 0 < ‖t‖ := (le_max_right _ _).trans_lt ht
  refine ⟨t, norm_pos_iff.1 t0, fun a => t⁻¹ • γ a + 0, fun a => d1_lin _ (z a) (dp_z0 (z a)), fun a u => by simpa [inv_mul_le_one₀ t0] using (n1 a u).trans ((le_max_left _ _).trans ht.le),
    fun a W => by rw [twistedForm_smul_add A Y.odd W _ (z a) (dp_z0 (z a)), formValue_zero_cocycle (z a), add_zero, mul_inv_cancel_left₀ (norm_pos_iff.1 t0)], fun a i h => ?_⟩
  have := isJetCoefficient_smul_add t⁻¹ (z a) (dp_z0 (z a)) h (isJetCoefficient_zero (z a))
  rwa [mul_zero, zero_add (0 : ℂ_[p])] at this
variable (sm : ∀ ε > (0 : ℝ), ∃ N : OpenSubgroup Y.Q, ∀ a, ∀ u ∈ N, ‖Ψ a u - 1‖ ≤ ε) (o : ∀ a, ∀ i < j, isJetCoefficient V (Ψ a) (γ a) i 0)
include sm o jl jm
theorem exists_uniform_jetCoefficient {M : ℝ} (t : ∀ᶠ W in j3F V, ∀ a, ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ M * ‖localParameterAt₂ V W‖ ^ (j + 1)) :
    ∃ L : I → ℂ_[p], ∀ ε > (0 : ℝ), ∀ᶠ W in j3F V, ∀ a, ‖A.bz (Ψ a) (γ a) W - L a * localParameterAt₂ V W ^ j‖ ≤ ε * ‖localParameterAt₂ V W ^ j‖ := by
  obtain ⟨y, y0, γ', z', n', e, o'⟩ := exists_rescaled_cocycles_norm_le_one (V := V) z n1
  obtain ⟨L, h⟩ := exists_uniform_jetCoefficient_of_bounded z' n' sm (fun a i l => o' a i (o a i l)) jl jm t
  have y1 := norm_pos_iff.2 y0
  refine ⟨fun a => y * L a, fun ε e0 => (h _ (div_pos e0 y1)).mono fun W w a => ?_⟩
  rw [e, mul_assoc, ← mul_sub, norm_mul, ← le_div_iff₀' y1, ← div_mul_eq_mul_div]
  exact w a
end
theorem cocycle_bounded_and_character_near_one (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : (∃ K, ∀ u, ‖c u‖ ≤ K) ∧ ∀ ε > (0 : ℝ), ∃ N : OpenSubgroup Y.Q, ∀ _ : Unit, ∀ u ∈ N, ‖ψ u - 1‖ ≤ ε := by
  refine ⟨(isCompact_univ.exists_bound_of_continuousOn z.2.1).imp fun _ a u => a u trivial, fun ε e => ?_⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_lt ((cocycle_continuous_and_map_mul z).1.sub continuous_one).norm (continuous_const (y := ε))) (by simpa [z.2.2.1] using e)
  exact ⟨N.toOpenSubgroup, fun _ u m => le_of_lt (hN m)⟩
include jm in
theorem formValue_isBigO_localParameterAt_pow (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (o : ∀ i < j, isJetCoefficient V ψ c i 0) (t : A.bz ψ (ψ - 1) =O[j3F V] fun W => localParameterAt₂ V W ^ j) : A.bz ψ c =O[j3F V] fun W => localParameterAt₂ V W ^ j := by
  obtain ⟨⟨K, k⟩, sm⟩ := cocycle_bounded_and_character_near_one z
  obtain ⟨M, t⟩ := t.bound
  obtain ⟨y, -, γ', z', n', e, o'⟩ := exists_rescaled_cocycles_norm_le_one (V := V) (fun _ : Unit => z) fun _ => k
  obtain ⟨K, h⟩ := exists_uniform_formValue_bound_pow z' n' sm (fun a i l => o' a i (o i l)) jm (t.mono fun W w _ => norm_pow (localParameterAt₂ V W) j ▸ w)
  exact ((IsBigO.of_bound K (h.mono fun W w => (norm_pow (localParameterAt₂ V W) j).symm ▸ w ())).const_mul_left y).congr_left fun W => (e () W).symm
theorem formValue_one_sub_one : A.bz 1 (1 - 1) = 0 := funext fun W => by rw [sub_self]; exact formValue_zero_cocycle (d1_zero _) W
include jl jm in
theorem exists_order_of_formValue_ne_zero (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (n : A.bz 1 l ≠ 0) : ∃ e, (∀ i < e, isJetCoefficient V 1 l i 0) ∧ (fun W : A.P => localParameterAt₂ V W ^ e) =O[j3F V] A.bz 1 l := by
  classical
  obtain ⟨⟨K, k⟩, sm⟩ := cocycle_bounded_and_character_near_one z
  have ex : ∃ e, ¬ isJetCoefficient V 1 l e 0 := by_contra fun o => by
    push Not at o
    obtain ⟨y, -, γ', z', n', e, o'⟩ := exists_rescaled_cocycles_norm_le_one (V := V) (fun _ : Unit => z) fun _ => k
    obtain ⟨N, ρ, b, M, h, r, w⟩ := exists_sheet_uniform_formValue_bound (V := V) (j := 0) (M := 0) z' n' sm (.of_forall fun W _ => by simp only [formValue_one_sub_one]; simp)
    have r0 := norm_pos_iff.2 h.1
    have M0 : 0 ≤ M := (norm_nonneg _).trans ((w ()).2 V h.2.1).2
    refine n ((zeros_lemma_holds p X Y.odd A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ (((co_holds p X Y.odd _ _ _ Y.Q _ A.mp ⊤).2 1 l z).2.2.1 rfl)
      ((infinite_of_mem_nhds (X.ev V A.t) (Metric.ball_mem_nhds _ r0)).mono fun x m => ?_))
    obtain ⟨W, u, q⟩ := (h.2.2.2.1 x (Metric.ball_subset_closedBall m)).2.1
    refine ⟨⟨W, mem_unmarked_places_of_mem_sheet h u⟩, (e () _).trans (mul_eq_zero_of_right _ (norm_le_zero_iff.1 (ge_of_tendsto' (f := fun i => M * (‖localParameterAt₂ V W‖ / ‖ρ‖) ^ i) (x := atTop) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one r0).2 (show ‖localParameterAt₂ V W‖ < _ by
        rw [localParameterAt₂, PadicComplex.norm_extends, q]; exact mem_ball_iff_norm.1 m))).const_mul M) fun i => ?_))), q⟩
    exact (norm_formValue_le_of_isJetCoefficient_zero jm h r (z' ()) (w ()).1 (fun U m => ⟨by simp only [formValue_one_sub_one, Pi.zero_apply, norm_zero]; positivity, ((w ()).2 U m).2⟩) (fun i _ => o' () i (o i)) i le_rfl ⟨W, mem_unmarked_places_of_mem_sheet h u⟩ u).trans_eq (by ring)
  have lo := fun i (l : i < Nat.find ex) => not_not.1 (Nat.find_min ex l)
  obtain ⟨L, h⟩ := exists_uniform_jetCoefficient (M := 0) jl jm (fun _ : Unit => z) (fun _ => k) sm (fun _ => lo) (.of_forall fun W _ => by simp only [formValue_one_sub_one]; simp)
  replace h : isJetCoefficient V 1 l _ (L ()) := isJetCoefficient_iff_eventually_norm_le.2 fun ε e => (h ε e).mono fun W w => w ()
  have L0 : L () ≠ 0 := fun e => Nat.find_spec ex (by rwa [e] at h)
  exact ⟨_, lo, (isBigO_self_const_mul L0 _ _).trans (IsEquivalent.isBigO_symm (u := A.bz 1 l) (h.const_mul_right L0))⟩
theorem exists_sheet_bound_of_formValue_isBigO {G : X.Ω} (g : A.Lw ⊤ G) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (n : ∀ u, ‖ψ u‖ ≤ 1) {y : ℂ_[p]} (t : ∀ W, A.bz ψ (ψ - 1) W = y * X.ev W G) (h : A.bz ψ c =O[j3F V] fun W => (X.ev W G : ℂ_[p])) :
    ∃ ρ b, ∃ M : ℝ, A.LayerPlaceCondition ⊤ V ρ b ∧ ∀ W, A.IsNearbyPlace V ρ b W → ‖A.bz ψ c W‖ ≤ M * ‖X.ev W G‖ := by
  obtain ⟨⟨K, k⟩, -⟩ := cocycle_bounded_and_character_near_one z
  obtain ⟨M, N, ρ₁, b₁, h₁, h⟩ := h.bound
  obtain ⟨ρ, b, s⟩ := exists_sheet_of_openSubgroup V ⊤
  obtain ⟨r, r1, a, o⟩ := exists_small_sheet_inf s h₁ (norm_pos_iff.2 s.1)
  refine ⟨r, b, max M (K * ‖y‖), (padicSimpson_areEdgeRepresentatives p X Y.odd).2.2 _ _ _ _ _ _ s _ s.2.1 r a.1 r1, fun W m => ?_⟩
  obtain ⟨U, u, e⟩ := (a.2.2.2.1 _ m.1.2.2).2.1
  obtain ⟨q, hq, e⟩ := (((ev_holds₂ p X Y.odd).2 _ A.mp.rc.1).2.1 _).2 U ⟨u.1.1, u.1.2.1, e⟩ W ⟨m.1.1, m.1.2.1, rfl⟩
  lift U to A.P using mem_unmarked_places_of_mem_sheet a u
  have mq := s.2.2.2.2 q hq U (o U u).1 (e ▸ ⟨PP_mono (Metric.closedBall_subset_closedBall r1) m.1, m.2⟩)
  have f := th_smul_mul_eq_mul_th fieldNaturality_holds Y.odd U.2 (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z) ⊤) mq (mem_Fx_insert_Cs_iff.1 hq).1
  rw [e, show th X A.t _ W.1 = _ from representationField_cocycle A Y.odd W z, show th X A.t _ U.1 = _ from representationField_cocycle A Y.odd U z] at f
  replace f := congrFun (congrFun f 0) 1
  simp [Matrix.mul_apply] at f
  have v := ev_smul_apply_of_fixes_c U.2.1 (mem_Fx_insert_Cs_iff.1 hq).2 (g.2.1 U)
  rw [e, g.1 q mq] at v
  rw [eq_sub_of_add_eq' f, t, ← PadicComplex.norm_extends]
  refine ultrametric_norm_sub_le_of_le_of_le ((norm_mul_le_of_le_one_of_le₃ (n _) (h U (o U u).2)).trans ?_) ?_
  · rw [v]; gcongr; exact le_max_left _ _
  · rw [mul_right_comm, norm_mul, mul_comm y]; gcongr; exact le_max_of_le_right (norm_mul_le_mul_of_le_of_le (k _) le_rfl)
variable {s g : X.Au} {κ : MulAut Y.Q} (ga : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t)
include ga st
theorem exists_tendsto_smul_nearby_of_fixes_place (tg : A.IsProPGroupOfCurve₂) (e : s • V.1 = V.1) : ∃ φ : A.P → A.P, Tendsto φ (j3F V) (j3F V) ∧ ∀ᶠ W in j3F V, (φ W).1 = s • W.1 := by
  classical
  have k : ∀ T ∈ j3F V, ∀ᶠ W in j3F V, ∃ m : s • W.1 ∈ X.PP A.t A.Bᶜ, ⟨_, m⟩ ∈ T := fun T m => by
    obtain ⟨N₁, k⟩ := exists_small_sheets_of_eventually_near m
    obtain ⟨N, le, ch⟩ := ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 N₁).2.1
    obtain ⟨ρ, b, h, -, k⟩ := k N le 1 one_pos
    have j : ∀ {s κ}, A.IsCompatibleAutomorphismPair s κ → ∀ a ∈ A.LayerAutomorphismSet N.toSubgroup, s * a * s⁻¹ ∈ A.LayerAutomorphismSet N.toSubgroup := fun y a m => ⟨(y.2 a m.1).1, (y.2 a m.1).2.2 ▸ (ch _ y.1 _).2 m.2⟩
    refine ⟨N, ρ, b, h, fun W w => ?_⟩
    have e0 := ev_smul_apply_eq_res_ev V.2.1 s V.2.2.1
    have e1 := ev_smul_apply_eq_res_ev W.2.1 s W.2.2.1
    rw [st] at e0 e1
    rw [e] at e0
    have := s0_sub Y.odd A.mp.rc.1 (sh_map_of_normalises h st e (j ga) (j (galois_action_graph_inv ga))) h (a := s • W.1) ⟨⟨Pl_smul_valuationSubring W.2.1 s, by simpa only [st] using (apply_mem_smul_valuationSubring_iff (s := s)).2 W.2.2.1, by
      rw [mem_closedBall_iff_norm, e1, e0, ← map_sub, norm_padicAbsGaloisGroup_apply]; exact mem_closedBall_iff_norm.1 w.1.2.2⟩, by
      rw [ev_smul_apply_eq_res_ev W.2.1 s (s0_val h W w.1).1, ← map_one (X.res s), ← map_sub, norm_padicAbsGaloisGroup_apply]; exact w.2⟩
    exact ⟨mem_unmarked_places_of_mem_sheet h this, k _ this⟩
  exact ⟨fun W => if m : s • W.1 ∈ X.PP A.t A.Bᶜ then ⟨_, m⟩ else W, fun T m => (k T m).mono fun W ⟨a, b⟩ => by simpa [a] using b, (k _ univ_mem).mono fun W ⟨a, _⟩ => by simp [a]⟩
variable (hg : g ∈ A.J) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ' c') (o : ∀ u, ψ' (κ u) = X.res s • ψ u ∧ c' (κ u) = X.res s • c u)
include hg z z' o
theorem formValue_galois_transform_nearby {W W' : A.P} (e : s • W.1 = g • W'.1) : cyclotomicScalar (X.res s) * ψ' (A.π g) * A.bz ψ' c' W' = X.res s • A.bz ψ (ψ - 1) W * c' (A.π g) + X.res s • A.bz ψ c W ∧
    X.ev W' A.t = X.res s (X.ev W A.t) := by
  have r := representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z') ⊤
  have gt := mem_Fx_singleton_iff.1 (A.mp.ft hg)
  have k := (fieldNaturality_holds p X Y.odd _ _ _ 2 _ (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z) ⊤) W.1 W.2).2.1 s
  have y : ∀ a : ℂ_[p], X.res s • a = galoisExtendCompletion (X.res s) a := fun _ => rfl
  rw [st, e, th_congr_germ (σ := fun s => !![ψ' (A.π s), c' (A.π s); 0, 1]) (gm_of_rc_of_forall_mem r fun a m => by
    have q := (ga.2 _ (ga.2 a m.1).2.1).2.2
    rw [show s * (s⁻¹ * a * s) * s⁻¹ = a by group] at q
    ext i j; fin_cases i <;> fin_cases j <;> simp [q, o, y])] at k
  have m := congrArg (zC p (X.χ s) • ·) (th_smul_mul_eq_mul_th fieldNaturality_holds Y.odd W'.2 r ⟨hg, trivial⟩ gt)
  simp only [← Matrix.smul_mul] at m
  rw [k, show th X A.t _ W.1 = _ from representationField_cocycle A Y.odd W z, show th X A.t _ W'.1 = _ from representationField_cocycle A Y.odd W' z'] at m
  replace m := congrFun (congrFun m 0) 1
  simp [Matrix.mul_apply] at m
  refine ⟨m.symm, ?_⟩
  rw [← ev_smul_apply_eq_res_ev W.2.1 s W.2.2.1, e, st, ← ev_smul_apply_of_fixes_c W'.2.1 (mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 hg)) W'.2.2.1, gt]
theorem isJetCoefficient_galois_transform (tg : A.IsProPGroupOfCurve₂) (e : s • V.1 = g • V.1) (t : isJetCoefficient V ψ (ψ - 1) j 0) (h : isJetCoefficient V ψ c j L) : isJetCoefficient V ψ' c' j (X.res s • L / (cyclotomicScalar (X.res s) * ψ' (A.π g))) := by
  have gi : A.IsCompatibleAutomorphismPair g (MulAut.conj (A.π g)) := ⟨show Continuous fun x => A.π g * x * (A.π g)⁻¹ by fun_prop, fun a m => ⟨mul_mem (mul_mem hg m) (inv_mem hg), mul_mem (mul_mem (inv_mem hg) m) hg, by
    rw [A.mp.mul _ (mul_mem hg m) _ (inv_mem hg), A.mp.mul _ hg _ m, co_inv A.mp hg]; rfl⟩⟩
  obtain ⟨φ, f1, f2⟩ := exists_tendsto_smul_nearby_of_fixes_place (V := V) (galois_action_graph_mul (galois_action_graph_inv ga) gi) (by
    rw [AlgEquiv.mul_apply, mem_Fx_singleton_iff.1 (A.mp.ft hg)]; exact (congrArg s.symm st).symm.trans (s.symm_apply_apply _)) tg (by rw [mul_smul, ← e, inv_smul_smul])
  have n : cyclotomicScalar (X.res s) * ψ' (A.π g) ≠ 0 := mul_ne_zero (cyclotomicScalar_ne_zero _) (right_ne_zero_of_mul_eq_one (dp_inv z' (q := A.π g) trivial).1)
  have y : ∀ a : ℂ_[p], X.res s • a = galoisExtendCompletion (X.res s) a := fun _ => rfl
  have i : ∀ {f f' : A.P → ℂ_[p]}, f =o[j3F V] f' → (fun W => X.res s • f (φ W)) =o[j3F V] fun W => X.res s • f' (φ W) := fun a =>
    isLittleO_norm_norm.1 (by simpa only [norm_padicAbsGalois_smul, Function.comp_apply] using (a.comp_tendsto f1).norm_norm)
  have f3 : ∀ᶠ W : A.P in j3F V, _ ∧ localParameterAt₂ V W = X.res s • localParameterAt₂ V (φ W) := f2.mono fun W w =>
    (formValue_galois_transform_nearby ga st hg z z' o (W := φ W) (W' := W) (by rw [w, mul_smul, smul_inv_smul])).imp_right fun a => by
      rw [localParameterAt₂, localParameterAt₂, padicAbsGalois_smul_coe, map_sub, a, ← (formValue_galois_transform_nearby ga st hg z z' o e).2]
  refine (isLittleO_const_mul_left_iff n).1 ((((i t).const_mul_left (c' (A.π g))).add (i h)).congr' (f3.mono fun W w => ?_) (f3.mono fun W w => ?_))
  · simp only [mul_sub, w.1, w.2, ← mul_assoc, mul_div_cancel₀ _ n]
    simp only [y, map_sub, map_mul, map_pow, map_zero]; ring
  · simp only [w.2, galois_smul_pow_complex]
end ProPGrothendieck.HyperbolicCurves
