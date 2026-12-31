import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.UniversalCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Pointwise Topology
theorem aux_statement_of_prior_facts (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) : ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows := by
  intro p _ Y S O h x hx ch X A i j
  have qe := hB.1
  have hp := Y.odd
  have co := co_holds p X hp _ _ _ Y.Q _ A.mp
  have cr' := corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds
  have mp := lp_MP padicSimpson_w0
  have p1 := rw_p1 (p := p)
  have p0 := zero_lt_one.trans p1
  have mπ := A.mp
  let U : OpenSubgroup Y.Q := ⟨O, hx.1⟩
  have q3 := (qe p Y S O h x hx ch).2.2
  have uq : ∀ ψ c c', NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ c' → c ∘ x = c' ∘ x → A.bz ψ c = A.bz ψ c' := fun ψ c c' z z' e => ((co U).2 _ _ z).1 _ _ (fun _ _ => rfl) (twisted_cocycle_eqOn_of_comp_eq hx z z' e)
  have hZ : ∀ ψ V, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → ∃ Z, ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c V = sy Z (c ∘ x) ∧ sy (ψ ∘ x - 1) (c ∘ x) = 0 := fun ψ V z0 => by
    choose! c a d _ using fun w => (q3 ψ w z0).2
    obtain ⟨Z, hZ⟩ := rw_ext (ψ ∘ x - 1) (fun w => A.bz ψ (c w) V) fun k v w hv hw => by
      have hs : sy (ψ ∘ x - 1) (k • v + w) = 0 := by rw [symplecticForm_add_right₂, symplecticForm_smul_right₂, hv, hw]; simp
      rw [uq _ _ _ (a _ hs) (twistedCocycle_smul_add (a v hv) (a w hw) k) (by rw [d _ hs]; ext i; simp [← congrFun (d v hv) i, ← congrFun (d w hw) i])]
      exact congrFun (((co U).2 _ _ (a v hv)).2.1 k _ (a w hw)) V
    refine ⟨Z, fun c' z => ?_⟩
    have hs : sy (ψ ∘ x - 1) (c' ∘ x) = 0 := by
      obtain ⟨o, y, e, s⟩ := id hx
      obtain ⟨F, hF⟩ := exists_affineHom_of_zc z
      rw [← rel_c_eq_sy (F ∘ y) _ _ (fun i => by simp [hF, e]) (fun i => by simp [hF, e])]
      exact (congrArg kzG.c (map_surface_relator₃ F (y ∘ .inl) (y ∘ .inr)).symm).trans (by rw [s.2.1, (hF 1).2]; exact twistedCocycle_one_eq_zero z)
    exact ⟨by rw [← hZ _ hs, uq _ _ _ z (a _ hs) (d _ hs).symm], hs⟩
  refine ⟨fun u hu => kc_apply_mem_la qe S hx ch hB.2.1 i j hu, fun ψ c V z _ => ?_, fun ζ c ⟨m, hm⟩ z => ?_, fun l hl => ?_⟩
  · obtain ⟨Z, k⟩ := hZ ψ V (twistedCocycle_zero z)
    have q := kc_cocycle_and_comp_eq_kv qe S hx ch (twistedCocycle_zero z) i
    have := symplecticForm_row 1 (ψ ∘ x - 1) Z (c ∘ x) i
    simp only [one_mul, (k c z).2, mul_zero, sub_zero] at this
    simp only [fun d => (k _ (q d).1).1, fun d => (q d).2, symplecticForm_koszulVector, this, (k c z).1]; rfl
  · obtain ⟨N, hN, k⟩ := koszulCocycle_eq_series_on_small_subgroup qe S hx ch (l := 0) ⟨cocycle_one_zero O, by simp⟩ i j m
    have o : ∀ u ∈ N.toSubgroup, ζ.1 u = (1 : Y.Q → ℂ_[p]) u := fun u hu => by
      obtain ⟨f, -, k⟩ := k u hu
      simpa using (k 0 ζ ⟨by simp, fun v hv => by simp [pow_add, pow_mul, hm v hv]⟩).1
    replace z := twistedCocycle_mono z hN
    have := ((co N).2 _ _ (twistedCocycle_of_character_eq (cocycle_one_zero _) z o)).2.2.1 rfl
    rwa [← ((co N).2 _ _ z).1 1 _ o fun _ _ => rfl] at this
  have r2 := fun ψ c (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) => affine_matrix_cocycle_comp_openSubgroup mπ U H
  have t1 : ∀ n z (ψ : CharacterSpace₂ p O), IsExponentialOnLine l n z ψ → ∀ W : A.P, th X A.t (fun s => !![ψ.1 (A.π s)]) W 0 0 = A.bz 1 l W * z := fun n z ψ ov W => by
    obtain ⟨N, hN, k⟩ := koszulCocycle_eq_series_on_small_subgroup qe S hx ch hl i j n
    have q := twistedCocycle_character_rep ψ.2.1
    have := (fieldNaturality_holds p X hp _ _ _ _ _ (co_rc mπ U q.1 q.2.1 q.2.2) W W.2).2.2 _ !![z] (r2 _ _ hl.1) (gm_mono_germ (mπ.con N) fun s hs => by
      obtain ⟨f, -, k⟩ := k _ hs
      rw [Function.comp_apply, (k z ψ ov).1, rw_exp1]; rfl)
    exact congrFun (congrFun this 0) 0
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  let O' : OpenNormalSubgroup Y.Q := ⟨U, ⟨fun n m g => (ch (MulAut.conj g) (show Continuous fun x => g * x * g⁻¹ by fun_prop) n).2 m⟩⟩
  have m' : IsUnramifiedContinuousMap X A.t A.B (co_sub mπ O) A.π := co_mp mπ U (q := id) continuousOn_id fun _ _ _ _ => rfl
  have hα := norm_comp_generators_le_one_of_hb hx hl
  have k := fun ψ : CharacterSpace₂ p O => kc_cocycle_and_comp_eq_kv qe S hx ch ψ.2.1 i j
  refine ⟨fun n z ψ ov => funext fun W => ?_, fun V e φ he ⟨ρ, b, ok, hb⟩ eφ => ⟨⟨p ^ 37 / ‖ρ‖, fun n => ?_⟩, fun ψ f y o gj hy => ?_⟩⟩
  · exact (((cr' p X hp _ _ _ _ W.2).2 _ _ _).1 (r2 _ _ ψ.2.1) (r2 _ _ ψ.2.1)).1.trans ((t1 n z ψ ov W).trans (mul_comm _ _))
  · subst eφ
    have pp : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b, W ∈ X.PP A.t A.Bᶜ := fun W hW => ⟨hW.1.1, hW.1.2.1, (ok.2.2.2.1 _ hW.1.2.2).1⟩
    have r0 : 0 < ‖ρ‖ := norm_pos_iff.2 ok.1
    obtain ⟨F, φ, a1, a2⟩ := pullbackFamilyExists_of_formRules co_holds p X _ _ _ Y S _ m' O' h x hx (fun s hs => hs.2) _ i j V hα
    obtain ⟨a', c, ei⟩ := exists_iv_eq_sum_character_values (p := p) (generator_mem_subgroup₄ hx) n
    obtain ⟨s', a, f, R, M, r, b', e'⟩ := exists_common_radius_character_series_sum n a' (fun _ => c) (fun k => tr p (l ∘ x) n (k ·) F) fun k => (a1 n).1 _
    refine ⟨s', a, f, R, M, r, b', fun z ψ ov => ⟨?_, ?_⟩⟩
    · exact (a2 _ _ (k ψ).1 (k ψ).2).symm.trans (((a1 n).2 z _ (ov_comp_of_ow hx ov)).trans ((ei _ _ ψ.2.1).trans (e' _ _).symm))
    rw [div_mul_eq_mul_div, le_div_iff₀' r0]
    have np : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']; exact Padic.norm_p
    have nm : ‖(p : Qb p) ^ (n / (e + 1) + 25) * ρ‖ = (p : ℝ)⁻¹ ^ (n / (e + 1) + 25) * ‖ρ‖ := by rw [norm_mul, norm_pow, np]
    have le : ‖(p : Qb p) ^ (n / (e + 1) + 25) * ρ‖ ≤ ‖ρ‖ := nm ▸ mul_le_of_le_one_left r0.le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ p1.le))
    have sh := (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ ok _ ok.2.1 _ (norm_pos_iff.1 (nm ▸ by positivity)) le
    refine mul_le_pow_mul_rpow_of_inv_pow_mul_le n e p1 (nm ▸ gg_holds₂ p X hp _ _ (co_sub mπ O) _ _ _ _ _ sh (fun _ h => mπ.ft h.1) (r2 _ _ (k ψ).1) (fun s hs => norm_kc_le_one qe S hx ch ψ i j hs.2) (fun W hW => ?_) _ sh.2.1)
    have hW' : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ _ := ⟨⟨hW.1.1, hW.1.2.1, Metric.closedBall_subset_closedBall le hW.1.2.2⟩, hW.2⟩
    rw [show th X A.t (fun s => !![(ψ.1 ∘ A.π) s]) W 0 0 = _ from t1 n z ψ ov ⟨W, pp W hW'⟩, norm_mul _ z, nm]
    exact rw_num n e p1 r0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ov.1 (nm ▸ mem_closedBall_iff_norm.1 hW.1.2.2)
      ((hb ⟨W, pp W hW'⟩ hW').trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ p1.le)))
  subst eφ
  obtain ⟨g, hg⟩ := rw_e mp hp hα
  have a : ∀ d, HasSeriesValuesNearZero (kv i j g d) fun z => kv i j (fun d => sv (g d) z) d := fun d => ((hg i).2.1.mul mp hp (hasSeriesValuesNearZero_dualVector j d)).sub mp hp ((hg j).2.1.mul mp hp (hasSeriesValuesNearZero_dualVector i d))
  obtain ⟨M, hM⟩ := rw_unif a
  obtain ⟨E, e1, e2⟩ := (layerRepresentationCorner_of_hypothesis co_holds p X _ _ _ Y S _ m' O' h x hx fun s hs => hs.2).2 _ V _ M hα hM (by rw [symplecticForm_koszulVector, (hg i).1, (hg j).1]; ring)
  have z0 : ‖(0 : ℂ_[p])‖ < (p : ℝ)⁻¹ := by simpa using p0
  have ef : f = PowerSeries.X * E := HasSeriesValuesNearZero.eq mp hp (g := sv f) ⟨gj.1, fun _ _ => rfl⟩ (rw_X.mul mp hp (g' := sv E) ⟨e1, fun _ _ => rfl⟩) fun z hz => by
    obtain ⟨ξ, eξ⟩ := exists_character_eq_exp_mul_boundedHom hl hz
    have d : ξ.1 ∘ x - 1 = z • fun d => sv (g d) z := funext fun d => by
      have := (hasSeriesValuesNearZero_mul_exp_sub_one mp hp hα 1 d).2 z hz
      rw [(hg d).1, (rw_X.mul mp hp (hg d).2.1).2 z hz] at this
      simpa [eξ _ (generator_mem_subgroup₄ hx d)] using this.symm
    obtain ⟨c, c1, c2, -⟩ := (q3 ξ.1 (kv i j fun d => sv (g d) z) ξ.2.1).2 (by rw [symplecticForm_koszulVector, d]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    obtain ⟨Z, q⟩ := hZ ξ.1 V ξ.2.1
    rw [← gj.2 z ξ hz fun u hu => by rw [o u hu, one_mul, eξ u hu], ← e2 z hz ξ.1 c c1 fun d => ⟨eξ _ (generator_mem_subgroup₄ hx d), (congrFun c2 d).trans ((a d).2 z hz).symm⟩]
    refine (q _ (k ξ).1).1.trans (Eq.trans ?_ (congrArg (z * ·) (q c c1).1.symm))
    simp only [(k ξ).2, c2, d, symplecticForm_koszulVector, Pi.smul_apply, smul_eq_mul]; ring
  subst ef
  refine ⟨by simp, ?_⟩
  have q := hm_cocycle_and_comp_eq qe S hx ch (kv i j (l ∘ x))
  rw [PowerSeries.coeff_succ_X_mul, ← seriesValue_zero_eq_coeff_zero, ← e2 0 z0 1 _ q.1 fun d => ⟨by simp, (congrFun q.2 d).trans (by rw [(a d).2 0 z0]; simp only [seriesValue_zero_eq_coeff_zero, fun d => (hg d).2.2.1])⟩]
  exact (hy _).symm.trans (symplecticForm_koszulVector _ _ i j)
end ProPGrothendieck.HyperbolicCurves
