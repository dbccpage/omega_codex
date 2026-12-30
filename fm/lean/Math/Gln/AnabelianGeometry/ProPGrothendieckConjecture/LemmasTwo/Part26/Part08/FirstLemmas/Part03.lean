import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part20

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative Topology
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_invariant_denominator {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {O : OpenSubgroup X.P} (h4 : H4) {u y} (t : Transcendental (Qb p) u) (yO : y ∈ fx (Qb p) X.T.af O) (yt : Transcendental (Qb p) y) (yr : HasNoPoleOverDisc p u y) (z : X.T.KK) :
    ∃ q ∈ fx (Qb p) X.T.af O, q ≠ 0 ∧ ∀ d ∈ O, HasNoPoleOverDisc p u (X.T.af d (q * z)) ∧ ∀ w, LiesOverDiscBoundary p w u → w (X.T.af d (q * z)) ≤ 1 := by
  obtain ⟨q, q0, hq⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1 ((T.B.isAlgebraic_adjoin_branchedGaloisCover X.T yt).1 z)).exists_integral_multiple
  have lo (x : Algebra.adjoin (Qb p) {y}) : x.1 ∈ fx (Qb p) X.T.af O := adjoin_simple_le_iff.2 yO (algebra_adjoin_le_adjoin _ _ x.2)
  obtain ⟨n, hn⟩ := ((eventually_all_finite (isLocallyConstant_orbit_map₂ X.T.lin.2 (q * z)).range_finite).2 fun a _ => show ∀ᶠ n in atTop, ∀ w, LiesOverDiscBoundary p w u → ‖(p : Qb p)‖ ^ n * w a ≤ 1 from by
    obtain ⟨S, hS⟩ := exists_finset_liesOverDiscBoundary_on_adjoin h4 t (T.B.isAlgebraic_adjoin_branchedGaloisCover X.T t) a 0
    refine ((eventually_all_finset S).2 fun w _ => ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_natCast_prime_lt_one₂ (p := p))).mul_const (w a)).eventually_le_const (by simp : 0 * w a < 1)).mono fun n h w g => ?_
    obtain ⟨v, v1, -, v3⟩ := hS w g
    rw [v3 _ (subset_adjoin _ _ (by simp))]
    exact h v v1).exists
  refine ⟨algebraMap (Qb p) _ (p ^ n) * q, mul_mem (IntermediateField.algebraMap_mem _ _) (lo q),
    mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))) (by simpa using q0), fun d o => ?_⟩
  rw [mul_assoc, map_mul, X.T.lin.1]
  refine ⟨fun V c pl c1 l => mul_mem (algebraMap_const_mem_place pl _) ?_, fun w g => ?_⟩
  · have le : ∀ x ∈ Algebra.adjoin (Qb p) {y}, x ∈ V := fun x o => by
      induction o using Algebra.adjoin_induction with
      | mem x o => exact o ▸ yr V c pl c1 l
      | algebraMap r => exact algebraMap_const_mem_place pl r
      | add _ _ _ _ a b => exact add_mem a b
      | mul _ _ _ _ a b => exact mul_mem a b
    let φ : Algebra.adjoin (Qb p) {y} →+* V := (Algebra.adjoin (Qb p) {y}).val.toRingHom.codRestrict V fun x => le x x.2
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hq.map_of_comp_eq φ (X.T.af d : X.T.KK →+* X.T.KK) (RingHom.ext fun x => ((tower_mem_fixedField_iff X.T _ _).1 (lo x) d o).symm))
    exact (show x.1 = X.T.af d (q * z) from hx) ▸ x.2
  · rw [map_mul, g.1.2, norm_pow]
    exact hn _ ⟨d, rfl⟩ w g
theorem unramifiedTowersVanish_of_lemmas (h4 : H4) (nz : ZeroFreeDiscConjugatesMissPoint) (sm : InertiaFieldSmooth) (_ : F1) (h5 : G5) (dp : LastStepIsDerivationSeries) : UnramifiedTowersVanish := by
  intro p hp X ζ O τ z ct w₂ y₂ t e ξ g₂ l₂ ht nc hyp
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨α, β, sf⟩ := X.sq.2 O p hp.out
  obtain ⟨U₁, o₁, f₁⟩ := frattini_exists_isOpen_le_ker_zmod_characters sf
  obtain ⟨u, uO, iw, tc, ⟨y, yO, yt, yr⟩, hS⟩ := nz p X ζ O τ z ct w₂ w₂ y₂ y₂ ξ ⟨U₁.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ o₁⟩ (Subgroup.map_subtype_le _) g₂ g₂ l₂
  replace hS := hS _ rfl
  have tr : Transcendental (Qb p) u := by simpa using transcendental_of_discValueCondition (iw 1 O.one_mem).1
  obtain ⟨S, fS, s1, s2⟩ := exists_finite_gs_orbit_representatives h4 sm uO tr
  have sg : ∀ w ∈ insert w₂ S, (∃ y, LiesOverDiscBoundary p w y) ∧ (w = w₂ ∨ w = w₂ ∨ LiesOverDiscBoundary p w u) := fun w m => m.elim (fun q => ⟨⟨y₂, q ▸ g₂⟩, .inl q⟩) fun q => ⟨⟨u, s1 w q⟩, .inr (.inr (s1 w q))⟩
  obtain ⟨ω₁, -, -, l₁, -⟩ := hS 1 one_pos
  refine prime_dvd_on_ker_of_dvd_second_difference X.odd nc (((eventually_all_finite (fS.insert w₂)).2 fun w m => abs_truncatedSeriesOperator_sub_action_le sm dp z (sg w m).1.choose_spec (by simpa using l₁ w (sg w m).2)).mono fun k hk s hs g hg => ?_)
  have ts : (τ s).toAdd = p ^ k := by rw [hs, map_pow, nc.1, toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, mul_one, Nat.cast_pow]
  have si : s.1 ∈ X.TowerInertiaSet w₂ := by
    obtain ⟨I, q, -⟩ := sm p X w₂ y₂ g₂
    rw [← q] at ht ⊢
    exact hs ▸ I.pow_mem ht _
  obtain ⟨ce, ad, -⟩ := nc.2 (k + 1)
  have af : ∀ a ∈ CurveTowers.X.E.LevelSubgroupAt τ (k + 1), ∀ b ∈ CurveTowers.X.E.LevelSubgroupAt τ (k + 1), e (k + 1) (s⁻¹ * (a * b) * s) - e (k + 1) (a * b) = e (k + 1) (s⁻¹ * a * s) - e (k + 1) a + (e (k + 1) (s⁻¹ * b * s) - e (k + 1) b) := fun a m b n => by
    rw [show s⁻¹ * (a * b) * s = s⁻¹ * a * s * (s⁻¹ * b * s) by group, ad _ (conj_mem_level₄ τ s m) _ (conj_mem_level₄ τ s n), ad a m b n]; ring
  obtain ⟨U, oU, nU, iU, mU⟩ := exists_open_normal_pPower_index_of_conjugates_dvd τ ct (k + 1) (f := fun d => e (k + 1) (s⁻¹ * d * s) - e (k + 1) d) ((ce.comp (by fun_prop) fun d m => conj_mem_level₄ τ s m).sub ce) af
  let O' : OpenSubgroup X.P := ⟨U.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ oU⟩
  have le : O'.toSubgroup ≤ O := Subgroup.map_subtype_le _
  have mO (d : O.toSubgroup) : d.1 ∈ O'.toSubgroup ↔ d ∈ U := Subgroup.mem_map_iff_mem Subtype.val_injective
  have tc' := h5 p X O _ O' w₂ u le (by rw [show O'.toSubgroup.subgroupOf O = U from Subgroup.ext mO]; exact ⟨oU, nU, iU⟩) tc (fun d m => (iw d m).1) (fun l c => Subgroup.map_mono (f₁ l c)) g g.2
  have fa (a) : a ∈ fx (Qb p) X.T.af O' ↔ ∀ d ∈ U, X.T.af d.1 a = a := (tower_mem_fixedField_iff X.T _ _).trans ⟨fun h d m => h _ ((mO d).2 m), fun h d m => h ⟨d, le m⟩ ((mO _).1 m)⟩
  let B := {a | ∀ d ∈ O, X.T.af d a ∈ Bd u (fx (Qb p) X.T.af O')}
  have b1 : B ⊆ Bd u (fx (Qb p) X.T.af O') := fun a m => by simpa using m 1 O.one_mem
  have bd (o : O.toSubgroup) : ∀ a ∈ B, X.T.af o a ∈ B := fun a m d n => by rw [← tower_action_mul_apply]; exact m _ (mul_mem n o.2)
  have fi : ∀ w ∈ insert w₂ S, ∀ a ∈ B, ∀ d : O.toSubgroup, d.1 ∈ X.TowerInertiaSet w → d ∈ CurveTowers.X.E.LevelSubgroupAt τ (k + 1) → X.T.af d a = a := fun w m a n d d1 d2 =>
    let ⟨_, q1, q2⟩ := (hk w m).1
    (fa a).1 (b1 n).1 d ((mU d).2 ⟨d2, denominators_key sm ad (fun w y => hyp w y _) (sg w m).1.choose_spec q1 (toAdd.injective (q2.trans ts.symm)) d1 d2⟩)
  have cm : ∀ a ∈ B, X.T.af s (X.T.af g a) = X.T.af g (X.T.af s a) := fun a m => by
    refine sub_eq_zero.1 (w₂.eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε ε0 => ?_) (w₂.nonneg _)))
    obtain ⟨δ, δ0, li⟩ := tc' ε ε0
    have sm (c r : ℝ) (r0 : 0 < r) : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * c ≤ r :=
      nhdsWithin_le_nhds ((continuous_mul_const c).continuousAt.eventually_le_const (by simpa))
    obtain ⟨η, ⟨⟨η1, η2⟩, η3⟩, η0⟩ := ((((sm 1 1 one_pos).and (sm (w₂ a) δ δ0)).and (sm (w₂ (X.T.af g a)) ε ε0)).and self_mem_nhdsWithin).exists
    obtain ⟨N, hN⟩ := ((eventually_all_finite (fS.insert w₂)).2 fun w m => (hk w m).2 η η0).exists
    obtain ⟨γ, hγ, γ0⟩ := (((eventually_all_finite (fS.insert w₂)).2 hN).and self_mem_nhdsWithin).exists
    obtain ⟨ω, ωO, rg, ld, -⟩ := hS γ γ0
    let θ : Module.End (Qb p) X.T.KK := (((p : X.T.KK) ^ (k + 1) / ω) • X.D).toLinearMap
    have hθ (a) : θ a = p ^ (k + 1) * X.D a / ω := div_mul_eq_mul_div _ _ _
    have es (w m a n) := hγ w m ω ωO θ (ld w (sg w m).2) hθ a (fi w m a n)
    have co (o : O.toSubgroup) (a) : X.T.af o (truncatedSeriesOperator (ζ 1) N θ a) = truncatedSeriesOperator (ζ 1) N θ (X.T.af o a) :=
      rel_truncatedSeriesOperator (fun a b => X.T.af o a = b) _ _ _ (fun c a b q => by rw [CurveTowers.F.fieldAction_smul, q]) (fun a b a' b' q q' => by rw [map_add, q, q'])
        (fun a b q => by rw [hθ, hθ, map_div₀, map_mul, map_pow, map_natCast, ← derivation_action_comm₂, q, (tower_mem_fixedField_iff X.T _ _).1 ωO _ o.2]) rfl
    have r1 : ∀ a ∈ B, truncatedSeriesOperator (ζ 1) N θ a ∈ Bd u (fx (Qb p) X.T.af O') := fun a m => by
      refine ⟨(fa _).2 fun d n => by rw [co, (fa a).1 (b1 m).1 d n], rel_truncatedSeriesOperator (fun a _ => HasNoPoleOverDisc p u a) _ _ _ (fun c a _ q => rg_smul₂ c q) (fun a b a' b' q q' V c x y z => add_mem (q V c x y z) (q' V c x y z))
        (fun a b q V c x y z => by rw [hθ, mul_div_assoc]; exact mul_mem (pow_mem (natCast_mem V p) _) (rg a q V c x y z)) (b := a) (b1 m).2.1, fun w q => ?_⟩
      obtain ⟨v, v1, o', v2⟩ := s2 w q
      let o : O.toSubgroup := ⟨o', Subgroup.map_subtype_le _ o'.2⟩
      obtain ⟨r, q1, q2⟩ := (hk v (.inr v1)).1
      rw [v2, show X.T.af o' = X.T.af o from rfl, co, ← sub_add_cancel (truncatedSeriesOperator _ _ _ _) (X.T.af r (X.T.af o a))]
      exact ((s1 v v1).1.1 _ _).trans (max_le ((es v (.inr v1) _ (bd o a m) r q1 q2).trans ((mul_le_mul_of_nonneg_left ((b1 (bd o a m)).2.2 v (s1 v v1)) (le_of_lt η0)).trans η1))
        ((b1 (bd r _ (bd o a m))).2.2 v (s1 v v1)))
    have := li (truncatedSeriesOperator (ζ 1) N θ a - X.T.af s a) (fun d n => by
      have i := r1 _ (bd ⟨d, n⟩ a m)
      have j := bd s a m d n
      rw [map_sub, co ⟨d, n⟩]
      exact ⟨sub_mem i.1 j.1, fun V c x y z => sub_mem (i.2.1 V c x y z) (j.2.1 V c x y z), fun w q => (val_sub_le_max q.1 _ _).trans (max_le (i.2.2 w q) (j.2.2 w q))⟩) ((es _ (.inl rfl) a m s si ts).trans η2)
    rw [map_sub, co] at this
    rw [zero_add, ← sub_sub_sub_cancel_left _ _ (truncatedSeriesOperator (ζ 1) N θ (X.T.af g a))]
    exact (val_sub_le_max g₂.1 _ _).trans (max_le this ((es _ (.inl rfl) _ (bd g a m) s si ts).trans η3))
  have cU : g⁻¹ * (s⁻¹ * g * s) ∈ U := (mO _).1 (CurveTowers.F.mem_of_forall_fixedField_act_eq X.T _ O'.isOpen _ fun x m => by
    obtain ⟨q, q3, q0, q2⟩ := exists_invariant_denominator h4 tr yO yt yr x
    have := cm (q * x) fun o n => ⟨(fa _).2 fun d i => by
      rw [← tower_action_mul_apply, ← mul_inv_cancel_left o (d * o), ← mul_assoc o⁻¹, tower_action_mul_apply]
      exact congrArg _ ((fa _).1 (mul_mem (tower_fixedField_antitone₂ le q3) m) _ (nU.conj_mem' d i ⟨o, n⟩)), q2 o n⟩
    apply mul_left_cancel₀ q0
    rw [← (tower_mem_fixedField_iff X.T _ _).1 q3 _ (g⁻¹ * (s⁻¹ * g * s)).2, ← map_mul, (tower_mem_fixedField_iff X.T _ _).1 q3 _ (g⁻¹ * (s⁻¹ * g * s)).2, mul_assoc s⁻¹]
    simp only [Subgroup.coe_mul, tower_action_mul_apply]
    rw [← this, ← tower_action_mul_apply, ← tower_action_mul_apply, ← tower_action_mul_apply]
    simp)
  have := af g (mem_level_of_map_eq_one τ hg) _ ((mU _).1 cU).1
  rw [mul_inv_cancel_left] at this
  rw [this, add_sub_cancel_left]
  simpa only [inv_one, one_mul, mul_one] using ((mU _).1 cU).2 1
theorem bs_of_h4_nx_sm_f1_g5_dp : H4 → ZeroFreeDiscConjugatesMissPoint → InertiaFieldSmooth → F1 → G5 → LastStepIsDerivationSeries → UnramifiedTowersVanish := unramifiedTowersVanish_of_lemmas
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
