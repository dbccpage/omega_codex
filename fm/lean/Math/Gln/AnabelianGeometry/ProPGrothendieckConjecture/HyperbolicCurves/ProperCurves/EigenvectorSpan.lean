import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.RowIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.WeightBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {κ : MulAut Q} {ψ c c' : Q → ℂ_[p]} {u : Q}
theorem p3_exp : ∃ G : ℂ_[p] → ℂ_[p], Tendsto G (𝓝 0) (𝓝 1) ∧ ∀ y, NormedSpace.exp y - 1 = y * G y := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have d := hasDerivAt_exp_zero_of_radius_pos (𝕂 := ℂ_[p]) (lt_of_lt_of_le (by simp)
    (FormalMultilinearSeries.le_radius_of_bound _ 1 (r := (p : NNReal)⁻¹) fun n => by
      rw [NormedSpace.expSeries, norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one, NNReal.coe_inv, inv_pow, NNReal.coe_natCast, mul_inv_le_iff₀ (by positivity), one_mul]
      exact norm_factorial_inv_le_pow Fact.out mp_norm_p n))
  refine ⟨dslope NormedSpace.exp 0, ?_, fun y => by simpa using (sub_smul_dslope NormedSpace.exp 0 y).symm⟩
  have := continuousAt_dslope_same.2 d.differentiableAt
  rwa [ContinuousAt, dslope_same, d.deriv] at this
def autDifferenceQuotient (κ : MulAut Q) (f : Q → ℂ_[p]) (k : ℕ) (u : Q) : ℂ_[p] := ((p : ℂ_[p]) ^ k)⁻¹ * (f ((κ ^ p ^ k) u) - f u)
omit [TopologicalSpace Q] in
theorem log_eq_of_tendsto_autDifferenceQuotient {a : ℂ_[p]} (h : Tendsto (autDifferenceQuotient κ c · u) atTop (𝓝 a)) : lg κ c u = a := h.limUnder_eq
theorem p3_p0 (k : ℕ) : (p : ℂ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
theorem p3_pt : Tendsto (fun k : ℕ => (p : ℂ_[p]) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mp_norm_p (p := p) ▸ inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
omit [TopologicalSpace Q] in
theorem p3_val {a : ℂ_[p]} (h : Tendsto (autDifferenceQuotient κ c · u) atTop (𝓝 a)) : Tendsto (fun k => c ((κ ^ p ^ k) u)) atTop (𝓝 (c u)) := by
  simpa only [autDifferenceQuotient, mul_inv_cancel_left₀ (p3_p0 _), add_sub_cancel, zero_mul, add_zero] using (p3_pt.mul h).const_add (c u)
omit [Fact p.Prime] in
theorem p3_con (k : Continuous κ) (n : ℕ) : Continuous ⇑(κ ^ n) := by
  induction n with
  | zero => exact continuous_id
  | succ n h => rw [pow_succ]; exact h.comp k
variable (p O) in
def quotientsConvergeUniformly (κ : MulAut Q) : Prop := Continuous κ ∧ ∀ ψ c : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → TendstoUniformlyOn (autDifferenceQuotient κ c) (lg κ c) atTop O
theorem quotientsConvergeUniformly_of_trivialOnFrattini {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (qe : CharacterDiscOfFreeGroup) (p1 : P1) (S : NodalCurveWithGroup p Y.Q Y.g) (sx : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) {κ : MulAut Y.Q} (sm : ActsTriviallyOnFrattiniQuotient p O κ) : quotientsConvergeUniformly p O κ := by
  classical
  refine ⟨sm.1, fun ψ c z => ?_⟩
  obtain ⟨e1, -, e3⟩ := qe p Y S O h x sx ch
  have xO : ∀ i, x i ∈ O := fun i => sx.2.elim fun z o => o.1 i ▸ (z i).2
  obtain ⟨c₀, z₀, a, b⟩ := (e3 ψ _ (dp_z0 z)).2 (symplecticForm_self₃ _)
  have e := (((systemsCocyclesSecondHomology_holds p Y O).2 h x sx).2.2.1 _ _ _ _ z₀ (cocycle_character_sub_one₂ z) rfl).2 a
  obtain ⟨M, hM⟩ := (p1 p Y S O h x sx ch κ sm).2 ‖ψ ∘ x - 1‖ ((pi_norm_lt_iff one_pos).2 ((e1 (ψ ∘ x)).2
    ⟨⟨fun u => if u ∈ O then ψ u else 0, d1_mono le_rfl (dp_z0 z) fun u m => if_pos m, fun u m => if_neg m⟩, funext fun i => if_pos (xO i)⟩))
  obtain ⟨B, hB⟩ := (O.isClosed_of_isOpen sx.1).isCompact.exists_bound_of_continuousOn z.2.1
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℂ_[p] (max B 0)
  have t0 : 0 < ‖t‖ := (le_max_right _ _).trans_lt ht
  replace hM := hM κ sm ψ _ (d1_lin t⁻¹ z (dp_z0 z)) fun u m => ⟨(congrArg norm (e m)).symm.trans_le (b u m), by
    simpa [inv_mul_le_one₀ t0] using (hB u m).trans ((le_max_left _ _).trans ht.le)⟩
  have T : TendstoUniformlyOn (autDifferenceQuotient κ c) (t • lg κ (t⁻¹ • c + 0)) atTop O := Metric.tendstoUniformlyOn_iff.2 fun ε ε0 =>
    (((p3_pt (p := p)).norm.const_mul (‖t‖ * M)).eventually (eventually_lt_nhds (by simpa using ε0))).mono fun k hk u m => by
      refine lt_of_le_of_lt ?_ hk
      have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have := (hM u m k).1
      rw [dist_comm, dist_eq_norm, show autDifferenceQuotient κ c k u - (t • lg κ (t⁻¹ • c + 0)) u = t * ((p : ℂ_[p]) ^ k)⁻¹ *
        ((t⁻¹ • c + 0) ((κ ^ p ^ k) u) - (t⁻¹ • c + 0) u - (p : ℂ_[p]) ^ k * lg κ (t⁻¹ • c + 0) u) from by
          have := norm_pos_iff.1 t0
          have := p3_p0 (p := p) k
          simp only [autDifferenceQuotient, add_zero, Pi.smul_apply, smul_eq_mul]; field_simp, norm_mul, norm_mul, norm_inv, norm_pow, mp_norm_p, inv_pow, inv_inv, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ t0.le
      rw [le_mul_inv_iff₀ (by positivity)]
      exact le_of_eq_of_le (by ring) this
  exact T.congr_right fun u m => (log_eq_of_tendsto_autDifferenceQuotient (T.tendsto_at m)).symm
variable (O) in
structure p3O (T : (Q → ℂ_[p]) → Q → ℂ_[p]) : Prop where
  cg : ∀ O' : Subgroup Q, SubgroupLayerCondition O' → ∀ c c', Set.EqOn c c' O' → Set.EqOn (T c) (T c') O'
  lin : ∀ ψ c c' (a : ℂ_[p]), NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ c' → ∀ u ∈ O, T (a • c + c') u = a * T c u + T c' u
  con : ∀ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ContinuousOn (T c) O
  lb : ∀ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∀ a ∈ O, ∀ b ∈ O, T c (a * b) = T c a + T (ψ - 1) a * c b + ψ a * T c b
  ex : ∀ l (ζ : CharacterSpace₂ p O) z ψ, IsBoundedHom O l → Tr ζ → ‖z‖ < (p : ℝ)⁻¹ → (∀ u ∈ O, ψ u = ζ.1 u * NormedSpace.exp (z * l u)) → ∀ u ∈ O, T (ψ - 1) u = ψ u * z * T l u
theorem p3_op (hp : p ≠ 2) (ch : SubgroupLayerCondition O) (h : quotientsConvergeUniformly p O κ) : p3O O (lg (p := p) κ) := by
  classical
  have t := fun ψ c z u (m : u ∈ O) => (h.2 ψ c z).tendsto_at m
  have kO := fun n u (m : u ∈ O) => (ch _ (p3_con h.1 n) u).2 m
  refine ⟨fun O' ch' c c' e u m => congrArg (limUnder atTop) (funext fun k => by rw [e m, e ((ch' _ (p3_con h.1 _) u).2 m)]), fun ψ c c' a z z' u m =>
    log_eq_of_tendsto_autDifferenceQuotient ((((t _ _ z u m).const_mul a).add (t _ _ z' u m)).congr fun k => by simp only [autDifferenceQuotient, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring),
    fun ψ c z => (h.2 ψ c z).continuousOn (Frequently.of_forall fun k => continuousOn_const.mul ((z.2.1.comp (p3_con h.1 _).continuousOn (kO _)).sub z.2.1)),
    fun ψ c z a m b n => log_eq_of_tendsto_autDifferenceQuotient ((((t _ _ z a m).add ((t _ _ (cocycle_character_sub_one₂ z) a m).mul (p3_val (t _ _ z b n)))).add ((t _ _ z b n).const_mul (ψ a))).congr fun k => ?_),
    fun l ζ z ψ hl ⟨μ, tr⟩ hz e u m => log_eq_of_tendsto_autDifferenceQuotient ?_⟩
  · simp only [autDifferenceQuotient, map_mul, (z.2.2.2 _ m _ n).2, (z.2.2.2 _ (kO _ a m) _ (kO _ b n)).2, Pi.sub_apply, Pi.one_apply]
    ring
  · obtain ⟨G, G1, G2⟩ := p3_exp (p := p)
    have a := t _ _ hl.1 u m
    have b : ∀ᶠ k in atTop, ζ.1 ((κ ^ p ^ k) u) = ζ.1 u := by
      have := (p3_val (t _ _ (cocycle_character_sub_one₂ ζ.2.1) u m)).add_const 1
      simp only [Pi.sub_apply, Pi.one_apply, sub_add_cancel] at this
      refine (this.eventually (((Polynomial.nthRoots (p ^ μ) (1 : ℂ_[p])).toFinset.erase (ζ.1 u)).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))).mono fun k => ?_
      simp [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos μ), tr _ (kO _ u m)]
    have d := G1.comp (by simpa using ((p3_val a).sub_const (l u)).const_mul z)
    refine Tendsto.congr' (b.mono fun k hk => ?_) (by simpa using (a.mul d).const_mul (ψ u * z))
    have w : ‖z * (l ((κ ^ p ^ k) u) - l u)‖ ≤ (p : ℝ)⁻¹ := by
      rw [mul_sub, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_mul_line_le_inv hl hz (kO _ u m)) (norm_neg (z * l u) ▸ norm_mul_line_le_inv hl hz m))
    have := ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ _ (norm_mul_line_le_inv hl hz m) w).2.2 (.all _ _)
    rw [← mul_add, add_sub_cancel, eq_add_of_sub_eq (G2 (z * (_ - _)))] at this
    simp only [autDifferenceQuotient, Pi.sub_apply, Pi.one_apply, e _ m, e _ (kO _ u m), hk, this]
    ring
theorem condition_of_mem_span_operators {S : Set ((Q → ℂ_[p]) → Q → ℂ_[p])} (h : ∀ T ∈ S, p3O O T) : ∀ T ∈ Submodule.span ℂ_[p] S, p3O O T := fun T m => by
  induction m using Submodule.span_induction with
  | mem T m => exact h T m
  | zero => exact ⟨fun _ _ _ _ _ _ _ => rfl, by simp, fun _ _ _ => continuousOn_const, by simp, by simp⟩
  | add T T' _ _ a b => exact ⟨fun O' ch c c' e u m => congrArg₂ (· + ·) (a.cg O' ch c c' e m) (b.cg O' ch c c' e m),
      fun ψ c c' t z z' u m => by simp only [Pi.add_apply T, Pi.add_apply (T _), a.lin ψ c c' t z z' u m, b.lin ψ c c' t z z' u m]; ring,
      fun ψ c z => (a.con ψ c z).add (b.con ψ c z), fun ψ c z u m v n => by simp only [Pi.add_apply, a.lb ψ c z u m v n, b.lb ψ c z u m v n]; ring,
      fun l ζ z ψ h t o e u m => by simp only [Pi.add_apply, a.ex l ζ z ψ h t o e u m, b.ex l ζ z ψ h t o e u m]; ring⟩
  | smul s T _ a => exact ⟨fun O' ch c c' e u m => congrArg (s * ·) (a.cg O' ch c c' e m),
      fun ψ c c' t z z' u m => by simp only [Pi.smul_apply s, smul_eq_mul, a.lin ψ c c' t z z' u m]; ring,
      fun ψ c z => (a.con ψ c z).const_smul s, fun ψ c z u m v n => by simp only [Pi.smul_apply, smul_eq_mul, a.lb ψ c z u m v n]; ring,
      fun l ζ z ψ h t o e u m => by simp only [Pi.smul_apply, smul_eq_mul, a.ex l ζ z ψ h t o e u m]; ring⟩
theorem exists_mem_span_log_conj_equivariant (ch : SubgroupLayerCondition O) {K : Set (MulAut Q)} (h : ∀ μ ∈ K, quotientsConvergeUniformly p O μ ∧ κ * μ * κ⁻¹ ∈ K) (σ : padicAbsGaloisGroup p) : ∀ T ∈ Submodule.span ℂ_[p] (lg '' K), ∃ T' ∈ Submodule.span ℂ_[p] (lg '' K),
    ∀ ψ c c' : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → (∀ u ∈ O, c' (κ u) = σ • c u) → ∀ u ∈ O, T' c' (κ u) = σ • T c u := fun T m => by
  induction m using Submodule.span_induction with
  | mem T m =>
    obtain ⟨μ, m, rfl⟩ := m
    refine ⟨_, Submodule.subset_span ⟨_, (h μ m).2, rfl⟩, fun ψ c c' z e u n => log_eq_of_tendsto_autDifferenceQuotient ((((galoisExtendCompletion_continuous σ).tendsto _).comp (((h μ m).1.2 ψ c z).tendsto_at n)).congr fun k => ?_)⟩
    simp only [autDifferenceQuotient, Function.comp_apply, conj_pow, MulAut.mul_apply, MulAut.inv_apply_self, e u n, e _ ((ch _ (p3_con (h μ m).1.1 _) u).2 n), map_mul, map_inv₀, map_pow, map_natCast, map_sub]
    rfl
  | zero => exact ⟨0, zero_mem _, fun _ _ _ _ _ _ _ => (map_zero (galoisExtendCompletion σ)).symm⟩
  | add _ _ _ _ a b =>
    obtain ⟨T, m, a⟩ := a
    obtain ⟨T', n, b⟩ := b
    exact ⟨_, add_mem m n, fun ψ c c' z e u o => (congrArg₂ _ (a ψ c c' z e u o) (b ψ c c' z e u o)).trans (map_add (galoisExtendCompletion σ) _ _).symm⟩
  | smul s _ _ a =>
    obtain ⟨T, m, a⟩ := a
    exact ⟨_, Submodule.smul_mem _ (σ • s) m, fun ψ c c' z e u o => (congrArg (σ • s * ·) (a ψ c c' z e u o)).trans (k2_m σ _ _).symm⟩
variable {T : (Q → ℂ_[p]) → Q → ℂ_[p]} (h : p3O O T)
include h
theorem p3_z0 (m : u ∈ O) : T 0 u = 0 := by simpa using h.lin 1 0 0 1 (d1_zero O) (d1_zero O) u m
theorem cocycle_map_of_map_character_sub_one_eq_zero (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (e : ∀ u ∈ O, T (ψ - 1) u = 0) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (T c) :=
  ⟨z.1, h.con ψ c z, z.2.2.1, fun a m b n => ⟨(z.2.2.2 a m b n).1, by rw [h.lb ψ c z a m b n, e a m, zero_mul, add_zero]⟩⟩
theorem p3_sum {I : Type} (s : Finset I) (a : I → ℂ_[p]) {f : I → Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hf : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (f i)) :
    NodalCurveWithGroup.IsCharacterCocyclePair O ψ (∑ i ∈ s, a i • f i) ∧ ∀ u ∈ O, T (∑ i ∈ s, a i • f i) u = ∑ i ∈ s, a i * T (f i) u := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨z, fun u m => p3_z0 h m⟩
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    exact ⟨d1_lin _ (hf i) ih.1, fun u m => by rw [h.lin ψ _ _ _ (hf i) ih.1 u m, ih.2 u m]⟩
omit h
theorem weightedGaloisAction_eigenvector_induction (tt : TT) (hp : p ≠ 2) {I : Type} [Finite I] (U : OpenSubgroup (padicAbsGaloisGroup p)) (w : I → ℤ) {W Φ : (I → ℂ_[p]) → Prop} (W1 : ∀ (a : ℂ_[p]) v v', W v → W v' → W (a • v + v'))
    (W2 : ∀ σ ∈ U, ∀ v, W v → W (weightedGaloisAction w σ v)) (F0 : Φ 0) (F1 : ∀ (a : ℂ_[p]) v v', Φ v → Φ v' → Φ (a • v + v'))
    (F2 : ∀ v j, W v → v j = 1 → (∀ σ ∈ U, weightedGaloisAction w σ v = cyclotomicScalar σ ^ w j • v) → (∀ i, w i ≠ w j → v i = 0) → Φ v) : ∀ v, W v → Φ v := by
  intro v hv
  induction' hn : (Function.support v).ncard using Nat.strong_induction_on with n ih generalizing v
  have st : ∀ d, W d → (∀ i, v i = 0 → d i = 0) → ∀ j, v j ≠ 0 → d j = 0 → Φ d := fun d hd a j b c =>
    ih _ (hn ▸ Set.ncard_lt_ncard ⟨fun i hi e => hi (a i e), fun s => s b c⟩ (Set.toFinite _)) d hd rfl
  by_cases v0 : v = 0
  · exact v0 ▸ F0
  obtain ⟨j, vj⟩ := Function.ne_iff.1 v0
  replace vj : v j ≠ 0 := vj
  by_cases c : ∃ d, W d ∧ (∀ i, v i = 0 → d i = 0) ∧ d j = 0 ∧ ∃ i, d i ≠ 0
  · obtain ⟨d, hd, a, b, i, di⟩ := c
    simpa using F1 (v i / d i) _ _ (st d hd a j vj b) (st _ (W1 (-(v i / d i)) _ _ hd hv) (fun k e => by simp [e, a k e]) i (fun e => di (a i e)) (by simp [di]))
  push Not at c
  have m : W ((v j)⁻¹ • v) := by simpa [sub_smul] using W1 ((v j)⁻¹ - 1) v v hv hv
  have e : ∀ σ ∈ U, weightedGaloisAction w σ ((v j)⁻¹ • v) = cyclotomicScalar σ ^ w j • (v j)⁻¹ • v := fun σ s => funext fun i => by
    have z : σ • (0 : ℂ_[p]) = 0 := map_zero (galoisExtendCompletion σ)
    have o : σ • (1 : ℂ_[p]) = 1 := map_one (galoisExtendCompletion σ)
    have := c _ (W1 (-cyclotomicScalar σ ^ w j) _ _ m (W2 σ s _ m)) (fun k e => by simp only [weightedGaloisAction, Pi.add_apply, Pi.smul_apply, e, smul_eq_mul, mul_zero, z, add_zero])
      (by simp only [weightedGaloisAction, Pi.add_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ vj, o]; ring) i
    rw [neg_smul, Pi.add_apply, Pi.neg_apply, neg_add_eq_zero] at this
    exact this.symm
  simpa [vj] using F1 (v j) _ _ (F2 _ j m (inv_mul_cancel₀ vj) e fun i n => (tt p U _ hp).1 (w j - w i) (fun σ s => by
    have a : cyclotomicScalar σ ^ w i * _ = cyclotomicScalar σ ^ w j * _ := congrFun (e σ s) i
    rw [zpow_sub₀ (cyclotomicScalar_ne_zero σ), div_mul_eq_mul_div, ← a, mul_div_cancel_left₀ _ (zpow_ne_zero _ (cyclotomicScalar_ne_zero σ))]) (sub_ne_zero.2 n.symm)) F0
end ProPGrothendieck.HyperbolicCurves
