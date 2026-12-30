import Gln.GaussianModel.AllRanks.Ball.Gap.Spread

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false

variable {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℚ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousConstSMul ℚ Q]
  [LocallyCompactSpace Q] [T2Space Q] [MeasureSpace Q] [BorelSpace Q] [(volume : Measure Q).IsAddHaarMeasure] [(volume : Measure Q).Regular]
  {φ : (Fin n → 𝔸) → ℝ} {f g : C(Q, ℝ)} {C s t : ℝ}

theorem waves_bounded (m : f ∈ waves Q) : ∃ C, ∀ x, |f x| ≤ C :=
  waves_induction m (fun _ _ => ⟨1, fun _ => abs_cos_le _⟩) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun x => norm_add_le_of_le (E := ℝ) (a x) (b x)⟩)
    fun c _ ⟨_, a⟩ => ⟨_, fun x => norm_mul_le_of_le (le_refl ‖c‖) (a x)⟩

theorem exists_bounded_waves (b : ∀ x, |f x| ≤ C) {Z} (c : IsCompact Z) {ε : ℝ} (p : 0 < ε) :
    ∃ g ∈ waves Q, (∀ x, |g x| ≤ C + ε) ∧ ∀ x ∈ Z, |g x - f x| ≤ ε := by
  obtain ⟨g, m, a⟩ := exists_waves f c (half_pos p)
  obtain ⟨A, l⟩ := waves_bounded m
  have o : -C ≤ C := neg_le_self ((abs_nonneg _).trans (b 0))
  obtain ⟨P, h⟩ := exists_polynomial_near_of_continuousOn (-A) A (fun t => projIcc _ _ o t) (by fun_prop) _ (half_pos p)
  have h (x) := h (g x) (abs_le.1 (l x))
  refine ⟨P.aeval g, Algebra.adjoin_singleton_le m (P.aeval_mem_adjoin_singleton ℝ g), fun x => ?_, fun x z => ?_⟩ <;> rw [Polynomial.aeval_continuousMap_apply]
  · linarith [h x, abs_le.2 (projIcc _ _ o (g x)).2, abs_sub_abs_le_abs_sub (P.eval (g x)) (projIcc _ _ o (g x))]
  · have := abs_projIcc_sub_projIcc (c := g x) (d := f x) o
    rw [projIcc_of_mem o (abs_le.1 (b x))] at this
    linarith [h x, a x z, abs_sub_le (P.eval (g x)) (projIcc _ _ o (g x)) (f x)]

theorem conv_bounded (σ : Meas Q) (C) : ∃ A, ∀ f : C(Q, ℝ), (∀ x, |f x| ≤ C) → ∀ x, |conv σ f x| ≤ A :=
  have ⟨_, A, _, w⟩ := exists_within σ
  ⟨C * A, fun f b x => w.abs_le (f := turn x f) ((abs_nonneg _).trans (b 0)) fun _ _ => b _⟩

namespace Motion.Frame
variable {M : Motion n Q} (F : M.Frame) {N : Euc (Fin F.ℓ) → ℝ}

def along (N : Euc (Fin F.ℓ) → ℝ) (f : C(Q, ℝ)) (y : Q) : ℝ := ∫ x, N x * f (y + F.ι x)

theorem integrable (h : IsGauss N) (b : ∀ x, |f x| ≤ C) (y) : Integrable fun x => N x * f (y + F.ι x) :=
  h.mul (f.continuous.comp (F.continuous_ι.const_add y)) fun _ => b _

theorem along_add (h : IsGauss N) (a : f ∈ waves Q) (b : g ∈ waves Q) (y) : F.along N (f + g) y = F.along N f y + F.along N g y := by
  simp only [along, ContinuousMap.add_apply, mul_add]
  exact integral_add (F.integrable h (waves_bounded a).choose_spec y) (F.integrable h (waves_bounded b).choose_spec y)

theorem along_smul (c : ℝ) (y) : F.along N (c • f) y = c * F.along N f y := by simp [along, mul_left_comm _ c, integral_const_mul]

theorem along_heatKernel_cosChar (p : 0 < t) (θ ξ y) : F.along (gaussianDensity t) (cosCharacter θ ξ) y = Real.exp (-M.q ξ * t) * (θ + ξ y).cos := by
  simp only [along, cosCharacter_apply, map_add, F.apply_ι, ← add_assoc, integral_heatKernel_mul_cos p, F.norm_Λ]

theorem heat_equation_along (m : g ∈ M.D) (b : ∀ x, |f x| ≤ C) (p : 0 < s) (l : s ≤ t) (y) :
    F.along (newton s t) (conv (M.lap g) f) y = F.along (gaussianDensity s) (conv (dens g) f) y - F.along (gaussianDensity t) (conv (dens g) f) y := by
  have pt := p.trans_le l
  have A := isGauss_newton (ℓ := F.ℓ) p l
  have S := isGauss_heatKernel (ℓ := F.ℓ) p
  have T := isGauss_heatKernel (ℓ := F.ℓ) pt
  let P (f g : C(Q, ℝ)) := f ∈ waves Q ∧ g ∈ waves Q ∧ F.along (newton s t) f y = F.along (gaussianDensity s) g y - F.along (gaussianDensity t) g y
  have add {f g f' g'} (a : P f g) (b : P f' g') : P (f + f') (g + g') := ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, by
    rw [F.along_add A a.1 b.1, F.along_add S a.2.1 b.2.1, F.along_add T a.2.1 b.2.1, a.2.2, b.2.2]; ring⟩
  have smul {f g} (c : ℝ) (a : P f g) : P (c • f) (c • g) := ⟨Subalgebra.smul_mem _ a.1 c, Subalgebra.smul_mem _ a.2.1 c, by simp only [along_smul, a.2.2, mul_sub]⟩
  have one (θ ξ) : P (M.q ξ • cosCharacter θ ξ) (cosCharacter θ ξ) := ⟨Subalgebra.smul_mem _ (cosCharacter_mem _ _) _, cosCharacter_mem _ _, by
    rw [along_smul, F.along_heatKernel_cosChar p, F.along_heatKernel_cosChar pt, ← sub_mul, ← F.norm_Λ, ← integral_newton_cos p l]
    simp only [along, cosCharacter_apply, map_add, F.apply_ι, ← add_assoc]⟩
  have all {f} (h : f ∈ waves Q) : P (conv (M.lap g) f) (conv (dens g) f) := by
    refine waves_induction h (fun θ ξ => ?_) (fun f g a b => by rw [map_add, map_add]; exact add a b) fun c f a => by rw [map_smul, map_smul]; exact smul c a
    simp only [conv_cosChar, M.lap_apply m, M.laplacian_cosChar_eq_symbol_mul m, M.Δ_sine m, mul_comm (M.q ξ), mul_smul]
    exact add (smul _ (one _ _)) (smul _ (one _ _))
  obtain ⟨Z, a, c, w⟩ := exists_within (M.lap g)
  obtain ⟨Z', a', c', w'⟩ := exists_within (dens g)
  have := F.continuous_ι
  choose u mem bd near using fun k : ℕ => exists_bounded_waves b (((isCompact_closedBall 0 k).prod (c.union c')).image
    (f := fun z => y + F.ι z.1 - z.2) (by fun_prop)) (Nat.one_div_pos_of_nat (n := k))
  have lim {N} (h : IsGauss N) {σ : Meas Q} {Y a} (w : Within σ.toLinearMap Y a) (sub : Y ⊆ Z ∪ Z') :
      Tendsto (fun k => F.along N (conv σ (u k)) y) atTop (𝓝 (F.along N (conv σ f) y)) := by
    obtain ⟨B, le⟩ := conv_bounded σ (C + 1)
    have le (k) := le (u k) fun x => (bd k x).trans (by gcongr; exact div_le_self zero_le_one (by simp))
    refine tendsto_integral_of_dominated_convergence _ (fun k => (F.integrable h (le k) y).1) (h.integrable.norm.mul_const B)
      (fun k => .of_forall fun x => norm_mul_le_of_le le_rfl (le k _)) (.of_forall fun x => .const_mul _ (tendsto_iff_norm_sub_tendsto_zero.2 ?_))
    refine squeeze_zero' (g := fun k : ℕ => 1 / (k + 1) * a) (.of_forall fun _ => norm_nonneg _) ?_ (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const a)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with k r
    rw [conv_apply, conv_apply, ← map_sub]
    exact w.abs_le (by positivity) fun z m => near k _ ⟨(x, z), ⟨mem_closedBall_zero_iff.2 r, sub m⟩, rfl⟩
  exact tendsto_nhds_unique ((lim A w subset_union_left).congr fun k => (all (mem k)).2.2) ((lim S w' subset_union_right).sub (lim T w' subset_union_right))

theorem escapes {Z} (c : IsCompact Z) : ∃ x, F.ι x ∉ Z := by
  by_contra! h
  obtain ⟨f, m, p⟩ := M.exists_positive c
  obtain ⟨w, l⟩ : f ∈ waves Q ∧ Tendsto (fun t => F.along (gaussianDensity t) f 0) atTop (𝓝 0) := by
    refine Submodule.span_induction ?_ (by simp [along]) (fun f g _ _ a b => ⟨add_mem a.1 b.1, ?_⟩)
      (fun c f _ a => ⟨Subalgebra.smul_mem _ a.1 c, by simpa [along_smul] using a.2.const_mul c⟩) m
    · rintro _ ⟨θ, ξ, n, rfl⟩
      refine ⟨cosCharacter_mem _ _, .congr' ((eventually_gt_atTop 0).mono fun t p => (F.along_heatKernel_cosChar p θ ξ 0).symm) ?_⟩
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ((M.q_nonneg ξ).lt_of_ne' n))).mul_const θ.cos
    · exact .congr' ((eventually_gt_atTop 0).mono fun t p => (F.along_add (isGauss_heatKernel p) a.1 b.1 0).symm) (by simpa using a.2.add b.2)
  obtain ⟨t, q, l⟩ := ((eventually_gt_atTop 0).and (l.eventually (gt_mem_nhds one_pos))).exists
  exact l.not_ge ((integral_gaussianDensity q).ge.trans (integral_mono (isGauss_heatKernel q).integrable (F.integrable (isGauss_heatKernel q) (waves_bounded w).choose_spec 0)
    fun x => le_mul_of_one_le_right (gaussianDensity_pos q x).le (p _ (by simp [h])).le))

theorem liouville (b : ∀ y, |f y| ≤ C) (h : ∀ g ∈ M.D, M.Δ g f = 0) (x) : f (F.ι x) = f 0 := by
  rw [← add_zero (F.ι x), ← shift_apply]
  refine ext_dens fun U u => ?_
  obtain ⟨g, m, -, e⟩ := M.exists_even u
  have b (y) : |turn 0 f y| ≤ C := b _
  have z (y) : conv (M.lap g) (turn 0 f) y = 0 := by
    rw [conv_apply, M.lap_apply m, ← M.Δ_shift y _ m, ← h _ (M.shift_mem y m)]; congr 1; ext; simp
  have k {s t} (p : 0 < s) (l : s ≤ t) (y) : F.along (gaussianDensity s) (conv (dens g) (turn 0 f)) y = F.along (gaussianDensity t) (conv (dens g) (turn 0 f)) y := by
    rw [← sub_eq_zero, ← F.heat_equation_along m b p l]; simp [along, z]
  obtain ⟨A, a⟩ := conv_bounded (dens g) C
  have := Gap.liouville (u := fun x => conv (dens g) (turn 0 f) (F.ι x)) ((map_continuous _).comp F.continuous_ι) (fun _ => a _ b _)
    (fun a t p => by simp only [map_add]; exact (le_total t 1).elim (k p · _) fun l => (k one_pos l _).symm) (-x)
  simp only [conv_apply, map_zero, turn_turn] at this
  exact ⟨g, ⟨M.compact m, e⟩, .trans (congrArg _ (by ext; simp [add_comm])) this⟩

theorem mean_le (p : IsProfile φ) (q : 0 < t) {Z} (c : IsCompact Z) (C) :
    ∃ C', ∀ g ∈ M.D, 0 ≤ g → tsupport g ⊆ Z → Within (M.Δ g) Z C → ∀ y, M.mean F.ι φ t (shift y g) ≤ C' := by
  obtain ⟨A, a⟩ := M.mass_le c C
  let d := (ZeroAtInftyContinuousMap.mk _ (F.tendsto_spread (isGauss_heatKernel q) p)).toBCF
  refine ⟨A * ‖d‖, fun g m z s w y => ?_⟩
  have k := M.compact (M.shift_mem y m)
  rw [mean, ← F.dens_left (isGauss_heatKernel q) p k]
  refine (dens_mono (k := .const Q ‖d‖) k k fun x => mul_le_mul_of_nonneg_left (d.apply_le_norm x) (z _)).trans ?_
  grw [← a g m z s w, dens_apply k, dens_apply (M.compact m)]
  simp [integral_mul_const, integral_add_left_eq_self g]

theorem potential_spec (p : IsProfile φ) (q : 0 < s) (l : s ≤ t) (m : g ∈ M.D) : M.Δ g (F.spread (newton s t) φ) = M.mean F.ι φ s g - M.mean F.ι φ t g := by
  have S := isGauss_heatKernel (ℓ := F.ℓ) q
  have T := isGauss_heatKernel (ℓ := F.ℓ) (q.trans_le l)
  let v (σ : Meas Q) (N) := turn 0 (conv σ (turn 0 (F.spread N φ)))
  have e (σ N) : σ (F.spread N φ) = v σ N 0 := by simp [v, conv_apply]
  rw [mean, mean, ← F.dens_left S p (M.compact m), ← F.dens_left T p (M.compact m), ← M.lap_apply m, e, e, e, ← ContinuousMap.sub_apply]
  refine ext_dens fun U u => (exists_bump u).imp fun b h => ⟨h, ?_⟩
  have e (σ N) : dens b (v σ N) = dens (conv σ b) (F.spread N φ) := by rw [apply_eq_conv (dens (conv σ b)), conv_dens σ h.1, conv_comm, conv_apply]
  have x := F.dens_right S p (compact_conv (dens g) h.1)
  have y := F.dens_right T p (compact_conv (dens g) h.1)
  obtain ⟨C, le⟩ := h.1.exists_bound_of_continuous b.continuous
  rw [map_sub, e, e, e, x.2, y.2, (F.dens_right (isGauss_newton q l) p (compact_conv _ h.1)).2, ← integral_sub x.1 y.1]
  exact integral_congr_ae (.of_forall fun u => (congrArg _ (F.heat_equation_along m le q l _)).trans (mul_sub ..))

theorem newton_potential_at_zero (p : IsProfile φ) (q : 0 < s) (l : s ≤ t) :
    ENNReal.ofReal (F.spread (newton s t) φ 0) = ∫⁻ u, .ofReal (φ u) ∂between F.graph.μ s t := by
  have A := isGauss_newton (ℓ := F.ℓ) q l
  have := F.haar.finite
  have := p.continuous.measurable
  have i := ((F.bounded A p).choose_spec.2 0).1
  have m : Measurable fun z : ℝ × Euc (Fin F.ℓ) × (Fin n → 𝔸) => ENNReal.ofReal (gaussianDensity z.1 z.2.1) := by unfold gaussianDensity; fun_prop
  have k : Measurable F.graph.μ := (Measure.measurable_map _ measurable_snd).comp (measurable_withDensity m)
  rw [F.spread_apply A p, ← F.π.toAddMonoidHom.map_zero, push_apply F.haar,
    ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => mul_nonneg (newton_nonneg q _) (p.nonneg _)), between, Measure.lintegral_bind k.aemeasurable (by fun_prop)]
  simp only [zero_add, ENNReal.ofReal_mul' (p.nonneg _), ofReal_newton q, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (by unfold gaussianDensity; fun_prop)]
  refine lintegral_congr fun r => ?_
  rw [Graph.μ, lintegral_map (by fun_prop) measurable_snd, lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussianDensity; fun_prop) (by fun_prop)]; rfl

def euclid : Euclid M where
  toGraph := F.graph
  ι := F.ι
  continuous_ι := F.continuous_ι
  mem_H _ := .rfl
  escapes := F.escapes
  liouville := F.liouville
  mean_le p q := F.mean_le p q
  pot φ s t := F.spread (newton s t) φ
  potential_spec := F.potential_spec
  potential_tendsto_zero p q l := F.tendsto_spread (isGauss_newton q l) p
  potential_nonneg₂ p q l y := (push_nonneg (fun _ => mul_nonneg (newton_nonneg q _) (p.nonneg _)) y).trans (F.spread_apply (isGauss_newton q l) p y).ge
  potential_support p q l h := by
    rw [F.spread_apply (isGauss_newton q l) p] at h
    obtain ⟨z, n, rfl⟩ := push_ne_zero F.haar h
    exact ⟨z.1, z.2, right_ne_zero_of_mul n, add_comm (F.ι _) _⟩
  potentialZeroEqLintegral := F.newton_potential_at_zero
  potential_far p := by
    obtain ⟨C, h⟩ := F.spread_far (isGauss_heatKernel one_pos) p
    obtain ⟨Z, c, h⟩ := h (2 * F.ℓ)
    exact ⟨Z, 1 * C, c, fun s m y n => le_of_abs_le (h _ (isGauss_newton m.1 m.2) 1 zero_le_one (fun x r => by simpa using newton_le m r) y n)⟩

end Motion.Frame
end Grand.Ball.Gap
