import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Images

noncomputable section
namespace FiniteCoverTheory.Flags
open GaussianFoundations MeasureTheory Filter Topology Set

variable {L M : Type*} [CompleteLattice L] [RankLattice L] [CompleteSpace L] [CompleteLattice M] [RankLattice M] [CompleteSpace M]
  {a b c s t : ℝ} (x y z y' z' : GaussianFoundations.Flag L)

private theorem excess_shifts (a b s : ℝ) : Flag.excess (Flag.shift z a) (Flag.shift y b) s = Flag.excess z y (s + b - a) := by
  unfold Flag.excess Flag.shift
  rw [Flag.joint_comp, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  exact integral_congr_ae (.of_forall fun p => by dsimp only; congr 1; ring)
private theorem excess_inf_le (h : 0 ≤ s) : Flag.excess (x ⊓ z) (y ⊓ z) s ≤ Flag.excess x y s := by
  refine (Flag.integrates_excess (x ⊓ z) (y ⊓ z) s).le (Flag.integrates_excess x y s) fun t => ?_
  have k : z (t + s) ≤ z t := z.step_le (by linarith)
  exact (excess_mono₃ (inf_le_inf_left _ k) le_rfl).trans (excess_inf_right_le (x (t + s)) (y t) (z t))
private theorem excess_sup_le (h : 0 ≤ s) : Flag.excess (x ⊔ z) (y ⊔ z) s ≤ Flag.excess x y s := by
  refine (Flag.integrates_excess (x ⊔ z) (y ⊔ z) s).le (Flag.integrates_excess x y s) fun t => ?_
  have k : z (t + s) ≤ z t := z.step_le (by linarith)
  exact (excess_mono₃ (sup_le_sup_left k _) le_rfl).trans (excess_sup_right_le (x (t + s)) (y t) (z t))

theorem gap_shift (t : ℝ) : Flag.excess (Flag.shift y t) (Flag.shift z t) 0 = Flag.excess y z 0 := by
  rw [excess_shifts, add_sub_cancel_right]
theorem gap_dil (h : 0 ≤ t) : Flag.excess (t • y) (t • z) 0 = t * Flag.excess y z 0 := by
  rw [← Flag.excess_smul y z 0 h, mul_zero]
theorem excess_clip_clip_le (a b : ℝ) : Flag.excess (clip y a b) (clip z a b) 0 ≤ Flag.excess y z 0 := by
  unfold clip
  exact (excess_sup_le _ _ _ le_rfl).trans (excess_inf_le _ _ _ le_rfl)

theorem call_left (s : ℝ) : Flag.excess z y s = Flag.excess (Flag.shift z (-s)) y 0 := by
  have e := excess_shifts y z (-s) 0 0
  rw [Flag.shift_zero] at e
  rw [e]; congr 1; ring
theorem call_shift_left (t s : ℝ) : Flag.excess z (Flag.shift y t) s = Flag.excess z y (s + t) := by
  have e := excess_shifts y z 0 t s
  rwa [Flag.shift_zero, sub_zero] at e
theorem call_shift_right (t s : ℝ) : Flag.excess (Flag.shift z t) y s = Flag.excess z y (s - t) := by
  have e := excess_shifts y z t 0 s
  rwa [Flag.shift_zero, add_zero] at e
theorem call_shift (t s : ℝ) : Flag.excess (Flag.shift z t) (Flag.shift y t) s = Flag.excess z y s := by
  rw [excess_shifts, add_sub_cancel_right]
theorem call_sub_rev (s : ℝ) : Flag.excess z y s - Flag.excess y z (-s) = Flag.mean z - Flag.mean y - rk (⊤ : L) * s := by
  have e := gap_sub_rev z (y.shift s)
  rw [call_shift_left, call_shift_right, zero_add, zero_sub, Flag.mean_shift] at e
  linarith
theorem call_self (s : ℝ) : Flag.excess y y s = rk (⊤ : L) * max (-s) 0 := by
  unfold Flag.excess
  rw [Flag.joint_self, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp
theorem call_triangle (s t : ℝ) : Flag.excess z x (s + t) ≤ Flag.excess y x s + Flag.excess z y t := by
  have e := Flag.excess_triangle z y x t s
  rw [add_comm t s] at e
  linarith
theorem excess_add_add_le (y y' z z' : GaussianFoundations.Flag L) : Flag.excess (y + y') (z + z') 0 ≤ Flag.excess y z 0 + Flag.excess y' z' 0 := by
  have e := Flag.excess_add_le (y := y) (y' := y') (z := z) (z' := z') (a := 0) (b := 0)
  rwa [add_zero] at e
theorem call_distance (s : ℝ) : |Flag.excess z y s - Flag.excess z' y' s| ≤ dist₁ y y' + dist₁ z z' := by
  have key (y z y' z' : GaussianFoundations.Flag L) : Flag.excess z y s ≤ Flag.excess z' y' s + (dist₁ y' y + dist₁ z z') := by
    have e₁ := call_triangle y y' z 0 s
    have e₂ := call_triangle y' z' z s 0
    rw [zero_add] at e₁
    rw [add_zero] at e₂
    linarith [gap_le_d1 y' y, gap_le_d1 z z']
  have l := key y z y' z'
  have r := key y' z' y z
  rw [d1_comm y' y] at l
  rw [d1_comm z' z] at r
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem tendsto_call_tail : Tendsto (Flag.excess z y) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun s => Flag.d2 z y ^ 2 / s) (.of_forall fun s => Flag.excess_nonneg ..) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with s p
  rw [Flag.d2_sq_eq_integral, ← integral_div]
  refine integral_mono (Flag.integrable_excess ..) ((Flag.memLp_sub z y).integrable_sq.div_const s) fun q => ?_
  refine max_le ((le_div_iff₀ p).2 ?_) (by positivity)
  nlinarith [sq_nonneg (q.1 - q.2 - s), sq_nonneg (q.1 - q.2), sq_nonneg s]

theorem dist_le_of_calls {y z : GaussianFoundations.Flag L} {y' z' : GaussianFoundations.Flag M}
    (h : ∀ s > 0, Flag.excess z y s + Flag.excess y z s ≤ Flag.excess z' y' s + Flag.excess y' z' s) : dist y z ≤ dist y' z' := by
  have l : ∫ s in Ioi 0, Flag.excess z y s + Flag.excess y z s ≤ ∫ s in Ioi 0, Flag.excess z' y' s + Flag.excess y' z' s :=
    setIntegral_mono_on ((integrableOn_call y z 0).add (integrableOn_call z y 0))
      ((integrableOn_call y' z' 0).add (integrableOn_call z' y' 0)) measurableSet_Ioi h
  have q : dist y z ^ 2 ≤ dist y' z' ^ 2 := by linarith [dist_sq_eq_calls y z, dist_sq_eq_calls y' z']
  exact (abs_le_of_sq_le_sq' q dist_nonneg).2
theorem dist_inf_right_le : dist (x ⊓ z) (y ⊓ z) ≤ dist x y :=
  dist_le_of_calls fun _ p => add_le_add (excess_inf_le y x z p.le) (excess_inf_le x y z p.le)
theorem dist_sup_right_le : dist (x ⊔ z) (y ⊔ z) ≤ dist x y :=
  dist_le_of_calls fun _ p => add_le_add (excess_sup_le y x z p.le) (excess_sup_le x y z p.le)
theorem dist_truncation_le (a b : ℝ) : dist (clip y a b) (clip z a b) ≤ dist y z := by
  refine dist_le_of_calls fun s p => add_le_add ?_ ?_ <;>
    exact (excess_sup_le _ _ _ p.le).trans (excess_inf_le _ _ _ p.le)
scoped instance instTopologicalLatticeF : TopologicalLattice (GaussianFoundations.Flag L) :=
  have c {f : GaussianFoundations.Flag L → GaussianFoundations.Flag L → GaussianFoundations.Flag L} (h : ∀ x y z, dist (f x z) (f y z) ≤ dist x y) (k : ∀ x y, f x y = f y x) :
      Continuous f.uncurry :=
    (LipschitzWith.uncurry (f := f) (fun _ => .mk_one fun _ _ => h ..) fun x => .mk_one fun _ _ => by simp only [k x, h]).continuous
  { continuous_inf := c dist_inf_right_le inf_comm, continuous_sup := c dist_sup_right_le sup_comm }
theorem clip_eq_comp_min_comp_max (a b : ℝ) : clip y a b = (y.comp _ (.min b)).comp _ (.max a) := by
  ext t
  rw [clip_apply_eq_ite]
  split_ifs with l r
  · exact (Flag.comp_apply_top _ _ fun _ => le_max_of_le_right l).symm
  · rw [Flag.comp_apply _ _ (a := t) fun _ => by simp [l], Flag.comp_apply _ _ (a := t) fun _ => by simp [r]]
  · rw [Flag.comp_apply _ _ (a := t) fun _ => by simp [l], Flag.comp_apply_bot _ _ fun _ => min_lt_of_right_lt (not_le.1 r)]
theorem tendsto_truncation : Tendsto (fun t : ℝ => clip y (-t) t) atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [clip_eq_comp_min_comp_max, dist_eq_d2]
  exact y.converges_cut

instance isFiniteMeasure_displacement : IsFiniteMeasure (differenceLaw y z) := by unfold differenceLaw; infer_instance
theorem integral_differenceLaw (f : ℝ → ℝ) (m : Measurable f := by fun_prop) : ∫ t, f t ∂differenceLaw y z = ∫ p, f (p.2 - p.1) ∂Flag.joint y z := by
  rw [differenceLaw, integral_map (by fun_prop) m.aestronglyMeasurable]
theorem differenceLaw_zero_left : differenceLaw 0 y = y.law := by
  have e : ∀ᵐ u ∂(0 : GaussianFoundations.Flag L).law, u ∈ ({0} : Set ℝ) :=
    Flag.lawSupportedIn_comp (Flag.ind ⊥) (.const 0) (measurableSet_singleton 0) fun _ => rfl
  rw [← Flag.joint_snd 0 y]
  refine Measure.map_congr ?_
  filter_upwards [Flag.ae_fst 0 y e] with p k
  rw [show p.1 = 0 from k, sub_zero]
theorem differenceLaw_mass : (differenceLaw y z).real univ = rk (⊤ : L) := by
  have e := integral_differenceLaw y z (fun _ => 1) measurable_const
  simpa only [integral_const, smul_eq_mul, mul_one, Flag.joint_univ] using e
theorem differenceLaw_memLp : MemLp (fun t => t) 2 (differenceLaw y z) := by
  rw [differenceLaw, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact (Flag.memLp_snd y z).sub (Flag.memLp_fst y z)
theorem differenceLaw_int : Integrable (fun t => t) (differenceLaw y z) := by
  rw [differenceLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (Flag.integrable_snd y z).sub (Flag.integrable_fst y z)
theorem differenceLaw_sq : Integrable (fun t => t ^ 2) (differenceLaw y z) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1 (differenceLaw_memLp y z)
theorem differenceLaw_mean : ∫ t, t ∂differenceLaw y z = Flag.mean z - Flag.mean y := by
  rw [integral_differenceLaw y z (fun t => t) (by fun_prop), integral_sub (Flag.integrable_snd y z) (Flag.integrable_fst y z), Flag.mean_snd, Flag.mean_fst]
theorem displ_second : ∫ t, t ^ 2 ∂differenceLaw y z = dist y z ^ 2 := by
  rw [integral_differenceLaw y z (fun t => t ^ 2) (by fun_prop), dist_eq_d2, Flag.d2_sq_eq_integral]
  exact integral_congr_ae (.of_forall fun p => by ring)
theorem differenceLaw_abs : ∫ t, |t| ∂differenceLaw y z = dist₁ y z := by
  rw [integral_differenceLaw y z (fun t => |t|) (by fun_prop), Flag.dist_def]
  exact integral_congr_ae (.of_forall fun p => abs_sub_comm ..)
theorem differenceLaw_call (s : ℝ) : strike (differenceLaw y z) s = Flag.excess z y s := by
  rw [strike, integral_differenceLaw y z (fun t => max (t - s) 0) (by fun_prop), Flag.excess, Flag.integral_swap y z]
theorem differenceLaw_rev : (differenceLaw y z).map (fun t => -t) = differenceLaw z y := by
  rw [differenceLaw, differenceLaw, Flag.joint_swap y z, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext p
  simp
theorem tail_differenceLaw (t : ℝ) : (differenceLaw 0 y).real (Ici t) = rk (y t) := by
  rw [differenceLaw_zero_left, Flag.law_Ici]
theorem differenceLaw_le {y z : GaussianFoundations.Flag L} (h : z ≤ Flag.shift y s) : ∀ᵐ t ∂differenceLaw y z, t ≤ s := by
  have e : strike (differenceLaw y z) s = 0 := by rw [differenceLaw_call, ← zero_add s, ← call_shift_left, gap_of_le h]
  have i : Integrable (fun t => max (t - s) 0) (differenceLaw y z) := ((differenceLaw_int y z).sub (integrable_const s)).pos_part
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun t => le_max_right _ _) i).1 e] with t k
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq k)
theorem differenceLaw_scale_dil (h : 0 ≤ t) (y z : GaussianFoundations.Flag L) : differenceLaw (t • y) (t • z) = (differenceLaw y z).map (t * ·) := by
  rw [differenceLaw, differenceLaw, Flag.smul_eq y h, Flag.smul_eq z h, Flag.joint_comp, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext p
  simp [mul_sub]
theorem differenceLaw_eq_of_call {x y : GaussianFoundations.Flag L} {x' y' : GaussianFoundations.Flag M} (h : ∀ t, Flag.excess y' x' t = Flag.excess y x t) :
    differenceLaw x' y' = differenceLaw x y := by
  have slope (μ : Measure ℝ) [IsFiniteMeasure μ] (i : Integrable (fun u => u) μ) (t : ℝ) :
      Tendsto (fun e => (strike μ (t - e) - strike μ t) / e) (𝓝[>] 0) (𝓝 (μ.real (Ici t))) := by
    have j (r : ℝ) : Integrable (fun u => max (u - r) 0) μ := (i.sub (integrable_const r)).pos_part
    simp only [strike, ← integral_sub (j _) (j _), ← integral_div]
    rw [← integral_indicator_one measurableSet_Ici]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun e => (((j _).sub (j _)).div_const e).1) ?_ (integrable_const 1) (.of_forall fun u => ?_)
    · filter_upwards [self_mem_nhdsWithin] with e (p : 0 < e)
      refine .of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.2 p.ne')]
      exact (abs_max_sub_max_le_abs ..).trans_eq (by congr 1; ring)
    · refine tendsto_const_nhds.congr' ?_
      rcases le_or_gt t u with l | l
      · filter_upwards [self_mem_nhdsWithin] with e (p : 0 < e)
        rw [indicator_of_mem (mem_Ici.2 l), max_eq_left (by linarith), max_eq_left (by linarith), eq_div_iff p.ne']
        simp
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 l)] with e p
        rw [indicator_of_notMem (notMem_Ici.2 l), max_eq_right (by linarith [p.2]), max_eq_right (by linarith)]
        simp
  refine Flag.ext_tail _ _ fun t => tendsto_nhds_unique (slope _ (differenceLaw_int x' y') t) ?_
  simpa only [differenceLaw_call, h] using slope _ (differenceLaw_int x y) t

variable {x y z} in
theorem dist_sq_le_d1 (h : y ≤ Flag.shift z s) (k : z ≤ Flag.shift y s) : dist y z ^ 2 ≤ s * dist₁ y z := by
  have up := differenceLaw_le k
  have down := differenceLaw_le h
  rw [← differenceLaw_rev] at down
  rw [← displ_second, ← differenceLaw_abs, ← integral_const_mul]
  refine integral_mono_ae (differenceLaw_sq y z) ((differenceLaw_int y z).abs.const_mul s) ?_
  filter_upwards [up, ae_of_ae_map measurable_neg.aemeasurable down] with t u d
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨neg_le.1 d, u⟩) (abs_nonneg t)
theorem dist_sq_clamp (h : 0 ≤ a) : dist z (clamp y z a) ^ 2 = 2 * ∫ s in Ioi a, Flag.excess z y s + Flag.excess y z s := by
  have up {s : ℝ} (p : 0 < s) : Flag.excess z (clamp y z a) s = Flag.excess z y (s + a) := by
    rw [← call_shift_left]
    refine (Flag.integrates_excess z _ s).unique (Flag.integrates_excess z _ s) fun t => ?_
    have k : z (t + s) ≤ z t := z.step_le (by linarith)
    have l : y (t - -a) ≤ y (t - a) := y.step_le (by linarith)
    simp only [excess_eq_rank_sub_rank_inf₂, clamp, Flag.sup_apply, Flag.inf_apply, Flag.shift_apply]
    congr 2
    exact le_antisymm (inf_le_inf_left _ (sup_le inf_le_right l)) (le_inf inf_le_left (le_sup_of_le_left (inf_le_inf_right _ k)))
  have down {s : ℝ} (p : 0 < s) : Flag.excess (clamp y z a) z s = Flag.excess y z (s + a) := by
    rw [← sub_neg_eq_add, ← call_shift_right]
    refine (Flag.integrates_excess _ z s).unique (Flag.integrates_excess _ z s) fun t => ?_
    have k : z (t + s) ≤ z t := z.step_le (by linarith)
    simp only [exc, clamp, Flag.sup_apply, Flag.inf_apply]
    congr 2
    exact le_antisymm (sup_le (sup_le (le_sup_of_le_right (inf_le_left.trans k)) le_sup_left) le_sup_right) (sup_le_sup_right le_sup_right _)
  have e := (measurePreserving_add_right volume a).setIntegral_preimage_emb (measurableEmbedding_addRight a)
    (fun s => Flag.excess z y s + Flag.excess y z s) (Ioi a)
  rw [preimage_add_const_Ioi, sub_self] at e
  rw [dist_sq_eq_calls, ← e]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun s p => by rw [up p, down p, add_comm]
theorem pair_supermodular : Flag.pair x y + Flag.pair x z ≤ Flag.pair x (y ⊓ z) + Flag.pair x (y ⊔ z) := by
  have val (A B : L) : rk (A ⊓ B) + rk (A ⊔ B) = rk A + rk B := by linarith [excess_eq_rank_sub_rank_inf₂ A B, excess_eq_rank_sup_sub A B]
  have key (A B : L) : x.meanOn A + x.meanOn B ≤ x.meanOn (A ⊓ B) + x.meanOn (A ⊔ B) := by
    refine ((x.integrates_meanOn A).add (x.integrates_meanOn B)).le
      ((x.integrates_meanOn (A ⊓ B)).add (x.integrates_meanOn (A ⊔ B))) fun s => ?_
    have e := val (x s ⊓ A) (x s ⊓ B)
    have l : rk (x s ⊓ A ⊔ x s ⊓ B) ≤ rk (x s ⊓ (A ⊔ B)) := rk_mono le_inf_sup
    rw [← inf_inf_distrib_left] at e
    have := val A B
    split_ifs <;> linarith
  refine ((x.integrates_pair y).add (x.integrates_pair z)).le ((x.integrates_pair (y ⊓ z)).add (x.integrates_pair (y ⊔ z))) fun t => ?_
  have := key (y t) (z t)
  rw [Flag.inf_apply, Flag.sup_apply]
  linarith

end FiniteCoverTheory.Flags
