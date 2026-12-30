import Gln.GaussianModel.FiniteCovers.CostFunction.Defs
import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.PartitionLattice
import Gln.GaussianModel.FiniteCovers.Cells.Energy
import Gln.GaussianModel.FiniteCovers.Diffusion.LevyKhintchine.Main

noncomputable section
namespace FiniteCoverTheory.Cost.Locality
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Rules GaussianFoundations.Crossings MeasureTheory Set Filter Topology Metric
open GaussianFoundations.Motives (constIndicatorProfile)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Target P) {ι : Type*} {f : Z → ι} {U : Set Z} {n x η : ℝ} {y z : Z}

theorem pos_mem (h : z ∈ tsupport T.B.ψ) : Z.pos z ∈ Icc (-1 / 20) (11 / 20) :=
  closure_minimal (t := Z.pos ⁻¹' Icc _ _) (fun _ h => Ioo_subset_Icc_self (targetProfileOn_ne_zero.1 h).2) (isClosed_Icc.preimage Z.continuous_pos) h

theorem abs_pos_le (h : T.B.ψ z ≠ 0) : |Z.pos z| ≤ 1 := by have := pos_mem T (subset_tsupport _ h); grind
theorem mem_preimage_Icc_of_ne_zero (h : T.B.ψ z ≠ 0) : z ∈ Z.pos ⁻¹' Icc (-2) 2 := abs_le.1 ((abs_pos_le T h).trans one_le_two)

theorem exp_lt (h : z ∈ tsupport T.B.ψ) : Z.exp z < 3 :=
  (Real.exp_le_exp.2 (by linarith [(pos_mem T h).2])).trans_lt Real.exp_one_lt_three

theorem target_mem (z) : T.B.ψ z ∈ Icc 0 1 := ⟨T.B.profile.1 z, targetProfileOn_le_one ..⟩

theorem lipschitz_target : ∃ K ≥ 0, ∀ y z, |T.B.ψ y - T.B.ψ z| ≤ K * dist y z := by
  obtain ⟨K, k⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1) halfIntervalBump.hasCompactSupport (halfIntervalBump.contDiff (n := 1)) one_ne_zero
  obtain ⟨δ, p, s⟩ := Metric.isOpen_iff.1 T.H.isOpen 1 (one_mem T.H)
  refine ⟨max K δ⁻¹, by positivity, fun y z => ?_⟩
  obtain l | l := lt_or_ge (dist y z) δ
  · have e : y ∈ T.H ↔ z ∈ T.H := by
      simpa using mul_mem_cancel_right (H := T.H) (y := z) (s (a := z⁻¹ * y) (by simpa [Cells.dist_inv_mul] using l))
    by_cases m : z ∈ T.H
    · grw [← le_max_left]; simpa [targetProfileOn, e, m, Real.dist_eq] using (k.comp Z.lipschitz_pos).dist_le_mul y z
    · simp [targetProfileOn, e, m]; positivity
  · grw [← le_max_right, ← l, inv_mul_cancel₀ p.ne']
    have := target_mem T y; have := target_mem T z; grind

def room (U : Set Z) (z : Z) : ℝ := infDist z (insert (Z.real 10) Uᶜ)

def cut (U : Set Z) (n : ℝ) (z : Z) : ℝ := max 0 (min 1 (n * room U z - 1))

def core (U : Set Z) (n : ℝ) (z : Z) : ℝ := cut U n z * T.B.ψ z

theorem cut_mem (U : Set Z) (n z) : cut U n z ∈ Icc 0 1 := by simp [cut]
theorem core_nonneg (U n z) : 0 ≤ core T U n z := mul_nonneg (cut_mem ..).1 (target_mem T z).1
theorem core_of_notMem (h : z ∉ U) : core T U n z = 0 := by simp [core, cut, room, infDist_zero_of_mem (mem_insert_of_mem _ (mem_compl h))]
theorem core_le_target (U n z) : core T U n z ≤ T.B.ψ z := mul_le_of_le_one_left (target_mem T z).1 (cut_mem ..).2
theorem core_le (U n) : core T U n ≤ U.indicator T.B.ψ := le_indicator (fun z _ => core_le_target T U n z) fun _ h => (core_of_notMem T h).le

theorem continuous_core (U n) : Continuous (core T U n) := by
  have := continuous_targetProfileOn T.H; have := continuous_infDist_pt (insert (Z.real 10) Uᶜ)
  exact .mul (by unfold cut room; fun_prop) ‹_›

theorem isOpen_core (U n) : IsOpenProfile (core T U n) :=
  .of_continuous (.of_continuous (continuous_core ..) T.B.profile.4.mul_left (core_nonneg T U n)) (continuous_core ..)

theorem core_far (p : 0 ≤ n) (h : z ∈ tsupport (core T U n)) (k : y ∉ U) : 1 ≤ n * dist y z := by
  refine closure_minimal (t := {z | 1 ≤ n * dist y z}) (fun z h => ?_) (isClosed_le continuous_const (by fun_prop)) h
  have : room U z ≤ dist y z := dist_comm z y ▸ infDist_le_dist_of_mem (mem_insert_of_mem _ k)
  have := mul_le_mul_of_nonneg_left this p; have k := left_ne_zero_of_mul h
  simp only [cut, mem_ofPred_eq] at k ⊢; grind

theorem core_eq (p : 1 ≤ n) (h : ball z (2 / n) ⊆ U) : core T U n z = T.B.ψ z := by
  by_cases k : T.B.ψ z = 0
  · rw [core, k, mul_zero]
  have : 2 / n ≤ room U z := (le_infDist (insert_nonempty ..)).2 <| by
    rintro y (rfl | m)
    · have := Z.abs_pos_sub_le z (Z.real 10); have := abs_pos_le T k; have := div_le_self zero_le_two p
      grind [Z.pos_real]
    · exact not_lt.1 fun l => m (h (mem_ball'.2 l))
  rw [div_le_iff₀' (by linarith)] at this
  rw [core, cut, min_eq_left (by linarith)]; simp

theorem lipschitz_core {K : ℝ} (k : ∀ y z, |T.B.ψ y - T.B.ψ z| ≤ K * dist y z) (p : 0 ≤ n) (U y z) :
    |core T U n y - core T U n z| ≤ (n + K) * dist y z := by
  have r : |room U y - room U z| ≤ dist y z := by simpa [room, Real.dist_eq] using (lipschitz_infDist_pt (insert (Z.real 10) Uᶜ)).dist_le_mul y z
  have c : |cut U n y - cut U n z| ≤ |n * room U y - n * room U z| := by unfold cut; grind
  rw [← mul_sub, abs_mul, abs_of_nonneg p] at c
  rw [show core T U n y - core T U n z = (cut U n y - cut U n z) * T.B.ψ y + cut U n z * (T.B.ψ y - T.B.ψ z) by unfold core; ring]
  have := (abs_nonneg _).trans (k y z)
  grw [abs_add_le, abs_mul, abs_mul, k, c, r, abs_of_nonneg (target_mem T y).1, abs_of_nonneg (cut_mem U n z).1, (target_mem T y).2, (cut_mem U n z).2]
  linarith

variable {T}

theorem ball_subset (h : z ∉ edge (cellOf f) η) (p : 0 < η) {q : ι → Prop} (k : q (f z)) : ball z η ⊆ interior {z | q (f z)} := by
  obtain ⟨i, s⟩ := not_forall_not.1 h
  exact s.trans (interior_mono fun y (e : f y = i) => show q (f y) by rwa [e, ← eq_of_mem_cellOf (s (mem_ball_self p))])

variable (T) in
theorem small (F : Fine 2 x f) (p : 0 < η) {φ : Z → ℝ} (l : ∀ z, φ z ∈ Icc 0 (T.B.ψ z)) (h : ∀ z ∉ edge (cellOf f) η, φ z = 0) :
    volume.real φ.support ≤ 2 ^ x * η ∧ ∫ z, φ z ≤ 2 ^ x * η := by
  have a := (measure_mono (s := φ.support) (t := _ ∩ _) fun z m => ⟨mem_preimage_Icc_of_ne_zero T fun e => m (by have := l z; grind), not_not.1 (mt (h z) m)⟩).trans (F.2.le η p)
  have b : volume.real φ.support ≤ 2 ^ x * η := ENNReal.toReal_le_of_le_ofReal (by positivity) a
  refine ⟨b, ?_⟩
  grw [← setIntegral_support, Real.le_norm_self (integral _ _), norm_setIntegral_le_of_norm_le_const (C := 1) (a.trans_lt (by simp))
    fun z _ => (Real.norm_of_nonneg (l z).1).trans_le ((l z).2.trans (target_mem T z).2), one_mul, b]

variable (T) in
theorem approx_core (F : Fine 2 x f) (q : ι → Prop) :
    Approx (fun n => core T (interior {z | q (f z)}) (n + 1)) ((interior {z | q (f z)}).indicator T.B.ψ) := by
  refine .of_le (a := 2 ^ x * 2) (fun _ => (isOpen_core ..).profile) (T.B.profile.onOpen isOpen_interior).profile fun n => ?_
  refine (small T F (η := 2 / (n + 1)) (by positivity) (fun z => ?_) fun z h => ?_).2.trans_eq (by ring)
  · have := core_nonneg T (interior {z | q (f z)}) (n + 1) z; have := core_le T (interior {z | q (f z)}) (n + 1) z
    have := indicator_le_self' (s := interior {z | q (f z)}) (fun z _ => (target_mem T z).1) z
    grind
  by_cases m : z ∈ interior {z | q (f z)}
  · rw [core_eq T (by simp) (ball_subset h (by positivity) (interior_subset (s := {z | q (f z)}) m)), indicator_of_mem m]; simp
  · rw [core_of_notMem T m, indicator_of_notMem m]; simp

variable [Linear Z] (T)

theorem le_slab_preimage_Icc : T.B.ψ ≤ constIndicatorProfile 1 (Z.pos ⁻¹' Icc (0 - 2) (0 + 2)) :=
  le_indicator (fun z _ => (target_mem T z).2) fun z h => le_of_eq (not_not.1 fun n => h (by simpa using mem_preimage_Icc_of_ne_zero T n))

theorem energy_le : ∃ C : ℝ, ∀ (α : Z → ℝ) (V N), 0 ≤ N → 0 ≤ α → α ≤ T.B.ψ → volume.real α.support ≤ V → (∀ y z, |α y - α z| ≤ N * dist y z) →
    P.Fin α ∧ P.E α ≤ C * V * Real.log (2 + N) := by
  obtain ⟨C, p, h⟩ := T.noDiffusion.lipschitz_le 2
  refine ⟨C, fun α V N n a l v k => P.fin_of_energy_le (mul_nonneg (mul_nonneg p.le (measureReal_nonneg.trans v)) (Real.log_nonneg (by linarith))) ?_⟩
  simpa using h α 1 0 V N one_pos n a (l.trans (le_slab_preimage_Icc T)) v (by simpa using k)

theorem fin_cell (F : Fine 2 x f) (q : ι → Prop) : P.Fin ((interior {z | q (f z)}).indicator T.B.ψ) := by
  obtain ⟨C, -, h⟩ := T.noDiffusion.cells_le 2
  obtain ⟨K, n, k⟩ := lipschitz_target T
  have := (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ True)).trans <|
    h Prop _ _ T.B.ψ 1 0 1 (max (2 ^ x) (K * (2 * volume.real T.B.ψ.support))) one_pos one_pos (by positivity)
      ((F.comp q).2.mono subset_rfl (le_max_left ..)) (fun _ => mem_preimage_Icc_of_ne_zero T) T.B.profile (le_slab_preimage_Icc T) ((mass_targetProfileOn T.H).2.trans (by simp))
      fun u => by grw [variation_lipschitz T.B.profile n k, ← le_max_right]; linarith
  simpa [cellOf] using P.energy_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top this)

theorem tame (F : Fine 2 x f) : Tame T.B f := ⟨F.1, fun q => P.isBundle_K _ (fin_cell T F q)⟩

theorem energy_cores (F : Fine 2 x f) (i) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 (P.E T.B.ψ)) ∧
    ∀ n : ℕ, (∀ U, P.Fin (core T U (n + 1))) ∧ P.E (core T (cellOf f i) (n + 1) + core T (side f i) (n + 1)) ≤ e n := by
  obtain ⟨C, h⟩ := energy_le T
  obtain ⟨K, p, k⟩ := lipschitz_target T
  have whole : P.Fin T.B.ψ := by simpa using fin_cell T F fun _ => True
  refine ⟨fun n => (√(P.E T.B.ψ) + √(C * (2 ^ x * (2 / (n + 1))) * Real.log (2 + (2 * (n + 1) + 3 * K)))) ^ 2, ?_, fun n => ?_⟩
  · have : Tendsto (fun n : ℕ => 2 + (2 * (n + 1 : ℝ) + 3 * K)) atTop atTop := tendsto_atTop_mono (fun n => by linarith [n.cast_nonneg (α := ℝ)])
      tendsto_natCast_atTop_atTop
    convert (((((Real.tendsto_pow_log_div_mul_add_atTop 1 (-2 - 3 * K) 1 one_ne_zero).comp this).const_mul (C * 2 ^ x * 4)).sqrt).const_add
      √(P.E T.B.ψ)).pow 2 using 4
    · rename_i n
      rw [Function.comp_apply, show 1 * (2 + (2 * (n + 1 : ℝ) + 3 * K)) + (-2 - 3 * K) = 2 * (n + 1) by ring]; congr 1; field_simp; ring
    · simp [whole.nonneg]
  have lip := lipschitz_core T k (n := n + 1) (by positivity)
  have fin (U) := (h (core T U (n + 1)) _ _ (by positivity) (core_nonneg T _ _) (core_le_target T _ _) le_rfl (lip U)).1
  set φ := core T (cellOf f i) (n + 1) + core T (side f i) (n + 1)
  have a {z} (e : f z = i) : φ z = core T (cellOf f i) (n + 1) z := by simp [φ, core_of_notMem T (U := side f i) (ne_of_mem_side · e)]
  have b {z} (e : f z ≠ i) : φ z = core T (side f i) (n + 1) z := by simp [φ, core_of_notMem T (mt eq_of_mem_cellOf e)]
  have l (z) : (T.B.ψ - φ) z ∈ Icc 0 (T.B.ψ z) := by
    rw [Pi.sub_apply, mem_Icc, sub_nonneg, sub_le_self_iff]
    by_cases e : f z = i <;> [rw [a e]; rw [b e]] <;> exact ⟨core_le_target .., core_nonneg ..⟩
  have v := (small T F (η := 2 / (n + 1)) (by positivity) l fun z m => sub_eq_zero.2 <| by
    by_cases e : f z = i
    · exact ((a e).trans (core_eq T (by simp) (ball_subset (q := (· = i)) m (by positivity) e))).symm
    · exact ((b e).trans (core_eq T (by simp) (ball_subset (q := (· ≠ i)) m (by positivity) e))).symm).1
  obtain ⟨r, e⟩ := h _ _ (2 * (n + 1) + 3 * K) (by positivity) (fun z => (l z).1) (fun z => (l z).2) v fun y z => by
    have a := lip (cellOf f i) y z; have b := lip (side f i) y z; have c := k y z
    simp only [φ, Pi.sub_apply, Pi.add_apply, abs_le] at a b c ⊢
    constructor <;> linarith
  obtain ⟨S, s⟩ := Arith.solved (c := P.c)
  have : √(P.E φ) ≤ √(P.E (φ + (T.B.ψ - φ))) + √(P.E (T.B.ψ - φ)) := Diffusion.sqrt_energy_le s.gives (Square.Subadditive.out (fin _) (fin _)).1 r
  grw [add_sub_cancel, e] at this
  exact ⟨fin, (Real.sqrt_le_iff.1 this).2⟩

theorem hid_cellJunction_nonpos (F : Fine 2 x f) (i) : hid (cellCrossingKernel T.B f i) ≤ 0 := by
  obtain ⟨e, te, h⟩ := energy_cores T F i
  have t := tame T F
  have w : (0 : ℝ) < T.B.w := T.B.pos.trans T.B.lt
  have w' := Nat.cast_pos.1 w
  have whole : P.Fin T.B.ψ := by simpa using fin_cell T F fun _ => True
  have a : Approx (fun n => core T (cellOf f i) (n + 1)) ((cellOf f i).indicator T.B.ψ) := approx_core T F (· = i)
  have b : Approx (fun n => core T (side f i) (n + 1)) ((side f i).indicator T.B.ψ) := approx_core T F (· ≠ i)
  have union : (cellOf f i).indicator T.B.ψ + (side f i).indicator T.B.ψ = (cellOf f i ∪ side f i).indicator T.B.ψ :=
    (indicator_union_of_disjoint (disjoint_side f i).symm T.B.ψ).symm
  have m : mass ((cellOf f i).indicator T.B.ψ + (side f i).indicator T.B.ψ) = mass T.B.ψ := union ▸ integral_congr_ae (F.1.ae.mono fun z k =>
    indicator_of_mem (s := cellOf f i ∪ side f i) ((em (f z = i)).imp (fun e => mem_interior_iff_mem_nhds.2 (k.mono fun _ h => h.trans e))
      fun e => mem_interior_iff_mem_nhds.2 (k.mono fun _ h => h.trans_ne e)) _)
  have lim := ((((a.add b).mass.const_sub (T.B.w : ℝ)).mul_const (comass T.B.ψ)).add te).div_const (T.B.w : ℝ)
  rw [m, ← P.ht_K w' whole T.B.lt, mul_div_cancel_left₀ _ w.ne'] at lim
  have le (n : ℕ) : ht (P.K T.B.w (core T (cellOf f i) (n + 1))) + ht (P.K T.B.w (core T (side f i) (n + 1))) ≤
      ((T.B.w - mass (core T (cellOf f i) (n + 1) + core T (side f i) (n + 1))) * comass T.B.ψ + e n) / T.B.w + ∫ v, locLen (cellCrossingKernel T.B f i) v := by
    have l := ((add_le_add (core_le T _ (n + 1)) (core_le T _ (n + 1))).trans_eq union).trans (indicator_le_self' fun z _ => (target_mem T z).1)
    have m := (mass_mono ((a.add b).term n) whole.1.profile l).trans_lt T.B.lt
    have c := P.ht_cross ((h n).1 (cellOf f i)) ((h n).1 (side f i)) (disjoint_left.2 fun z x y => by
      by_cases e : f z = i
      · simpa [not_le.2 one_pos] using core_far T (by positivity) y (ne_of_mem_side · e)
      · simpa [not_le.2 one_pos] using core_far T (by positivity) x (mt eq_of_mem_cellOf e)) m
    have : ∫ v, P.c.crossLen (core T (cellOf f i) (n + 1)) (core T (side f i) (n + 1)) v ≤ ∫ v, T.B.w * locLen (cellCrossingKernel T.B f i) v := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => crossLen_nonneg (a.term n) (b.term n)) ((integrable_locLen _).const_mul _) ?_
      filter_upwards [ae_integrable (t.sat_cellJunction_eq_top i)] with v k
      rw [locLen_full (t.sat_cellJunction_eq_top i), ← integral_const_mul]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => crossTail_nonneg (a.term n) (b.term n)) (k.const_mul _) (ae_of_all _ fun _ =>
        (crossTail_mono (a.term n) (b.term n) a.limit b.limit (core_le _ _ _) (core_le _ _ _)).trans (t.mul_tail_eq_crossTail ..).ge)
    rw [integral_const_mul] at this
    rw [← sub_le_iff_le_add, le_div_iff₀' w]
    linarith [P.ht_K w' (Square.Subadditive.out ((h n).1 _) ((h n).1 _)).1 m, (h n).2,
      mul_le_mul_of_nonneg_left (comass_mono ((a.add b).term n) whole.1.profile l) (sub_nonneg.2 m.le)]
  have key : ht (T.B.cell (cellOf f i)) + ht (T.B.cell (side f i)) ≤ ht T.B.K + ∫ v, locLen (cellCrossingKernel T.B f i) v := by
    rw [← Degrees.ht_prod (t.bundle_cell i) (t.bdl_cell_side i)]
    refine le_of_forall_gt_imp_ge_of_dense fun c k => ((Degrees.closed c).mem_of_tendsto (b := atTop)
      ((((Lin.Sub.continuous_comap _).tendsto _).comp (a.K (P.F _))).inf_nhds (((Lin.Sub.continuous_comap _).tendsto _).comp (b.K (P.F _)))) ?_).2
    filter_upwards [(lim.add_const _).eventually_le_const k] with n k
    have x (U) := P.isBundle_K T.B.w ((h n).1 U)
    exact ⟨Bdl.prod (x _) (x _), (Degrees.ht_prod (x _) (x _)).trans_le ((le n).trans k)⟩
  have : T.B.K = T.B.cell (side f i) ⊓ T.B.cell (cellOf f i) := by
    refine eq_of_le_of_rk_le (le_inf (K_le_cell _ isOpen_interior) (K_le_cell _ isOpen_interior)) ?_
    have := rk_sup_add_inf (T.B.cell (side f i)) (T.B.cell (cellOf f i))
    rw [T.B.fibred.apart (isOpen_side f i) (isOpen_cellOf f i) (disjoint_side f i), T.B.fibred.rk_top] at this
    rw [P.rk_K w' whole.1.profile T.B.lt.le, ← m, mass_add a.limit b.limit, add_div]
    linarith [T.B.fibred.rk_K (isOpen_side f i), T.B.fibred.rk_K (isOpen_cellOf f i)]
  have k := height_sheaf_sup (t.bdl_cell_side i) (t.bundle_cell i)
  rw [← this, ← cellCrossingKernel] at k
  rw [hid]; linarith

theorem hid_lattice_nonpos (F : Fine 2 x f) : hid (lattice T.B F.1) ≤ 0 :=
  (finsetInf_le _ (tame T F).sat_cellJunction_eq_top).2.1.trans (Finset.sum_nonpos fun i _ => hid_cellJunction_nonpos T F i)

end FiniteCoverTheory.Cost.Locality
