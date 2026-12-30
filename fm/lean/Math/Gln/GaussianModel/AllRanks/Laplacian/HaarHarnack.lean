import Gln.GaussianModel.AllRanks.Laplacian.CantorDiffuseMeasures

noncomputable section
namespace Grand.Laplace.Setting
open Set Filter Topology Pointwise Space CappedLatticeSystems Stage UniformSpace MeasureTheory

variable {Ω : Setting} {O : Set Ω.A} {ε : ℝ}

variable (Ω) in
theorem exists_rep : ∃ ρ : Ω.Rep (Completion Ω.A), ∀ a : Ω.A, ρ.T a = Ω.T a := by
  have u (h : C(Ω.X, ℝ)) : UniformContinuous (Ω.T · • h) := Metric.uniformity_basis_dist_le.tendsto_right_iff.2 fun ε p => by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    filter_upwards [(eventually_near h p).comap _] with a l
    exact (dist_eq_norm ..).trans_le (ContinuousMap.norm_le_of_abs fun x => by simpa [vadd_vadd] using l (a.2 +ᵥ x))
  have k (y : Completion Ω.A) : ∃ P, Ω.Mean univ P ∧ ∀ h : C(Ω.X, ℝ), P • h = Completion.extension (Ω.T · • h) y :=
    have := Completion.isDenseInducing_coe.comap_nhds_neBot y
    exists_mean (l := comap ((↑) : Ω.A → _) (𝓝 y)) (.of_forall fun a => mean_T (mem_univ a)) fun h =>
      ((Completion.continuous_extension.tendsto y).comp tendsto_comap).congr (Completion.extension_coe (u h))
  choose T m e using k
  have c : Continuous T := continuous_induced_rng.2 (continuous_pi fun h => Completion.continuous_extension.congr fun y => (e y h).symm)
  have q (a : Ω.A) : T a = Ω.T a := by ext h; rw [e, Completion.extension_coe (u h)]
  refine ⟨⟨T, fun u y => ?_, m, c, fun n => ?_⟩, q⟩
  · have i (y) : IsClosed {u | T (u + y) = T u * T y} := isClosed_eq (by fun_prop) ((T y).continuous_mul.comp c)
    refine Completion.induction_on u (i y) fun a => ?_
    rw [add_comm, mul_comm]
    exact Completion.induction_on y (i a) fun b => by simp [← Completion.coe_add, q, T_add]
  exact mem_of_superset (Completion.isDenseInducing_coe.closure_image_mem_nhds n)
    (closure_minimal (image_subset_iff.2 fun a i => show Ω.Mean _ (T a) from q a ▸ mean_T i) (isClosed_mean.preimage c))

theorem locallyCompact (n : O ∈ 𝓝 0) (t : TotallyBounded O) : LocallyCompactSpace (Completion Ω.A) :=
  ((t.image (Completion.uniformContinuous_coe _)).closure.isCompact_of_isClosed isClosed_closure).locallyCompactSpace_of_mem_nhds_of_addGroup
    (Completion.isDenseInducing_coe.closure_image_mem_nhds n)

theorem diffuse_one {ρ : Ω.Rep (Completion Ω.A)} (e : ∀ a : Ω.A, ρ.T a = Ω.T a) : ρ.Diffuse 1 := fun B b K n => by
  obtain ⟨C, H⟩ := gap ((Completion.continuous_coe Ω.A).tendsto 0 n) ((bounded_of_compact (isCompact_singleton (x := 0))).union b)
  refine ⟨C, fun g ω d r D o l b m x => le_of_forall_pt (fun a => ?_) x⟩
  simp only [one_smul] at l ⊢
  have k (b y : Ω.A) (i : ↑y ∈ K) : |g (Ω.pt (a + (b + y))) - g (Ω.pt (b + a))| ≤ r := by
    convert (o y i (Ω.pt (b + a))).trans (l _) using 3; simp only [e, T_apply, vadd_pt]; abel_nf
  have t (b i b' i') := H _ d (deg_mean D (mean_T (mem_univ a))) b i b' i' (g (Ω.pt (b + a)) + r) (g (Ω.pt (b' + a)) - r)
    (fun y i => by rw [T_apply, vadd_pt]; linarith [(abs_le.1 (k b y i)).2]) fun y i => by rw [T_apply, vadd_pt]; linarith [(abs_le.1 (k b' y i)).1]
  have p := t b (.inr m) 0 (.inl rfl)
  have q := t 0 (.inl rfl) b (.inr m)
  simp only [zero_add, ContinuousMap.abs_apply, ContinuousMap.sub_apply, T_apply, vadd_pt, abs_le] at p q ⊢
  constructor <;> linarith [(abs_nonneg _).trans (k 0 0 (mem_of_mem_nhds n))]

theorem good_of_compact [LocallyCompactSpace (Completion Ω.A)] (n : O ∈ 𝓝 0) : ∃ S, Ω.Mean O S ∧ Ω.Good S := by
  borelize (Completion Ω.A)
  obtain ⟨ρ, e⟩ := Ω.exists_rep
  let F (g : C(Ω.X, ℝ)) (y) := (ρ.T y • g) Ω.zero
  have cF (g) : Continuous (F g) := by fun_prop
  have eF (g) (a : Ω.A) : F g a = g (Ω.pt a) := by simp [F, e]
  have conv {U κ O} (b : IsBump .addHaar U κ) (m : ∀ y ∈ U, Ω.Mean O (ρ.T y)) :
      ∃ P, Ω.Mean O P ∧ ∀ g (a : Ω.A), (P • g) (Ω.pt a) = ∫ y, κ (y - a) * F g y ∂.addHaar := by
    have i := integrable_of_integral_eq_one b.total
    obtain ⟨P, m, q⟩ := exists_mean_integral b.nonneg b.total (fun y n => m y (b.mem y n)) (ρ.integrable i)
    refine ⟨P, m, fun g a => ?_⟩
    rw [← eF, q]; simp only [F]
    rw [ρ.smul_integral i, ContinuousMap.integral_apply (ρ.integrable (i.comp_sub_right _) g)]; rfl
  obtain ⟨K, c, H⟩ := Ω.c_le_pt
  obtain ⟨B, cB, sB⟩ := exists_compact_superset ((c.insert 0).image (Completion.continuous_coe _))
  obtain ⟨t, T⟩ := H _ (isOpen_interior.preimage (Completion.continuous_coe _)) fun a i => sB ⟨a, .inr i, rfl⟩
  have B0 : B ∈ 𝓝 0 := mem_interior_iff_mem_nhds.1 (sB ⟨0, .inl rfl, rfl⟩)
  have out (k y) : y ∉ B → F (Ω.c k) y ≤ t := Completion.induction_on y (isClosed_imp cB.isClosed.isOpen_compl (isClosed_le (cF _) continuous_const))
    fun a n => eF _ a ▸ T k a fun i => n (interior_subset i)
  have iF (g) : IntegrableOn (F g) B .addHaar := (cF g).continuousOn.integrableOn_compact cB
  have bd : BddAbove (range fun k => ∫ y in B, F (Ω.c k) y ∂.addHaar) := by
    obtain ⟨κ, b, -, -, δ, p, low⟩ := exists_bump_pos .addHaar ((cB.add cB.neg).insert 0) (insert_nonempty ..) isOpen_univ (subset_univ _) rfl
    obtain ⟨P, m, q⟩ := conv b fun y _ => ρ.mean y
    have i (a g) : Integrable (fun y => κ (y - a) * F g y) .addHaar := by
      simpa using (b.integrable ((cF g).comp (continuous_add_const a))).comp_sub_right a
    obtain ⟨z, far⟩ : ∃ z : Ω.A, ↑z ∉ B + -tsupport κ + -B := by
      obtain ⟨N, n, bN⟩ := Ω.exists_bounded
      obtain ⟨s, f, l⟩ := totallyBounded_iff_subset_finite_iUnion_nhds_zero.1
        (totallyBounded_preimage (Completion.isUniformInducing_coe _) ((cB.add b.compact.isCompact.neg).add cB.neg).totallyBounded) N n
      exact Filter.nonempty_of_mem (((bounded_of_compact f.isCompact).add bN).mono (l.trans iUnion_add_left_image.le))
    obtain ⟨C, G⟩ := gap ((Completion.continuous_coe Ω.A).tendsto 0 B0) (bounded_of_compact (toFinite {0, z}).isCompact)
    obtain ⟨d, D⟩ := Ω.c_deg
    refine ⟨(C * d + t) / δ, forall_mem_range.2 fun k => (le_div_iff₀' p).2 (sub_le_iff_le_add.1 ?_)⟩
    obtain ⟨u, D, w⟩ := D k
    have F0 (y) : 0 ≤ F (Ω.c k) y := (ρ.mean y).ge fun _ _ => Ω.c_nonneg ..
    refine G _ d (deg_mean (w ▸ deg_fn D) m) z (by simp) 0 (by simp) _ _ (fun a j => ?_) fun a j => ?_ <;> rw [q]
    · refine integral_smul_mem (K := Iic t) isClosed_Iic (convex_Iic t) (fun _ => b.nonneg _) ((integral_sub_right_eq_self ..).trans b.total) (i ..)
        fun y n => out k y fun h => far ?_
      convert add_mem_add (add_mem_add h (neg_mem_neg.2 (subset_tsupport κ n))) (neg_mem_neg.2 j.out) using 1
      rw [Completion.coe_add]; abel
    rw [← integral_const_mul, zero_add]
    refine (setIntegral_mono_on ((iF _).const_mul δ) (i ..).integrableOn cB.measurableSet fun y h => ?_).trans
      (setIntegral_le_integral (i ..) (.of_forall fun y => mul_nonneg (b.nonneg _) (F0 y)))
    exact mul_le_mul_of_nonneg_right (low _ (.inr (sub_eq_add_neg B B ▸ sub_mem_sub h j))) (F0 y)
  obtain ⟨κ, -, b, -⟩ := exists_bumps .addHaar (ρ.near n)
  obtain ⟨S, m, q⟩ := conv b fun _ => id
  obtain ⟨M, top⟩ := b.continuous.bddAbove_range_of_hasCompactSupport b.compact
  refine ⟨S, m, fun ε p => ?_⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p M
  obtain ⟨j, near⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ k, ∫ y in B, F (Ω.c k) y ∂.addHaar) δ0)
  refine ⟨max t ‖Ω.c j‖, fun k x => le_of_forall_pt (fun a => ?_) x⟩
  have M0 := (b.nonneg 0).trans (top ⟨0, rfl⟩)
  have mono {i l} (h : i ≤ l) (y) : F (Ω.c i) y ≤ F (Ω.c l) y := (ρ.mean y).le_smul (Ω.c_mono h) _
  have pk (s y) : F (Ω.peak s k) y = max (F (Ω.c k) y - s) 0 := Completion.induction_on y (isClosed_eq (cF _) (by fun_prop)) (by simp [eF])
  simp only [q, pk]
  refine (integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (b.nonneg _) (le_max_right ..))
    ((((iF (Ω.c (max k j))).sub (iF (Ω.c j))).integrable_indicator cB.measurableSet).const_mul M) (.of_forall fun y => ?_)).trans ?_
  · refine mul_le_mul (top ⟨_, rfl⟩) ?_ (le_max_right ..) M0
    by_cases h : y ∈ B
    · rw [indicator_of_mem h]
      exact max_le (sub_le_sub (mono (le_max_left ..) y) (le_max_of_le_right ((ρ.mean y).le fun _ _ => (Ω.c j).apply_le_norm _)))
        (sub_nonneg.2 (mono (le_max_right ..) y))
    simp [h, out k y h]
  rw [integral_const_mul, integral_indicator cB.measurableSet, integral_sub' (iF _) (iF _)]
  nlinarith [le_ciSup bd (max k j)]

theorem exists_good (n : O ∈ 𝓝 0) : ∃ S, Ω.Mean O S ∧ Ω.Good S := by
  by_cases! h : ∃ O ∈ 𝓝 (0 : Ω.A), TotallyBounded O
  · obtain ⟨_, o, t⟩ := h
    have := locallyCompact o t
    exact good_of_compact n
  obtain ⟨ν, m, C, l⟩ := exists_square h n
  exact ⟨ν, m, good_of_square m l⟩

theorem exists_harnack (F : Finset C(Ω.X, ℝ)) (p : 0 < ε) : ∃ P, Ω.Mean univ P ∧ (∀ h ∈ F, ‖P • h - h‖ ≤ ε) ∧ Ω.HarnackEstimate P := by
  by_cases! h : ∃ O ∈ 𝓝 (0 : Ω.A), TotallyBounded O
  · obtain ⟨_, o, t⟩ := h
    have := locallyCompact o t
    obtain ⟨ρ, e⟩ := Ω.exists_rep
    obtain ⟨P, m, n, H⟩ := ρ.harnack F p
    exact ⟨P, m, n, one_mul P ▸ H 1 (mean_one trivial) (diffuse_one e)⟩
  obtain ⟨B, o, b⟩ := Ω.exists_bounded
  obtain ⟨ν, m, C, l⟩ := exists_square h (neg_mem_nhds_zero _ (inter_mem o (F.eventually_all.2 fun h _ => eventually_near h (half_pos p))))
  obtain ⟨P, m', n, H⟩ := Ω.torRep.harnack F (half_pos p)
  replace m := m.star.mono (neg_neg _).le
  refine ⟨_, m.mul' m', fun h i => ?_, H _ m.univ (diffuse_of_square (C := C) m (b.mono inter_subset_left) (by simpa))⟩
  have a : ‖star ν • h - h‖ ≤ ε / 2 := ContinuousMap.norm_le_of_abs fun x => m.abs_sub_le fun _ j => j.2 h i x
  have b := (m.norm_le _).trans (n h i)
  rw [smul_sub, smul_smul] at b
  linarith [norm_sub_le_norm_sub_add_norm_sub ((star ν * P) • h) (star ν • h) h]

end Grand.Laplace.Setting
