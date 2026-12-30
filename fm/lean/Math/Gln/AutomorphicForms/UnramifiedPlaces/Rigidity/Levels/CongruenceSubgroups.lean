import Mathlib

open Filter Topology Matrix MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Levels

theorem fubini_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {R : Set (X × Y)} (hR : MeasurableSet R) {K : Set X} {B : Set Y} (hK : MeasurableSet K) (hB : MeasurableSet B) {c a : ℝ≥0∞}
    (h1 : ∀ x ∈ K, c ≤ ν (Prod.mk x ⁻¹' R)) (h2 : ∀ x y, (x, y) ∈ R → y ∈ B ∧ μ ((·, y) ⁻¹' R) ≤ a) : c * μ K ≤ a * ν B := by
  rw [← lintegral_indicator_const hK, ← lintegral_indicator_const hB]
  refine le_trans (lintegral_mono fun x => ?_) (((Measure.prod_apply hR).symm.trans (Measure.prod_apply_symm hR)).le.trans (lintegral_mono fun y => ?_))
  · exact Set.indicator_le (g := fun x => ν (Prod.mk x ⁻¹' R)) h1 x
  · by_cases h : ∃ x, (x, y) ∈ R
    · obtain ⟨x, hx⟩ := h
      rw [Set.indicator_of_mem (h2 x y hx).1]; exact (h2 x y hx).2
    · have : ((fun x => (x, y)) ⁻¹' R) = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h ⟨x, hx⟩
      simp [this]

theorem step_sum {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    {κ : G → ℂ} (hi : Integrable κ μ) (hc : HasCompactSupport κ) (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    ∃ ν : G →₀ ℂ, (∀ x ∈ ν.support, κ x ≠ 0) ∧ ∀ W : G → ℂ, (∀ x ∈ H, ∀ g, W (g * x) = W g) → ∀ g,
      ∫ x, κ x * W (g * x) ∂μ = ν.sum fun y c => c * W (g * y) := by
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology ho
  have fin : ((↑) '' Function.support κ : Set (G ⧸ H)).Finite :=
    (hc.isCompact.image (QuotientGroup.continuous_mk (N := H))).finite_of_discrete.subset (Set.image_mono (subset_tsupport κ))
  have := fin.fintype
  choose y hy e using fun c : ((↑) '' Function.support κ : Set (G ⧸ H)) => c.2
  let A (c : ((↑) '' Function.support κ : Set (G ⧸ H))) : Set G := (↑) ⁻¹' {c.1}
  have mA c : MeasurableSet (A c) := ((isOpen_discrete _).preimage QuotientGroup.continuous_mk).measurableSet
  refine ⟨∑ c, Finsupp.single (y c) (∫ x, (A c).indicator κ x ∂μ), fun x hx => ?_, fun W hW g => ?_⟩
  · obtain ⟨c, -, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact hy c
  · rw [← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
    simp only [Finsupp.sum_single_index, zero_mul, ← integral_mul_const]
    rw [← integral_finsetSum _ fun c _ => (hi.indicator (mA c)).mul_const _]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : κ x = 0
    · simp [h, Set.indicator]
    · let c₀ : ((↑) '' Function.support κ : Set (G ⧸ H)) := ⟨x, x, h, rfl⟩
      show _ = ∑ c, _
      rw [Finset.sum_eq_single c₀ (fun c _ d => ?_) (by simp), Set.indicator_of_mem (show x ∈ A c₀ from rfl),
        ← hW _ (QuotientGroup.eq.1 (e c₀)) (g * y c₀)]
      · simp [mul_assoc]
      · rw [Set.indicator_of_notMem (show x ∉ A c from fun m => d (Subtype.ext (Eq.symm m))), zero_mul]

variable {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ} {K : Subgroup (GL (Fin n) F)} {c : ℝ}

theorem sub_le {x y : F} (hc : 0 < c) (hx : ‖x‖ * c ≤ 1) (hy : ‖y‖ * c ≤ 1) : ‖x - y‖ * c ≤ 1 := by
  rw [← le_div_iff₀ hc] at *
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

theorem sum_le {x y : Fin n → F} (hc : 0 < c) (hx : ∀ i, ‖x i‖ * c ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) : ‖∑ i, x i * y i‖ * c ≤ 1 := by
  simp only [← le_div_iff₀ hc] at *
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hy i)).trans (hx i)

theorem row_key (hc : 0 < c) {x y : GL (Fin n) F} (hy : ∀ a b, ‖y.inv a b‖ ≤ 1) {i : Fin n} (h : ∀ j, ‖x.val i j - y.val i j‖ * c ≤ 1) (j) :
    ‖((x * y⁻¹).val - 1) i j‖ * c ≤ 1 := by
  have : (x * y⁻¹).val - 1 = (x.val - y.val) * y.inv := by rw [sub_mul, y.val_inv]; rfl
  rw [this, mul_apply]; exact sum_le hc h fun l => hy l j

theorem col_key (hc : 0 < c) {x y : GL (Fin n) F} (hy : ∀ a b, ‖y.inv a b‖ ≤ 1) {j : Fin n} (h : ∀ i, ‖x.val i j - y.val i j‖ * c ≤ 1) (i) :
    ‖((y⁻¹ * x).val - 1) i j‖ * c ≤ 1 := by
  have : (y⁻¹ * x).val - 1 = y.inv * (x.val - y.val) := by rw [mul_sub, y.inv_val]; rfl
  rw [this, mul_apply]; simp only [mul_comm (y.inv _ _)]; exact sum_le hc h fun l => hy i l

def cong (K : Subgroup (GL (Fin n) F)) (P : Fin n → Fin n → Prop) (c : ℝ) : Set (GL (Fin n) F) := {x | x ∈ K ∧ ∀ i j, P i j → ‖(x.val - 1) i j‖ * c ≤ 1}

theorem diff_le (hc : 0 < c) {x y : GL (Fin n) F} {i j} (hx : ‖(x.val - 1) i j‖ * c ≤ 1) (hy : ‖(y.val - 1) i j‖ * c ≤ 1) : ‖x.val i j - y.val i j‖ * c ≤ 1 := by
  simpa using sub_le hc hx hy

theorem row_grp (hc : 0 < c) (hK : ∀ y ∈ K, ∀ a b, ‖y.val a b‖ ≤ 1) (P : Fin n → Prop) : ∃ H : Subgroup (GL (Fin n) F), ↑H = cong K (fun i _ => P i) c :=
  ⟨Subgroup.ofDiv (cong K (fun i _ => P i) c) ⟨1, one_mem _, by simp⟩ fun x hx y hy => ⟨mul_mem hx.1 (inv_mem hy.1), fun i j h =>
    row_key hc (hK _ (inv_mem hy.1)) (fun l => diff_le hc (hx.2 i l h) (hy.2 i l h)) j⟩, rfl⟩

theorem col_grp (hc : 0 < c) (hK : ∀ y ∈ K, ∀ a b, ‖y.val a b‖ ≤ 1) (P : Fin n → Prop) : ∃ H : Subgroup (GL (Fin n) F), ↑H = cong K (fun _ j => P j) c := by
  have k {x y} (hx : x ∈ cong K (fun _ j => P j) c) (hy : y ∈ cong K (fun _ j => P j) c) : y⁻¹ * x ∈ cong K (fun _ j => P j) c :=
    ⟨mul_mem (inv_mem hy.1) hx.1, fun i j h => col_key hc (hK _ (inv_mem hy.1)) (fun l => diff_le hc (hx.2 l j h) (hy.2 l j h)) i⟩
  have o : (1 : GL (Fin n) F) ∈ cong K (fun _ j => P j) c := ⟨one_mem _, by simp⟩
  have i {y} (hy : y ∈ cong K (fun _ j => P j) c) : y⁻¹ ∈ cong K (fun _ j => P j) c := by simpa using k o hy
  exact ⟨⟨⟨⟨_, fun hx hy => by have := k hy (i hx); rwa [inv_inv] at this⟩, o⟩, i⟩, rfl⟩

theorem ball_eq (hc : 0 < c) (a : F) : {y : F | ‖a - y‖ * c ≤ 1} = Metric.closedBall a c⁻¹ := by
  ext y; simp [dist_eq_norm, norm_sub_rev y, ← le_div_iff₀ hc]

theorem clopen_cong (hc : 0 < c) (P : Fin n → Fin n → Prop) : IsClopen {x : GL (Fin n) F | ∀ i j, P i j → ‖(x.val - 1) i j‖ * c ≤ 1} := by
  simp only [Set.ofPred_forall]
  refine isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j => isClopen_iInter_of_finite fun _ => ?_
  have := (IsUltrametricDist.isClopen_closedBall (0 : F) (inv_pos.2 hc).ne').preimage
    (f := fun x : GL (Fin n) F => (x.val - 1) i j) ((Units.continuous_val.sub continuous_const).matrix_elem i j)
  rw [← ball_eq hc] at this
  simpa using this

theorem cong_open (hc : 0 < c) (ho : IsOpen (K : Set (GL (Fin n) F))) (P) : IsOpen (cong K P c) := ho.inter (clopen_cong hc P).isOpen
theorem cong_compact (hc : 0 < c) (hk : IsCompact (K : Set (GL (Fin n) F))) (P) : IsCompact (cong K P c) := hk.inter_right (clopen_cong hc P).isClosed

theorem cong_nhds {q : ℝ} (hq : 1 < q) (hk : IsCompact (K : Set (GL (Fin n) F))) {U} (hU : U ∈ 𝓝 (1 : GL (Fin n) F)) :
    ∃ m : ℕ, cong K (fun _ _ => True) (q ^ m) ⊆ U := by
  have p (m : ℕ) : 0 < q ^ m := by positivity
  refine exists_subset_nhds_of_isCompact (V := fun m : ℕ => cong K (fun _ _ => True) (q ^ m)) (Antitone.directed_ge fun m m' h x hx => ⟨hx.1, fun i j t => le_trans ?_ (hx.2 i j t)⟩)
    (fun m => cong_compact (p m) hk _) (mem_nhdsSet_iff_forall.2 fun x hx => ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le h) (norm_nonneg _)
  · suffices h : x = (1 : GL (Fin n) F) by rw [h]; exact hU
    refine Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => norm_eq_zero.1 ?_))
    by_contra h
    have h' := (norm_nonneg _).lt_of_ne' h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / ‖(x.val - (1 : GL (Fin n) F).val) i j‖) hq
    rw [div_lt_iff₀' h'] at hm
    exact hm.not_ge ((Set.mem_iInter.1 hx m).2 i j trivial)

theorem row_vol [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
    (ν : Measure F) [SigmaFinite ν] (μ : Measure (GL (Fin n) F)) [SFinite μ] [μ.IsMulRightInvariant] (hc : 1 ≤ c)
    (hK : ∀ y ∈ K, ∀ a b, ‖y.val a b‖ ≤ 1) (ho : IsOpen (K : Set (GL (Fin n) F))) (h1 : ν (Metric.closedBall 0 1) = 1)
    (h2 : ∀ a, ν (Metric.closedBall a c⁻¹) = .ofReal c⁻¹) (h3 : μ K = 1) (P : Fin n → Prop) {N : ℕ} (hN : Nat.card {i // P i} ≤ N) :
    1 ≤ μ.real (cong K (fun i _ => P i) c) * c ^ (N * n) := by
  have c0 : 0 < c := by positivity
  have key := fubini_le μ (Measure.pi fun _ : {i // P i} × Fin n => ν) (R := {p | p.1 ∈ K ∧ ∀ l, ‖p.1.val l.1 l.2 - p.2 l‖ * c ≤ 1}) ?_ ho.measurableSet
    (B := Set.univ.pi fun _ => Metric.closedBall 0 1) (.univ_pi fun _ => measurableSet_closedBall) (c := .ofReal c⁻¹ ^ (Nat.card {i // P i} * n))
    (a := μ (cong K (fun i _ => P i) c)) (fun x hx => ?_) fun x y h => ⟨fun l _ => ?_, ?_⟩
  · rw [h3, Measure.pi_pi, mul_one] at key
    simp only [h1, Finset.prod_const_one, mul_one] at key
    have f : μ (cong K (fun i _ => P i) c) ≠ ⊤ := ((measure_mono fun x hx => hx.1).trans_lt (h3.trans_lt ENNReal.one_lt_top)).ne
    rw [← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_le_iff_le_toReal f, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)] at key
    exact key.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (Nat.mul_le_mul_right _ hN)) ENNReal.toReal_nonneg)
  · refine (measurable_fst ho.measurableSet).inter ?_
    show MeasurableSet {p : GL (Fin n) F × ({i // P i} × Fin n → F) | ∀ l, _}
    simp only [Set.ofPred_forall]
    refine .iInter fun l => measurableSet_le (Measurable.mul_const (Measurable.norm (Measurable.sub ?_ ?_)) _) measurable_const
    · exact (Units.continuous_val.matrix_elem l.1.1 l.2).measurable.comp measurable_fst
    · exact (measurable_pi_apply l).comp measurable_snd
  · have : Prod.mk x ⁻¹' {p : GL (Fin n) F × ({i // P i} × Fin n → F) | p.1 ∈ K ∧ ∀ l, ‖p.1.val l.1 l.2 - p.2 l‖ * c ≤ 1} =
        Set.univ.pi fun l => Metric.closedBall (x.val l.1 l.2) c⁻¹ := by
      ext y; simp only [← ball_eq c0]; exact ⟨fun h l _ => h.2 l, fun h => ⟨hx, fun l => h l trivial⟩⟩
    rw [this, Measure.pi_pi]
    simp [h2]
  · have := sub_le one_pos (x := x.val l.1 l.2) (y := x.val l.1 l.2 - y l) (by simpa using hK x h.1 _ _)
      ((mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans (h.2 l))
    simpa using this
  · rw [← measure_preimage_mul_right μ x⁻¹ (cong _ _ _)]
    refine measure_mono fun z hz => ⟨mul_mem hz.1 (inv_mem h.1), fun i j p => row_key c0 (hK _ (inv_mem h.1)) (fun l => ?_) j⟩
    simpa using sub_le c0 (hz.2 (⟨i, p⟩, l)) (h.2 (⟨i, p⟩, l))

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Levels
