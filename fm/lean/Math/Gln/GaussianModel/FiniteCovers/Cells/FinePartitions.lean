import Gln.GaussianModel.FiniteCovers.Cells.BallVolumes

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations MeasureTheory Metric Set Filter Topology Cells
variable {Z : Flow} {I J : Type*} {U : I → Set Z} {V : J → Set Z} {B B' : Set Z} {N M : ℝ}

theorem edge_preimage (e : Z ≃ᵢ Z) (U : I → Set Z) (η : ℝ) : edge (fun i => e ⁻¹' U i) η = e ⁻¹' edge U η := by
  ext z; simp [edge, ← image_subset_iff]

namespace IsFine

theorem mono (h : IsFine B N U) (b : B' ⊆ B) (n : N ≤ M) : IsFine B' M U :=
  ⟨h.isOpen, h.disjoint, fun η p => by grw [b, h.le η p, n]⟩

theorem ae_mem (h : IsFine B N U) : ∀ᵐ z, z ∈ B → ∃ i, z ∈ U i := by
  have t : Tendsto (fun η => ENNReal.ofReal (N * η)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto' _ _ (by simp))
  refine ae_iff.2 (nonpos_iff_eq_zero.1 (ge_of_tendsto t (eventually_nhdsWithin_of_forall fun η p => (measure_mono fun z m => ?_).trans (h.le η p))))
  have ⟨a, b⟩ := Classical.not_imp.1 m
  exact ⟨a, fun i s => b ⟨i, s (mem_ball_self p)⟩⟩

theorem inter (h : IsFine B N U) (k : IsFine B M V) (n : 0 ≤ N) (m : 0 ≤ M) : IsFine B (N + M) fun i : I × J => U i.1 ∩ V i.2 where
  isOpen _ := (h.isOpen _).inter (k.isOpen _)
  disjoint _ _ e := (not_and_or.1 (mt Prod.ext_iff.2 e)).elim (fun e => (h.disjoint e).mono inter_subset_left inter_subset_left)
    fun e => (k.disjoint e).mono inter_subset_right inter_subset_right
  le η p := by
    grw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), ← h.le η p, ← k.le η p, ← measure_union_le, ← inter_union_distrib_left]
    gcongr
    intro z; simp only [edge, mem_ofPred_eq, mem_union, Prod.forall, subset_inter_iff]; grind

theorem pi [Fintype J] {I : J → Type*} {U : ∀ j, I j → Set Z} (h : ∀ j, IsFine B N (U j)) :
    IsFine B (Fintype.card J * N) fun f : ∀ j, I j => ⋂ j, U j (f j) where
  isOpen _ := isOpen_iInter_of_finite fun j => (h j).isOpen _
  disjoint _ _ e := have ⟨j, e⟩ := Function.ne_iff.1 e; ((h j).disjoint e).mono (iInter_subset _ j) (iInter_subset _ j)
  le η p := calc
    _ ≤ volume (⋃ j, B ∩ edge (U j) η) := by
      refine measure_mono fun z ⟨b, e⟩ => ?_
      by_contra n
      simp [edge, b] at n
      choose f s using n
      exact e f (subset_iInter s)
    _ ≤ _ := (measure_iUnion_fintype_le ..).trans ((Finset.sum_le_sum fun j _ => (h j).le η p).trans_eq (by simp [mul_assoc]))

theorem comp (h : IsFine B N U) {e : J → I} (i : Function.Injective e) (s : ∀ i, ∀ z ∈ B, z ∈ U i → i ∈ range e) : IsFine B N fun j => U (e j) :=
  ⟨fun _ => h.isOpen _, fun _ _ n => h.disjoint (i.ne n), fun η p => (h.le η p).trans' (measure_mono fun z ⟨b, k⟩ =>
    ⟨b, fun i l => have ⟨j, e⟩ := s i z b (l (mem_ball_self p)); k j (by simpa only [e])⟩)⟩

theorem equiv (h : IsFine B N U) (e : J ≃ I) : IsFine B N fun j => U (e j) := h.comp e.injective fun i _ _ _ => e.surjective i

theorem preimage (h : IsFine B N U) (e : Z ≃ᵢ Z) (m : MeasurePreserving e) : IsFine (e ⁻¹' B) N fun i => e ⁻¹' U i :=
  ⟨fun i => (h.isOpen i).preimage e.continuous, fun _ _ n => (h.disjoint n).preimage _, fun η p => by
    rw [edge_preimage, ← preimage_inter, m.measure_preimage_emb e.toHomeomorph.measurableEmbedding]; exact h.le η p⟩

theorem shift (h : IsFine B N U) (a b : Z) : IsFine ((a * · * b) ⁻¹' B) N fun i => (a * · * b) ⁻¹' U i :=
  (h.preimage (.mulRight b) (measurePreserving_mul_right ..)).preimage (.mulLeft a) (measurePreserving_mul_left ..)

theorem inv (h : IsFine B N U) : IsFine B⁻¹ N fun i => (U i)⁻¹ := h.preimage (.inv Z) (Measure.measurePreserving_inv _)

theorem of_colours (h : IsFine (Z.pos ⁻¹' Icc 0 1) N U) (c : ∀ i z t, z * Z.real t ∈ U i ↔ z ∈ U i) {a b : ℝ} (l : a ≤ b) :
    IsFine (Z.pos ⁻¹' Icc a b) ((b - a) * N) U := by
  refine ⟨h.isOpen, h.disjoint, fun η p => ?_⟩
  have e := volume_colours (U := edge U η) fun z t => by
    rw [← Set.ext_iff.1 (congrArg (edge · η) (funext fun i => Set.ext (c i · t) : (fun i => IsometryEquiv.mulRight (Z.real t) ⁻¹' U i) = U)) z]
    simp only [edge_preimage]; rfl
  have := h.le η p
  rw [e] at this ⊢
  rw [mul_assoc, ENNReal.ofReal_mul (by linarith), Real.volume_Icc]
  gcongr; simpa using this

end IsFine

theorem exists_slices {φ : Z → ℝ} (c : Continuous φ) (b : Bornology.IsBounded B) {K r a R : ℝ} (p : 0 < r) (k : r ≤ K) (z : 0 ≤ R)
    (range : ∀ x ∈ B, |φ x - a| ≤ R) (lip : ∀ x ∈ B, ∀ y, dist y x < 1 → |φ y - φ x| ≤ K * dist y x) :
    ∃ (I : Type) (_ : Fintype I) (U : I → Set ℝ), Fintype.card I ≤ 2 * R / r + 2 ∧ IsFine B (20 * volume.real B * K / r) (φ ⁻¹' U ·) ∧
      ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, |x - y| < r := by
  have := Fact.mk (b.measure_lt_top (μ := volume))
  have K0 := p.trans_le k
  obtain ⟨s, ⟨s₁, s₂⟩, h⟩ := exists_level (volume.restrict B) (f := fun z => Int.fract (φ z / r)) (c.div_const r).measurable.fract 4⁻¹ (r := 2⁻¹) (by norm_num)
  let U (n : ℤ) := {x | x / r - s ∈ Ioo (n : ℝ) (n + 1)}
  have floor {n x} (m : x ∈ U n) : ⌊x / r - s⌋ = n := Int.floor_eq_iff.2 ⟨m.1.le, m.2⟩
  have F : IsFine B (20 * volume.real B * K / r) (φ ⁻¹' U ·) := by
    refine ⟨fun _ => isOpen_Ioo.preimage (f := fun z => φ z / r - s) (by fun_prop), fun i j n => disjoint_left.2 fun z a b => n ((floor a).symm.trans (floor b)), fun η q => ?_⟩
    rw [show 20 * volume.real B * K / r * η = 20 * volume.real B * (K * η / r) by ring]
    obtain l | l := le_or_gt 4⁻¹ (K * η / r)
    · grw [inter_subset_left, ← l, ← ofReal_measureReal this.1.ne]
      gcongr; linarith [measureReal_nonneg (μ := volume) (s := B)]
    have h := h (K * η / r) (by positivity)
    rw [measureReal_restrict_apply_univ] at h
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (h.trans_eq (by ring)))
    grw [ofReal_measureReal, ← Measure.le_restrict_apply]
    refine measure_mono fun x ⟨m, e⟩ => ⟨le_of_not_gt (b := K * η / r) (a := |Int.fract (φ x / r) - s|) fun far => e ⌊φ x / r - s⌋ fun y n => ?_, m⟩
    have η1 : η < 1 := by rw [div_lt_iff₀ p] at l; nlinarith
    have near : |φ y / r - φ x / r| ≤ K * η / r := by
      rw [← sub_div, abs_div, abs_of_pos p]; gcongr; exact (lip x m y (lt_trans n η1)).trans (by gcongr; exact le_of_lt n)
    rw [abs_le] at near
    have f₁ := Int.floor_le (φ x / r)
    have f₂ := Int.lt_floor_add_one (φ x / r)
    have : 0 < K * η / r := by positivity
    simp only [Int.fract] at far
    obtain far | far := lt_abs.1 far
    · rw [floor (n := ⌊φ x / r⌋)] <;> constructor <;> linarith
    · rw [floor (n := ⌊φ x / r⌋ - 1)] <;> constructor <;> push_cast <;> linarith
  refine ⟨Finset.Icc ⌊(a - R) / r - s⌋ ⌊(a + R) / r - s⌋, inferInstance, (U ·), ?_, F.comp Subtype.val_injective fun i x m n => ⟨⟨i, ?_⟩, rfl⟩, fun i x m y n => ?_⟩
  · have l : ⌊(a - R) / r - s⌋ ≤ ⌊(a + R) / r - s⌋ := by gcongr; linarith
    rw [Fintype.card_coe, ← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
    push_cast
    linear_combination Int.floor_le ((a + R) / r - s) + Int.lt_floor_add_one ((a - R) / r - s)
  · have := abs_le.1 (range x m)
    rw [← floor n, Finset.mem_Icc]; constructor <;> gcongr <;> linarith
  · simpa [← sub_div, abs_div, abs_of_pos p, div_lt_one p] using Int.abs_sub_lt_one_of_floor_eq_floor ((floor m).trans (floor n).symm)

theorem exists_grid [Fintype J] (φ : J → Z → ℝ) (c : ∀ j, Continuous (φ j)) (b : Bornology.IsBounded B) {K r : ℝ} (p : 0 < r) (k : r ≤ K)
    (lip : ∀ j, ∀ x ∈ B, ∀ y, dist y x < 1 → |φ j y - φ j x| ≤ K * dist y x) :
    ∃ (n : ℕ) (U : Fin n → Set Z), IsFine B (20 * Fintype.card J * volume.real B * K / r) U ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ∀ j, |φ j x - φ j y| < r) ∧ ∀ i, ∀ x ∈ U i, ∀ y, (∀ j, φ j x = φ j y) → y ∈ U i := by
  classical
  choose R z range using fun j => (b.isCompact_closure.image (c j)).isBounded.subset_closedBall_lt 0 0
  choose I _ U _ fine small using fun j => exists_slices (c j) b p k (z j).le (fun x m => range j ⟨x, subset_closure m, rfl⟩) (lip j)
  refine ⟨_, _, ((IsFine.pi fine).equiv (Fintype.equivFin _).symm).mono le_rfl (le_of_eq (by ring)), ?_, ?_⟩ <;> simp only [mem_iInter, mem_preimage]
  · exact fun i x m y n j => small j _ _ (m j) _ (n j)
  · exact fun i x m y e j => e j ▸ m j

variable (Z) [Linear Z]

theorem Linear.exists_colours : ∃ C : ℕ, ∀ r ∈ Ioc (0 : ℝ) 1, ∃ (n : ℕ) (U : Fin n → Set Z), n ≤ (C / r) ^ C ∧
    (∀ ξ, ∀ b ≥ 1, IsFine (Z.pos ⁻¹' Icc (ξ - b) (ξ + b)) (C * b / r) U) ∧ (∀ᵐ z, ∃ i, z ∈ U i) ∧
      (∀ i z t, z * Z.real t ∈ U i ↔ z ∈ U i) ∧ ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist (Z.phase x) (Z.phase y) ≤ r := by
  classical
  obtain ⟨J, _, φ, real, lip, bdd, K, k, near⟩ := exists_coords Z
  obtain ⟨C, c₁, c₂, c₃⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (4 * K)).and
    ((eventually_ge_atTop (Fintype.card J : ℝ)).and (eventually_ge_atTop (40 * Fintype.card J * K))))).exists
  refine ⟨C, fun r ⟨p, l⟩ => ?_⟩
  choose I _ U card fine small using fun j => exists_slices (LipschitzWith.mk_one (f := φ j) (lip j)).continuous
    (Z.isCompact_preimage_pos (isCompact_Icc (a := 0) (b := 1))).isBounded (r := r / K) (a := 0) (by positivity) (div_le_one_of_le₀ (l.trans k) (by positivity))
    zero_le_one (fun x _ => by simpa using bdd j x) fun x _ y _ => by simpa using lip j y x
  have F := (IsFine.pi fine).equiv (Fintype.equivFin _).symm
  have G (ξ b : ℝ) (l : b ≥ 1) := (F.of_colours (by simp [real]) (show ξ - b ≤ ξ + b by linarith)).mono (M := C * b / r) le_rfl (by
    grw [← c₃]; simp [measureReal_def, Z.volume_preimage_pos]; field_simp; linarith)
  refine ⟨_, _, ?_, G, ?_, by simp [real], fun i x m y n => ?_⟩
  · rw [Fintype.card_pi, Nat.cast_prod]
    calc _ ≤ ∏ _ : J, (C / r : ℝ) := by gcongr with j; grw [card, ← c₁]; field_simp; linarith
      _ ≤ _ := by rw [Finset.prod_const]; exact pow_le_pow_right₀ ((one_le_div p).2 (by linarith)) (by exact_mod_cast c₂)
  · filter_upwards [ae_all_iff.2 fun n : ℤ => (G n 1 le_rfl).ae_mem] with z h
    exact h ⌊Z.pos z⌋ ⟨by linarith [Int.floor_le (Z.pos z)], (Int.lt_floor_add_one _).le⟩
  · exact (near x y _ (by positivity) fun j => (small j _ _ (mem_iInter.1 m j) _ (mem_iInter.1 n j)).le).trans_eq (by field_simp)

theorem Linear.exists_cells : ∃ C : ℕ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ξ, ∀ b ≥ 1, ∃ (n : ℕ) (U : Fin n → Set Z), n ≤ b * (C / r) ^ C ∧
    IsFine (Z.pos ⁻¹' Icc (ξ - b) (ξ + b)) (C * b / r) U ∧ (∀ᵐ z, ∃ i, z ∈ U i) ∧
      ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, Z.pos x ∈ Icc (ξ - b) (ξ + b) → dist x y ≤ r := by
  obtain ⟨C, h⟩ := Linear.exists_colours Z
  refine ⟨2 * C + 80, fun r ⟨p, l⟩ ξ b k => ?_⟩
  obtain ⟨n, V, count, fine, -, -, small⟩ := h r ⟨p, l⟩
  let B := Z.pos ⁻¹' Icc (ξ - 2 * b) (ξ + 2 * b)
  have vol : volume B = .ofReal (4 * b) := by rw [Z.volume_preimage_pos measurableSet_Icc, Real.volume_Icc]; ring_nf
  obtain ⟨I, _, U, card, F, thin⟩ := exists_slices (B := B) (a := ξ) (R := 2 * b) Z.continuous_pos (Z.isCompact_setOf_pos_mem_Icc _ _).isBounded p l (by positivity)
    (fun x m => abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩) fun x _ y _ => by simpa using Z.abs_pos_sub_le y x
  have G := (F.inter (fine ξ (2 * b) (by linarith)) (by positivity) (by positivity)).mono (M := (2 * C + 80 : ℕ) * b / r) le_rfl
    (by rw [measureReal_def, vol, ENNReal.toReal_ofReal (by positivity)]; push_cast; exact le_of_eq (by ring))
  let W (i : Option (I × Fin n)) : Set Z := i.elim Bᶜ fun i => Z.pos ⁻¹' U i.1 ∩ V i.2 ∩ Z.pos ⁻¹' Ioo (ξ - 2 * b) (ξ + 2 * b)
  have sub : Z.pos ⁻¹' Icc (ξ - b) (ξ + b) ⊆ B := preimage_mono (Icc_subset_Icc (by linarith) (by linarith))
  have W' : IsFine (Z.pos ⁻¹' Icc (ξ - b) (ξ + b)) ((2 * C + 80 : ℕ) * b / r) W := by
    refine ⟨?_, ?_, fun η q => ?_⟩
    · rintro (_ | i)
      exacts [(isClosed_Icc.preimage Z.continuous_pos).isOpen_compl, (G.isOpen i).inter (isOpen_Ioo.preimage Z.continuous_pos)]
    · have (i : I × Fin n) : Disjoint (W none) (W (some i)) := disjoint_left.2 fun z a b => a (Ioo_subset_Icc_self b.2)
      rintro (_ | i) (_ | j) n
      exacts [(n rfl).elim, this j, (this i).symm, (G.disjoint (by simpa using n : i ≠ j)).mono inter_subset_left inter_subset_left]
    obtain e | e := le_total η 1
    · refine (G.le η q).trans' (measure_mono fun z ⟨m, n⟩ => ⟨sub m, fun i s => n (some i) (subset_inter s fun y d => ?_)⟩)
      have := abs_lt.1 ((Z.abs_pos_sub_le y z).trans_lt d)
      constructor <;> linarith [m.1, m.2]
    · grw [inter_subset_left, sub, vol, ← e, l]
      gcongr .ofReal ?_; push_cast; nlinarith [C.cast_nonneg (α := ℝ)]
  refine ⟨_, _, ?_, W'.equiv (Fintype.equivFin _).symm, ?_, fun i => ?_⟩
  · have one : 1 ≤ ((2 * C + 80 : ℕ) : ℝ) / r := (one_le_div p).2 (l.trans (by norm_cast; omega))
    have a : (n : ℝ) ≤ ((2 * C + 80 : ℕ) / r) ^ C := count.trans (by gcongr; omega)
    have c : (Fintype.card I : ℝ) + 1 ≤ b * ((2 * C + 80 : ℕ) / r) := by grw [card]; push_cast; field_simp; nlinarith [C.cast_nonneg (α := ℝ)]
    calc _ = (Fintype.card I : ℝ) * n + 1 := by simp
      _ ≤ (Fintype.card I + 1) * ((2 * C + 80 : ℕ) / r) ^ C := by rw [add_one_mul]; gcongr; exact one_le_pow₀ one
      _ ≤ b * ((2 * C + 80 : ℕ) / r) ^ (C + 1) := by grw [c, pow_succ', mul_assoc]
      _ ≤ _ := by gcongr b * ?_; exact pow_le_pow_right₀ one (by omega)
  · filter_upwards [G.ae_mem, Z.measurePreserving_pos.quasiMeasurePreserving.ae (Ioo_ae_eq_Icc (a := ξ - 2 * b) (b := ξ + 2 * b)).mem_iff] with z h e
    refine (Fintype.equivFin _).symm.surjective.exists.1 (show ∃ i, z ∈ W i from ?_)
    by_cases m : z ∈ B
    exacts [(h m).elim fun i n => ⟨some i, n, e.2 m⟩, ⟨none, m⟩]
  · obtain _ | i := (Fintype.equivFin _).symm i <;> intro x m y n t
    · exact (m (sub t)).elim
    · exact Linear.dist_eq_max x y ▸ max_le (thin _ _ m.1.1 _ n.1.1).le (small _ _ m.1.2 _ n.1.2)

end FiniteCoverTheory
