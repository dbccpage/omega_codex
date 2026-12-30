import Gln.GaussianModel.FiniteCovers.Cells.FinePartitions
import Gln.GaussianModel.FiniteCovers.Probes.StepFunctions

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations MeasureTheory Set Filter

variable {Z : Flow} {ι κ γ : Type*} {f : Z → ι} {g : Z → κ} {b b' x x' : ℝ}

structure Fine (b x : ℝ) (f : Z → ι) : Prop extends Stepwise f where
  isFine : IsFine (Z.pos ⁻¹' Icc (-b) b) (2 ^ x) (cellOf f)

theorem mem_edge_cellOf {η : ℝ} (p : 0 < η) {z} : z ∈ edge (cellOf f) η ↔ ∃ y, dist y z < η ∧ f y ≠ f z := by
  simp only [edge, cellOf, Metric.isOpen_ball.subset_interior_iff, mem_ofPred_eq]
  refine ⟨fun h => by simpa [subset_def] using h (f z), fun ⟨y, d, n⟩ i h => n ((h d).trans (h (Metric.mem_ball_self p)).symm)⟩

theorem fine_iff : Fine b x f ↔ Stepwise f ∧ ∀ η > 0, volume {z | |Z.pos z| ≤ b ∧ ∃ y, dist y z < η ∧ f y ≠ f z} ≤ .ofReal (2 ^ x * η) := by
  have e η (p : 0 < η) : Z.pos ⁻¹' Icc (-b) b ∩ edge (cellOf f) η = {z | |Z.pos z| ≤ b ∧ ∃ y, dist y z < η ∧ f y ≠ f z} := by
    ext; simp [mem_edge_cellOf p, abs_le]
  exact ⟨fun h => ⟨h.1, fun η p => e η p ▸ h.isFine.le η p⟩, fun h => ⟨h.1, isOpen_cellOf f,
    fun i j n => disjoint_left.2 fun z a b => n ((eq_of_mem_cellOf a).symm.trans (eq_of_mem_cellOf b)), fun η p => e η p ▸ h.2 η p⟩⟩

namespace Fine

theorem of_isFine {U : κ → Set Z} (s : Stepwise f) (h : IsFine (Z.pos ⁻¹' Icc (-b) b) (2 ^ x) U) (e : ∀ i, ∀ y ∈ U i, ∀ z ∈ U i, f y = f z) : Fine b x f :=
  fine_iff.2 ⟨s, fun η p => (h.le η p).trans' <| measure_mono fun z ⟨l, y, d, n⟩ =>
    ⟨abs_le.1 l, fun i m => n (e i y (m d) z (m (Metric.mem_ball_self p)))⟩⟩

theorem mono (h : Fine b x f) (l : b' ≤ b) (k : x ≤ x') : Fine b' x' f :=
  ⟨h.1, h.isFine.mono (preimage_mono (Icc_subset_Icc (neg_le_neg l) l)) (Real.rpow_le_rpow_of_exponent_le one_le_two k)⟩

theorem comp (h : Fine b x f) (F : ι → κ) : Fine b x fun z => F (f z) :=
  of_isFine (h.1.comp F) h.isFine fun _ _ a _ b => by rw [eq_of_mem_cellOf a, eq_of_mem_cellOf b]

theorem const (i : ι) : Fine b x fun _ : Z => i := fine_iff.2 ⟨.const i, by simp⟩

theorem prod (h : Fine b x f) (k : Fine b x g) : Fine b (x + 1) fun z => (f z, g z) :=
  of_isFine (h.1.prod k.1) ((h.isFine.inter k.isFine (by positivity) (by positivity)).mono le_rfl (by rw [Real.rpow_add_one two_ne_zero, mul_two]))
    fun _ _ a _ b => by rw [eq_of_mem_cellOf a.1, eq_of_mem_cellOf b.1, eq_of_mem_cellOf a.2, eq_of_mem_cellOf b.2]

theorem mul_right (h : Fine b x f) (u : Z) : Fine (b - |Z.pos u|) x fun z => f (z * u) := by
  refine of_isFine (h.1.mul_right u) ((h.isFine.shift 1 u).mono (fun z m => ?_) le_rfl) fun _ _ a _ b => ?_
  · simp only [mem_preimage, one_mul, mem_Icc, ← abs_le, Z.pos_mul] at m ⊢; linarith [abs_add_le (Z.pos z) (Z.pos u)]
  · simp only [mem_preimage, one_mul] at a b; rw [eq_of_mem_cellOf a, eq_of_mem_cellOf b]

theorem inv (h : Fine b x f) : Fine b x fun z => f z⁻¹ :=
  of_isFine h.1.inv (h.isFine.inv.mono (fun z m => by simpa [neg_le, and_comm] using m) le_rfl) fun _ _ a _ b =>
    (eq_of_mem_cellOf (f := f) a).trans (eq_of_mem_cellOf (f := f) b).symm

end Fine

variable (Z) in
theorem exists_centres [Linear Z] : ∃ C : ℕ, ∀ b y : ℕ, ∃ c : Z → Z, Fine b (y + b + C) c ∧ ∀ z, |Z.pos z| ≤ b → dist (c z) z ≤ 2⁻¹ ^ y := by
  classical
  obtain ⟨C, h⟩ := Linear.exists_cells Z
  refine ⟨C, fun b y => ?_⟩
  have r : (0 : ℝ) < 2⁻¹ ^ y := by positivity
  obtain ⟨n, U, -, fine, ae, small⟩ := h _ ⟨r, pow_le_one₀ (by norm_num) (by norm_num)⟩ 0 (b + 1) (by simp)
  obtain ⟨t, -, fin, cover⟩ := (Z.isCompact_preimage_pos (isCompact_Icc (a := -(b : ℝ)) (b := b))).finite_cover_balls r
  have (z : Z) : ∃ u ∈ insert 1 t, |Z.pos z| ≤ b → dist u z ≤ 2⁻¹ ^ y := by
    by_cases l : |Z.pos z| ≤ b
    · obtain ⟨u, m, d⟩ := mem_iUnion₂.1 (cover (abs_le.1 l))
      exact ⟨u, .inr m, fun _ => (Metric.mem_ball'.1 d).le⟩
    · exact ⟨1, by simp [l]⟩
  choose ν mem near using this
  let pt i := Classical.epsilon (· ∈ U i)
  let c z := if h : ∃ i, z ∈ U i then pt h.choose else ν z
  have e {i z} (m : z ∈ U i) : c z = pt i := by
    have h : ∃ i, z ∈ U i := ⟨i, m⟩
    exact (dite_eq_left h).trans (congrArg pt (by_contra fun n => disjoint_left.1 (fine.disjoint n) h.choose_spec m))
  have sub : Z.pos ⁻¹' Icc (-(b : ℝ)) b ⊆ Z.pos ⁻¹' Icc (0 - (b + 1)) (0 + (b + 1)) := preimage_mono (Icc_subset_Icc (by linarith) (by linarith))
  refine ⟨c, .of_isFine ⟨((finite_range pt).union (fin.insert 1)).subset (range_subset_iff.2 fun z => ?_), ae.mono fun z ⟨i, m⟩ => ?_⟩
    (fine.mono sub ?_) fun i _ a _ b => (e a).trans (e b).symm, fun z l => ?_⟩
  · simp only [c]; split_ifs; exacts [.inl ⟨_, rfl⟩, .inr (mem z)]
  · exact ((fine.isOpen i).eventually_mem m).mono fun _ a => (e a).trans (e m).symm
  · rw [inv_pow, div_inv_eq_mul]; norm_cast
    calc _ ≤ 2 ^ C * 2 ^ b * 2 ^ y := by gcongr; exacts [Nat.lt_two_pow_self.le, Nat.lt_two_pow_self]
      _ = _ := by ring
  · by_cases h : ∃ i, z ∈ U i
    · obtain ⟨i, m⟩ := h
      rw [e m, dist_comm]; exact small i z m _ (Classical.epsilon_spec (p := (· ∈ U i)) ⟨z, m⟩) (sub (abs_le.1 l))
    · simp only [c, dite_eq_right h]; exact near z l

end FiniteCoverTheory.Cost
