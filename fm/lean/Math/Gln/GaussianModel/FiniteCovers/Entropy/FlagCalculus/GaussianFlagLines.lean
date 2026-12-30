import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
namespace FiniteCoverTheory.Entropy.Rules
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives ProbabilityTheory MeasureTheory Function

variable {L : Lin} [World L] {u v w y z : L.SubspaceFlag} {a b : ℝ}

theorem mean_of_law {v} (h : y.law = gaussianReal 0 v) : y.mean = 0 := by simp [mean, h]

theorem sq_of_law (h : y.law = gaussianReal 0 a.toNNReal) (p : 0 ≤ a) : ‖y‖ ^ 2 = a := by
  rw [Flag.norm_sq, h]; nth_rw 2 [← Real.coe_toNNReal a p]
  rw [← variance_fun_id_gaussianReal (μ := 0), variance_eq_integral (by fun_prop)]; simp

theorem pair_of_joint (h : joint y z = y.law.prod z.law) : pair y z = y.mean * z.mean := by
  rw [Flag.pair, h]; exact integral_prod_mul (fun x : ℝ => x) fun x : ℝ => x

theorem law_add_of_joint (h : joint y z = y.law.prod z.law) (e : y.law = gaussianReal 0 a.toNNReal) (f : z.law = gaussianReal 0 b.toNNReal)
    (p : 0 ≤ a) (q : 0 ≤ b) : (y + z).law = gaussianReal 0 (a + b).toNNReal := by
  rw [law_add, h, e, f, Real.toNNReal_add p q]; exact gaussianReal_conv_gaussianReal.trans (by simp)

theorem law_smul (h : y.law = gaussianReal 0 a.toNNReal) (p : 0 ≤ b) : (b • y).law = gaussianReal 0 (b ^ 2 * a).toNNReal := by
  rw [Flag.smul_eq _ p, law_comp, h, gaussianReal_map_const_mul, mul_zero, Real.toNNReal_mul (sq_nonneg b), Real.toNNReal_of_nonneg (sq_nonneg b)]

theorem eq_of_le (p : ‖y‖ ^ 2 ≤ a) (q : ‖z‖ ^ 2 ≤ a) (h : a ≤ pair y z) : y = z := eq_of_le_pair (by linarith)

def line (u v : L.SubspaceFlag) (t : ℝ) : L.SubspaceFlag := if 0 ≤ t then t • u else (-t) • v

@[simp] theorem line_zero : line u v 0 = 0 := by simp [line]
@[simp] theorem line_one : line u v 1 = u := by simp [line]
@[simp] theorem line_neg_one : line u v (-1) = v := by norm_num [line]

theorem aut_line (τ : Aut L) (t) : τ • line u v t = line (τ • u) (τ • v) t := by unfold line; split <;> apply aut_smul

theorem line_in {P : Class L} (p : u.In (P ·)) (q : v.In (P ·)) (t) : (line u v t).In (P ·) := by
  unfold line; split; exacts [p.smul (isLat_class P) _, q.smul (isLat_class P) _]

theorem law_line (p : u.law = gaussianReal 0 a.toNNReal) (q : v.law = gaussianReal 0 a.toNNReal) (t) :
    (line u v t).law = gaussianReal 0 (t ^ 2 * a).toNNReal := by
  unfold line; split; exacts [law_smul p ‹_›, neg_sq t ▸ law_smul q (by linarith)]

structure Along (u v y : L.SubspaceFlag) : Prop where
  opposite : u + v = 0
  eq : pair y v = -pair y u

theorem Along.pair_line (h : Along u v y) (t) : pair y (line u v t) = t * pair y u := by
  unfold line; split <;> rw [pair_smul_right _ _ (by linarith)]; simp [h.eq]

theorem along_left (o : u + v = 0) : Along u v u := ⟨o, by simp [pair_opposite o]⟩
theorem along_right (o : u + v = 0) : Along u v v := ⟨o, by simp [Flag.pair_comm v u, pair_opposite o, norm_opposite o]⟩

theorem along_line (o : u + v = 0) (t) : Along u v (line u v t) := ⟨o, by
  simp [Flag.pair_comm (line u v t), (along_left o).pair_line, (along_right o).pair_line, Flag.pair_comm v u, pair_opposite o]⟩

theorem pair_line_line (o : u + v = 0) (s t) : pair (line u v s) (line u v t) = s * t * ‖u‖ ^ 2 := by
  rw [(along_line o s).pair_line, Flag.pair_comm, (along_left o).pair_line, Flag.pair_self]; ring

theorem line_linear (o : u + v = 0) : Flag.Additive (line u v) ∧ ∀ s ≥ (0 : ℝ), ∀ t, line u v (s * t) = s • line u v t :=
  linear_of_pair (‖u‖ ^ 2 • LinearMap.mul ℝ ℝ) fun s t => by simp [pair_line_line o, mul_comm]

namespace Along
variable (h : Along u v y) (k : Along u v z)
include h

theorem smul (c : ℝ) : Along u v (c • y) := ⟨h.1, by rw [← smul_max]; simp [pair_smul_left _ _ (le_max_right c 0), h.eq]⟩

include k

theorem add_aux : Along u v (y + z) ∧ pair (y + z) u = pair y u + pair z u := by
  refine ⟨⟨h.1, ?_⟩, ?_⟩ <;> linarith [h.2, k.2, le_pair_add_left y z u, le_pair_add_left y z v, pair_add_pair_nonpos h.1 (y + z),
    Flag.pair_comm u (y + z), Flag.pair_comm v (y + z)]

theorem add : Along u v (y + z) := (h.add_aux k).1

theorem pair_add (t) : pair (y + z) (line u v t) = pair y (line u v t) + pair z (line u v t) := by
  rw [h.pair_line, k.pair_line, (h.add k).pair_line, (h.add_aux k).2, mul_add]

omit k in
theorem cancel (t) : y + line u v t + line u v (-t) = y := by
  refine eq_of_le ?_ le_rfl ?_
  · rw [Flag.norm_add_sq, Flag.norm_add_sq, h.pair_add (along_line h.1 t)]
    simp only [← Flag.pair_self (line u v _), pair_line_line h.1, h.pair_line]; linarith
  · grw [← le_pair_add_left, pair_add_self, Flag.pair_comm _ y, h.pair_line, h.pair_line]; linarith

theorem pair_add_line (t) : pair y (z + line u v t) = pair y z + pair y (line u v t) := by
  have := le_pair_add_right y (z + line u v t) (line u v (-t))
  rw [k.cancel] at this; linarith [le_pair_add_right y z (line u v t), h.pair_line t, h.pair_line (-t)]

theorem pair_shift (s t) : pair (y + line u v s) (z + line u v t) = pair y z + t * pair y u + s * pair z u + s * t * ‖u‖ ^ 2 := by
  rw [(h.add (along_line h.1 s)).pair_add_line k, h.pair_add (along_line h.1 s), Flag.pair_comm _ z, k.pair_add_line h, h.pair_line, k.pair_line,
    pair_line_line h.1, Flag.pair_comm z y]; ring

theorem d2_shift (t) : d2 (y + line u v t) (z + line u v t) = d2 y z := by
  simp only [d2_eq, ← Flag.pair_self, h.pair_shift h, h.pair_shift k, k.pair_shift k]; ring_nf

theorem add_shift (s t) : y + line u v s + (z + line u v t) = y + z + line u v (s + t) := by
  apply eq_of_le_pair
  grw [← le_pair_add_left, Flag.norm_add_sq]
  have a := pair_add_self y z; have b := pair_add_self z y; have c := Flag.norm_add_sq y z
  rw [Flag.pair_comm] at a b; rw [add_comm z y, Flag.pair_comm z y] at b
  simp only [← Flag.pair_self, h.pair_shift h, h.pair_shift k, k.pair_shift k, h.pair_shift (h.add k), k.pair_shift (h.add k),
    (h.add k).pair_shift (h.add k), (h.add_aux k).2] at a b c ⊢
  linarith

theorem assoc : y + (z + v) = y + z + v := by simpa using h.add_shift k 0 (-1)

end Along

theorem exists_sum {ι : Type*} {f : ι → ℝ → L.SubspaceFlag} {τ : Aut L} {U : ι → Set Site} {n : ι → ℝ} (d : Pairwise (Disjoint on U))
    (o : ∀ i t, (τ • f i t).In (On (U i) ·)) (p : ∀ i, 0 ≤ n i) (law : ∀ i t, (f i t).law = gaussianReal 0 (t ^ 2 * n i).toNNReal)
    (add : ∀ i, Flag.Additive (f i)) (smul : ∀ i, ∀ s ≥ (0 : ℝ), ∀ t, f i (s * t) = s • f i t) (s : Finset ι) :
    ∃ q : (ι → ℝ) → L.SubspaceFlag, (∀ c, (τ • q c).In (On (⋃ i ∈ s, U i) ·)) ∧ (∀ c, (q c).law = gaussianReal 0 (∑ i ∈ s, c i ^ 2 * n i).toNNReal) ∧
      Flag.Additive q ∧ (∀ c, ∀ t ≥ (0 : ℝ), q (t • c) = t • q c) ∧ (∀ c w, ∑ i ∈ s, pair (f i (c i)) w ≤ pair (q c) w) ∧
      ∀ P : Class L, P.Closed → (∀ i t, (f i t).In (P ·)) → ∀ c, (q c).In (P ·) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun _ => 0, fun _ => by rw [aut_zero]; exact (isLat_class _).zero, fun _ => law_eq _ fun t => ?_, fun _ _ => by simp, by simp, by simp,
      fun P _ _ _ => (isLat_class P).zero⟩
    by_cases h : t ≤ 0 <;> simp [Flag.zero_apply, Measure.real, h]
  | insert j s m h =>
    obtain ⟨q, O, Law, Add, Smul, Le, In⟩ := h
    have F := factors_on (L := L) (S := U j) (T := ⋃ i ∈ s, U i) (by simpa using fun i h => d (by grind))
    refine ⟨fun c => f j (c j) + q c, fun c => ?_, fun c => ?_, fun c c' => smul_left_cancel τ ?_, fun c t h => ?_, fun c w => ?_,
      fun P h k c => (k _ _).add (In P h k c) (isLat_class P) (h _)⟩
    · rw [aut_add, Finset.set_biUnion_insert]
      exact .add (fun t => On.mono (o j _ t) Set.subset_union_left) (fun t => On.mono (O c t) Set.subset_union_right) (isLat_class _) (On.closed _ _)
    · rw [Finset.sum_insert m]
      exact law_add_of_joint (by simpa using F.joint_eq (o j (c j)) (O c)) (law ..) (Law c) (mul_nonneg (sq_nonneg _) (p _))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (p _))
    · simp only [Pi.add_apply, add j _ _, Add c c', aut_add]; exact (F.add_add_add_comm (o _ _) (O _) (o _ _) (O _)).symm
    · simp [smul j t h, Smul c t h, Flag.smul_add _ _ h]
    · grw [Finset.sum_insert m, Le, le_pair_add_left]

end FiniteCoverTheory.Entropy.Rules
