import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors

namespace Grand.Label
open Limit Filter Topology
variable {P X : Type} [Divisors P] [PseudoMetricSpace X] {ι : Type*} (g : P → X) (S : Set P)

def LipschitzBound (w : P → ℝ) (C : ℝ) : Prop := ∀ p ∈ S, |w p| ≤ C ∧ ∀ q ∈ S, |w p - w q| ≤ C * dist (g p) (g q)

def Lip (w : P → ℝ) : Prop := ∃ C, LipschitzBound g S w C

def TrivialLE (v : P → ℝ) (C : ℝ) : Prop :=
  ∀ a ∈ S, ∀ δ > 0, ∃ U ∈ units P, SizeLE U C ∧ ∀ p ∈ S, dist (g p) (g a) ≤ δ → |v p - U p| ≤ C * δ * majorant p

def Trivial (v : P → ℝ) : Prop := ∃ C, TrivialLE g S v C

variable {g S} {S' : Set P} {v v' w w' : P → ℝ} {B C C' : ℝ}

omit [Divisors P] in
theorem Lip.mono (h : Lip g S w) (s : S' ⊆ S) : Lip g S' w := h.imp fun _ h p hp => ⟨(h p (s hp)).1, fun q hq => (h p (s hp)).2 q (s hq)⟩

omit [Divisors P] in
theorem Lip.congr (h : Lip g S w) (e : ∀ p ∈ S, w p = w' p) : Lip g S w' :=
  h.imp fun _ h p hp => e p hp ▸ ⟨(h p hp).1, fun q hq => e q hq ▸ (h p hp).2 q hq⟩

omit [Divisors P] in
theorem Lip.const (c : ℝ) : Lip g S fun _ => c := ⟨|c|, fun _ _ => ⟨le_rfl, fun _ _ => by rw [sub_self, abs_zero]; positivity⟩⟩

omit [Divisors P] in
theorem Lip.neg (h : Lip g S w) : Lip g S fun p => -w p := by simpa only [Lip, LipschitzBound, ← neg_sub', abs_neg] using h

omit [Divisors P] in
theorem Lip.inv (h : Lip g S w) (hB : 0 < B) (l : ∀ p ∈ S, B ≤ w p) : Lip g S fun p => (w p)⁻¹ := by
  obtain ⟨C, h⟩ := h
  refine ⟨max B⁻¹ (C / (B * B)), fun p hp => ?_⟩
  have a := hB.trans_le (l p hp)
  refine ⟨le_max_of_le_left (by rw [abs_inv, abs_of_pos a]; exact inv_anti₀ hB (l p hp)), fun q hq => ?_⟩
  have b := hB.trans_le (l q hq)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  rw [inv_sub_inv a.ne' b.ne', abs_div, abs_of_pos (mul_pos a b), abs_sub_comm, div_mul_eq_mul_div]
  exact div_le_div₀ ((abs_nonneg _).trans ((h p hp).2 q hq)) ((h p hp).2 q hq) (by positivity) (mul_le_mul (l p hp) (l q hq) hB.le a.le)

namespace TrivialLE

theorem abs_le (h : TrivialLE g S v C) {p : P} (hp : p ∈ S) : |v p| ≤ 2 * C * majorant p := by
  obtain ⟨U, -, a, b⟩ := h p hp 1 one_pos
  linarith [abs_sub_abs_le_abs_sub (v p) (U p), a.abs_le p, b p hp (by simp)]

theorem of_unit (h : v ∈ units P) (s : SizeLE v C) : TrivialLE g S v C := fun _ _ δ hδ =>
  ⟨v, h, s, fun p _ _ => by rw [sub_self, abs_zero]; exact mul_nonneg (mul_nonneg s.nonneg hδ.le) (majorant_pos p).le⟩

protected theorem add (h : TrivialLE g S v C) (h' : TrivialLE g S v' C') : TrivialLE g S (fun p => v p + v' p) (C + C') := fun a ha δ hδ => by
  obtain ⟨U, u, s, l⟩ := h a ha δ hδ
  obtain ⟨U', u', s', l'⟩ := h' a ha δ hδ
  refine ⟨U + U', add_mem u u', s.add s', fun p hp d => ?_⟩
  rw [Pi.add_apply, add_sub_add_comm]; linarith [abs_add_le (v p - U p) (v' p - U' p), l p hp d, l' p hp d]

protected theorem sum {v : ι → P → ℝ} {C : ι → ℝ} (h : ∀ i, TrivialLE g S (v i) (C i)) (s : Finset ι) :
    TrivialLE g S (fun p => ∑ i ∈ s, v i p) (∑ i ∈ s, C i) := by
  induction s using Finset.cons_induction with
  | empty => exact .of_unit (zero_mem _) (.zero le_rfl)
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

protected theorem mul (h : TrivialLE g S v C) (hw : LipschitzBound g S w B) : TrivialLE g S (fun p => w p * v p) (2 * B * C) := fun a ha δ hδ => by
  obtain ⟨U, u, s, l⟩ := h a ha δ hδ
  have b := (abs_nonneg _).trans (hw a ha).1
  refine ⟨w a • U, Submodule.smul_mem _ _ u, (s.mul_left (w a)).mono (mul_le_mul_of_nonneg_right ((hw a ha).1.trans (by linarith)) s.nonneg), fun p hp d => ?_⟩
  rw [show w p * v p - (w a • U) p = w p * (v p - U p) + (w p - w a) * U p by simp only [Pi.smul_apply, smul_eq_mul]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul (hw p hp).1 (l p hp d) (abs_nonneg _) b,
    mul_le_mul (((hw p hp).2 a ha).trans (mul_le_mul_of_nonneg_left d b)) (s.abs_le p) (abs_nonneg _) (mul_nonneg b hδ.le)]

end TrivialLE

namespace Trivial

theorem mono (h : Trivial g S v) (s : S' ⊆ S) : Trivial g S' v :=
  h.imp fun _ h a ha δ hδ => (h a (s ha) δ hδ).imp fun _ h => ⟨h.1, h.2.1, fun p hp => h.2.2 p (s hp)⟩

protected theorem congr (h : Trivial g S v) (e : ∀ p ∈ S, v p = v' p) : Trivial g S v' :=
  h.imp fun _ h a ha δ hδ => (h a ha δ hδ).imp fun _ h => ⟨h.1, h.2.1, fun p hp => e p hp ▸ h.2.2 p hp⟩

theorem of_unit (h : v ∈ units P) : Trivial g S v := (IsConvex.of_unit h).exists_size.imp fun _ => TrivialLE.of_unit h

theorem of_zero (h : ∀ p ∈ S, v p = 0) : Trivial g S v := (of_unit (zero_mem _)).congr fun p hp => (h p hp).symm

protected theorem add (h : Trivial g S v) (h' : Trivial g S v') : Trivial g S fun p => v p + v' p := let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; ⟨_, h.add h'⟩

protected theorem mul (h : Trivial g S v) (hw : Lip g S w) : Trivial g S fun p => w p * v p := let ⟨_, h⟩ := h; let ⟨_, hw⟩ := hw; ⟨_, h.mul hw⟩

protected theorem neg (h : Trivial g S v) : Trivial g S fun p => -v p := (h.mul (.const (-1))).congr fun _ _ => neg_one_mul _

protected theorem sub (h : Trivial g S v) (h' : Trivial g S v') : Trivial g S fun p => v p - v' p := h.add h'.neg

protected theorem sum {v : ι → P → ℝ} (h : ∀ i, Trivial g S (v i)) (s : Finset ι) : Trivial g S fun p => ∑ i ∈ s, v i p :=
  ⟨_, .sum (fun i => (h i).choose_spec) s⟩

theorem of_hasSum {f : ι → P → ℝ} {C : ι → ℝ} (h : ∀ i, TrivialLE g S (f i) (C i)) (hC : Summable C) (e : ∀ p ∈ S, HasSum (f · p) (v p)) : Trivial g S v := by
  refine ⟨∑' i, C i + 2, fun a ha δ hδ => ?_⟩
  obtain ⟨s, hs⟩ := ((tendsto_tsum_compl_atTop_zero C).eventually (gt_mem_nhds hδ)).exists
  obtain ⟨U, u, b, l⟩ := TrivialLE.sum h s a ha δ hδ
  have le := hC.sum_le_tsum s fun i _ => let ⟨_, _, b, _⟩ := h i a ha δ hδ; b.nonneg
  refine ⟨U, u, b.mono (by linarith), fun p hp d => ?_⟩
  have m := (majorant_pos p).le
  have : |v p - ∑ i ∈ s, f i p| ≤ 2 * (∑' i : {i // i ∉ s}, C i) * majorant p :=
    (s.hasSum_iff_compl.1 (e p hp)).norm_le_of_bounded (((hC.subtype _).hasSum.mul_left 2).mul_right _) fun i => (h i).abs_le hp
  linarith [abs_sub_le (v p) (∑ i ∈ s, f i p) (U p), l p hp d, mul_le_mul_of_nonneg_right hs.le m, mul_le_mul_of_nonneg_right le (mul_nonneg hδ.le m)]

end Trivial
end Grand.Label
