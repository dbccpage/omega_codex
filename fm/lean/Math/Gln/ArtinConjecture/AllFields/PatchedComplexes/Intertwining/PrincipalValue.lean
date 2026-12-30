import Mathlib
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Topology
namespace ArtinAllFields.Cx.IntertwiningIntegral₃
open Filter
variable {F R ι : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] [CommRing R] {X ε : ℝ} {s : Finset F} {h k : F → R} {r r' : R}
  {x y z a b : F}

theorem add_le (h : ‖x‖ ≤ ε) (k : ‖y‖ ≤ ε) : ‖x + y‖ ≤ ε := (IsUltrametricDist.norm_add_le_max x y).trans (max_le h k)
theorem le_iff (h : ‖x - y‖ ≤ ε) : ‖x‖ ≤ ε ↔ ‖y‖ ≤ ε :=
  ⟨fun k => sub_add_cancel y x ▸ add_le ((norm_sub_rev y x).trans_le h) k, fun k => by simpa using add_le h k⟩
theorem tr (h : ‖x - y‖ ≤ ε) (k : ‖y - z‖ ≤ ε) : ‖x - z‖ ≤ ε := by simpa using add_le h k
theorem sy (h : ‖x - y‖ ≤ ε) : ‖y - x‖ ≤ ε := by rwa [norm_sub_rev]

structure Net (X ε : ℝ) (s : Finset F) : Prop where
  le : ∀ a ∈ s, ‖a‖ ≤ X
  ex : ∀ x, ‖x‖ ≤ X → ∃ a ∈ s, ‖x - a‖ ≤ ε
  eq : ∀ a ∈ s, ∀ b ∈ s, ‖a - b‖ ≤ ε → a = b

variable (F X) in
theorem exists_net (e : 0 < ε) : ∃ s : Finset F, Net X ε s := by
  obtain ⟨t, le, fin, cov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : F) X) e
  obtain ⟨s, sub, bij⟩ := t.exists_subset_bijOn fun a => {x | ‖x - a‖ ≤ ε}
  lift s to Finset F using fin.subset sub
  refine ⟨s, fun a m => by simpa using le (sub m), fun x m => ?_, fun a ha b hb l => bij.injOn ha hb (Set.ext fun x => ⟨(tr · l), (tr · (sy l))⟩)⟩
  obtain ⟨a, ha, l⟩ := Set.mem_iUnion₂.1 (cov (mem_closedBall_zero_iff.2 m))
  obtain ⟨b, hb, e⟩ := bij.surjOn ⟨a, ha, rfl⟩
  exact ⟨b, hb, e.ge (mem_ball_iff_norm.1 l).le⟩

def Int (X : ℝ) (h : F → R) (r : R) : Prop := ∀ᶠ ε in 𝓝[>] 0, ∀ s, Net X ε s → ∑ a ∈ s, h a = r

def Unif (h : F → R) : Prop := ∀ᶠ ε in 𝓝[>] 0, ∀ x y, ‖x - y‖ ≤ ε → h x = h y

namespace Int
theorem unique (a : Int X h r) (b : Int X h r') : r = r' := by
  obtain ⟨ε, ⟨a, b⟩, e⟩ := ((a.and b).and self_mem_nhdsWithin).exists
  obtain ⟨s, n⟩ := exists_net F X e
  rw [← a s n, b s n]
theorem congr (a : Int X h r) (e : ∀ x, ‖x‖ ≤ X → k x = h x) : Int X k r :=
  a.mono fun _ a s n => (s.sum_congr rfl fun x m => e x (n.le x m)).trans (a s n)
theorem mul (a : Int X h r) (c) : Int X (c * h ·) (c * r) := a.mono fun _ a s n => by rw [← s.mul_sum, a s n]
theorem sum {t : Finset ι} {h : ι → F → R} {r : ι → R} (a : ∀ i ∈ t, Int X (h i) (r i)) : Int X (∑ i ∈ t, h i ·) (∑ i ∈ t, r i) :=
  (t.eventually_all.2 a).mono fun _ a s n => Finset.sum_comm.trans (t.sum_congr rfl fun i m => a i m s n)

theorem aff (i : Int (‖a‖ * X) h r) (a0 : a ≠ 0) (hb : ‖b‖ ≤ ‖a‖ * X) : Int X (fun x => h (b + a * x)) r := by
  have pos := norm_pos_iff.2 a0
  let e := (Equiv.mulLeft₀ a a0).trans (Equiv.addLeft b)
  have e1 (x) : ‖e x‖ ≤ ‖a‖ * X ↔ ‖x‖ ≤ X := (le_iff (y := a * x) (by simpa [e])).trans (by simp [pos])
  have e2 (x y ε) : ‖e x - e y‖ ≤ ‖a‖ * ε ↔ ‖x - y‖ ≤ ε := by simp [e, ← mul_sub, pos]
  have t : Tendsto (‖a‖ * ·) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul pos (tendsto_id (x := 𝓝[>] 0))
  refine (t.eventually i).mono fun ε i s n => (s.sum_map e.toEmbedding h).symm.trans (i _ ⟨?_, e.surjective.forall.2 fun x m => ?_, ?_⟩)
  · exact Finset.forall_mem_map.2 fun x m => (e1 x).2 (n.le x m)
  · obtain ⟨y, m, l⟩ := n.ex x ((e1 x).1 m)
    exact ⟨_, Finset.mem_map_of_mem _ m, (e2 ..).2 l⟩
  · exact Finset.forall_mem_map.2 fun x m => Finset.forall_mem_map.2 fun y k l => congrArg e (n.eq x m y k ((e2 ..).1 l))

theorem shift (i : Int X h r) (hb : ‖b‖ ≤ X) : Int X (fun x => h (x - b)) r := by
  simpa [neg_add_eq_sub] using aff (a := 1) (b := -b) (X := X) (h := h) (r := r) (by simpa) one_ne_zero (by simpa)
end Int

variable (F R) in
structure Deep (n : ℕ) : Prop where
  norm : ‖(n : F)‖ = 1
  zero : (n : R) = 0
  root : ∃ ζ : F, IsPrimitiveRoot ζ n

def IsPrincipalValue (h : F → R) (r : R) : Prop := ∀ᶠ X in atTop, Int X h r
def pv (h : F → R) : R := Classical.epsilon (IsPrincipalValue h)

theorem IsPrincipalValue.eq (a : IsPrincipalValue h r) : pv h = r := let ⟨_, a, b⟩ := (a.and (Classical.epsilon_spec (p := IsPrincipalValue h) ⟨r, a⟩)).exists; b.unique a
theorem IsPrincipalValue.mul (a : IsPrincipalValue h r) (c) : IsPrincipalValue (c * h ·) (c * r) := a.mono fun _ a => a.mul c
theorem IsPrincipalValue.sum (t : Finset ι) {h : ι → F → R} {r : ι → R} (a : ∀ i, IsPrincipalValue (h i) (r i)) : IsPrincipalValue (∑ i ∈ t, h i ·) (∑ i ∈ t, r i) :=
  (t.eventually_all.2 fun i _ => a i).mono fun _ => .sum
theorem IsPrincipalValue.add (a : IsPrincipalValue h r) (b : IsPrincipalValue k r') : IsPrincipalValue (fun x => h x + k x) (r + r') :=
  (a.and b).mono fun _ a => (a.1.and a.2).mono fun _ a s n => by rw [s.sum_add_distrib, a.1 s n, a.2 s n]
theorem IsPrincipalValue.aff (i : IsPrincipalValue h r) (a0 : a ≠ 0) (b) : IsPrincipalValue (fun x => h (b + a * x)) r :=
  ((tendsto_id.const_mul_atTop (norm_pos_iff.2 a0)).eventually (i.and (eventually_ge_atTop ‖b‖))).mono fun _ i => i.1.aff a0 i.2

namespace Deep
variable {n : ℕ} (D : Deep F R n)
include D
theorem ne : n ≠ 0 := fun e => by simpa [e] using D.norm
theorem one (h : z ^ n = 1) : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) D.ne).1 (by rw [← norm_pow, h, norm_one])
theorem ne_zero (h : z ^ n = 1) : z ≠ 0 := fun e => by simpa [e] using D.one h
theorem eq_one (h : z ^ n = 1) (l : ‖z - 1‖ < 1) : z = 1 := by_contra fun ne => by
  have b (k : ℕ) : ‖z ^ k - 1‖ ≤ ‖z - 1‖ := by
    induction k with
    | zero => simp
    | succ k ih => exact tr (by simp [pow_succ, ← mul_sub_one, D.one h]) ih
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .range n) (norm_nonneg _) fun k _ => b k
  simp [geom_sum_eq ne, h, D.norm, l.not_ge] at this

theorem int_inv (pos : 0 < X) (u : Unif h) (inv : ∀ z x, z ^ n = 1 → h (z * x) = h x) : Int X h (h 0) := by
  filter_upwards [u, self_mem_nhdsWithin] with ε u (e : 0 < ε) s N
  obtain ⟨o, mo, ho⟩ := N.ex 0 (by simpa using pos.le)
  have sm {z x y : F} (h : z ^ n = 1) (l : ‖x - y‖ ≤ ε) : ‖z * x - z * y‖ ≤ ε := by simpa [← mul_sub, D.one h]
  let E : Setoid F := ⟨fun b a => ∃ z, z ^ n = 1 ∧ ‖z * a - b‖ ≤ ε, fun _ => ⟨1, by simpa using e.le⟩,
    fun ⟨z, h, l⟩ => ⟨z⁻¹, by simpa, by simpa [D.ne_zero h] using sm (z := z⁻¹) (by simpa) (sy l)⟩,
    fun ⟨z, h, l⟩ ⟨w, k, m⟩ => ⟨z * w, by simp [mul_pow, h, k], by rw [mul_assoc]; exact tr (sm h m) l⟩⟩
  rw [← s.add_sum_erase h mo, u _ _ ho, Finset.sum_cancels_of_partition_cancels E fun a m => ?_, add_zero]
  obtain ⟨ne, m⟩ := Finset.mem_erase.1 m
  have big : ε < ‖a‖ := not_le.1 fun l => ne (N.eq a m o mo (tr (by simpa) ho))
  choose f hf hl using fun (z : F) (h : z ^ n = 1) => N.ex (z * a) (by simpa [D.one h] using N.le a m)
  have mem {z : F} := Polynomial.mem_nthRootsFinset (x := z) D.ne.bot_lt 1
  obtain ⟨ζ, hζ⟩ := D.root
  rw [Finset.sum_eq_card_nsmul (b := h a) fun b m => let ⟨z, h, l⟩ := (Finset.mem_filter.1 m).2; (u _ _ l).symm.trans (inv z a h),
    ← Finset.card_bij fun z m => f z (mem.1 m), hζ.card_nthRootsFinset, nsmul_eq_mul, D.zero, zero_mul]
  · refine fun z m => Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun e => big.not_ge ?_, hf ..⟩, z, mem.1 m, hl ..⟩
    simpa [D.one (mem.1 m)] using tr (x := z * a) (y := o) (ε := ε) (e ▸ hl z (mem.1 m)) (sy ho)
  · intro z m w k eq
    have := tr (eq ▸ hl z (mem.1 m)) (sy (hl w (mem.1 k)))
    rw [← sub_mul, norm_mul] at this
    refine eq_of_div_eq_one (D.eq_one (by simp [div_pow, mem.1 m, mem.1 k]) ?_)
    rw [div_sub_one (D.ne_zero (mem.1 k)), norm_div, D.one (mem.1 k), div_one]
    nlinarith
  · intro b m
    obtain ⟨m, z, h, l⟩ := Finset.mem_filter.1 m
    exact ⟨z, mem.2 h, N.eq _ (hf ..) b (Finset.mem_of_mem_erase m) (tr (sy (hl z h)) l)⟩

theorem int_ball (pos : 0 < X) (e : 0 < ε) : Int X (fun x : F => if ‖x‖ ≤ ε then r else 0) r := by
  simpa [e.le] using D.int_inv (h := fun x : F => if ‖x‖ ≤ ε then r else 0) pos
    (mem_of_superset (Ioc_mem_nhdsGT e) fun _ m x y l => by simp only [le_iff (l.trans m.2)]) fun z x h => by simp [D.one h]

theorem exists_sum (pos : 0 < X) (u : Unif h) : ∃ s : Finset F, ∀ k : F → R, (∀ x y, (∀ z, h (x - z) = h (y - z)) → k x = k y) →
    ∀ Y ≥ X, Int Y (fun x => if ‖x‖ ≤ X then k x else 0) (∑ a ∈ s, k a) := by
  obtain ⟨ε, u, e, le⟩ := (u.and (Ioc_mem_nhdsGT pos)).exists
  obtain ⟨s, N⟩ := exists_net F X e
  refine ⟨s, fun k hk Y l => (Int.sum fun a m => (D.int_ball (pos.trans_le l) e).shift ((N.le a m).trans l)).congr fun x _ => ?_⟩
  split_ifs with m
  · obtain ⟨a, m, l⟩ := N.ex x m
    rw [Finset.sum_eq_single_of_mem a m fun b k ne => if_neg fun c => ne (N.eq b k a m (tr (sy c) l)), if_pos l]
    exact hk _ _ fun z => u _ _ (by simpa)
  · exact (Finset.sum_eq_zero fun a k => if_neg fun c => m ((le_iff (c.trans le)).2 (N.le a k))).symm

variable {β : Fˣ →* R} {c : R} (hβ : ∀ z : Fˣ, (z : F) ^ n = 1 → β z = 1) (u : Unif h) (far : ∀ᶠ X in atTop, ∀ y : Fˣ, X < ‖(y : F)‖ → h y = β y * c)
include hβ u far

theorem hasPrincipalValue : IsPrincipalValue h (pv h) := by
  obtain ⟨X, far, pos⟩ := (far.and (eventually_gt_atTop 0)).exists
  obtain ⟨s, hs⟩ := D.exists_sum pos u
  have a : IsPrincipalValue _ _ := eventually_atTop.2 ⟨X, hs h fun x y e => by simpa using e 0⟩
  have b : IsPrincipalValue (fun x => if ‖x‖ ≤ X then 0 else h x) _ := (eventually_gt_atTop 0).mono fun Y l => D.int_inv l
    ((u.and (Ioc_mem_nhdsGT pos)).mono fun ε m x y l => by simp only [le_iff (l.trans m.2.2), m.1 x y l]) fun z x e => by
      simp only [norm_mul, D.one e, one_mul]
      split_ifs with l; rfl
      obtain ⟨x, rfl⟩ := (norm_pos_iff.1 (pos.trans (not_le.1 l))).isUnit
      obtain ⟨z, rfl⟩ := (D.ne_zero e).isUnit
      rw [← Units.val_mul, far x (not_le.1 l), far _ (by simpa [D.one e] using l), map_mul, hβ z e, one_mul]
  have := a.add b
  simp only [ite_add_ite, add_zero, zero_add, ite_self] at this
  rwa [this.eq]

theorem invol (tame : ∀ z : Fˣ, ‖(z : F) + 1‖ < 1 → β z = 1) {H : F → F → R} (h0 : ∀ x, H x 0 = c)
    (h1 : ∀ x (y : Fˣ), H x y = β y * h (x - (y : F)⁻¹)) (uH : ∀ x, Unif (H x)) (pH : ∀ x, IsPrincipalValue (H x) (pv (H x))) : IsPrincipalValue (fun x => pv (H x)) c := by
  filter_upwards [far, eventually_gt_atTop 0] with X far pos
  obtain ⟨s, hs⟩ := D.exists_sum pos u
  replace hs (φ : (F → R) → R) : Int X (fun x => φ (H x)) (∑ a ∈ s, φ (H a)) :=
    (hs (fun x => φ (H x)) (fun x x' e => congrArg φ (funext fun y => by
      obtain rfl | ⟨y, rfl⟩ := GroupWithZero.eq_zero_or_unit y <;> simp only [h0, h1, e])) X le_rfl).congr fun x l => (if_pos l).symm
  have small (y : F) (l : X * ‖y‖ < 1) : ∑ a ∈ s, H a y = c := (hs (· y)).unique <| (D.int_ball pos pos).congr fun x m => by
    rw [if_pos m]
    obtain rfl | ⟨y, rfl⟩ := GroupWithZero.eq_zero_or_unit y; exact h0 x
    have y0 := norm_pos_iff.2 y.ne_zero
    have lt : X < ‖x - (y : F)⁻¹‖ := by rwa [← not_le, le_iff (y := -(y : F)⁻¹) (by simpa), not_le, norm_neg, norm_inv, ← one_div, lt_div_iff₀ y0]
    obtain ⟨w, e⟩ := (norm_pos_iff.1 (pos.trans lt)).isUnit
    rw [h1, ← e, far w (e ▸ lt), ← mul_assoc, ← map_mul, tame _ (by simp [e, mul_sub]; nlinarith), one_mul]
  convert hs pv
  rw [← (IsPrincipalValue.sum s pH).eq, ← small 0 (by simp)]
  refine (IsPrincipalValue.eq ((eventually_gt_atTop 0).mono fun Y l => D.int_inv (h := (∑ a ∈ s, H a ·)) l
    ((s.eventually_all.2 fun a _ => uH a).mono fun _ u x y l => s.sum_congr rfl fun a m => u a m x y l) fun z y e => ?_)).symm
  by_cases l : X * ‖y‖ < 1
  · exact (small _ (by simpa [D.one e])).trans (small y l).symm
  obtain rfl | ⟨y, rfl⟩ := GroupWithZero.eq_zero_or_unit y; simp
  obtain ⟨z, rfl⟩ := (D.ne_zero e).isUnit
  replace l := (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 y.ne_zero)).2 (not_lt.1 l)
  refine (hs (· (z * y : Fˣ))).unique (((hs (· y)).shift (b := (z * y : F)⁻¹ - (y : F)⁻¹) (tr (y := 0) (by simpa [D.one e]) (by simpa))).congr fun x _ => ?_)
  rw [h1, h1, map_mul, hβ z e, one_mul, sub_sub, sub_add_cancel, Units.val_mul]

end ArtinAllFields.Cx.IntertwiningIntegral₃.Deep
