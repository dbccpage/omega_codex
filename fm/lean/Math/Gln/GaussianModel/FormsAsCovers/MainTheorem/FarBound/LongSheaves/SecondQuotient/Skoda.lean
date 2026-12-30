import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.Saturation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.FreeLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LocalSkoda

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open RamanujanBound Filter Topology Finset Transport Diagonal PartialClassEmbedding
open QuaternionForms (Gauge)
open Grand.Limit (Divisors IsConvex)
open Tests.Filtration (value_mem of_mem value_of)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped ENNReal NNReal

variable {P : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d) {A D D' L Q U : P → ℝ}

local notation "𝔽" => X.self.Fn

def scalars (D : P → ℝ) : Set 𝔽 := {s | ∃ z : Subring.center X.self.Ring, z.1 ∈ X.self.all.sec D ∧ X.self.fn z = s}

def axis (h : (convex P).Convex) (j : Fin (d + 1)) : Subring.center 𝔽 := ⟨_, fn_central ⟨_, Frame.value_central ((X.self.all.axes h).central j)⟩⟩

variable {X}

theorem axis_mem (h j) : (axis X h j).1 ∈ scalars X h.1 := ⟨⟨_, Frame.value_central ((X.self.all.axes h).central j)⟩, value_mem ((X.self.all.axes h).mem j), rfl⟩

theorem scalars_mul {s t} : s ∈ scalars X D → t ∈ scalars X D' → s * t ∈ scalars X (D + D') := by
  rintro ⟨s, a, rfl⟩ ⟨t, b, rfl⟩; exact ⟨s * t, X.self.all.mul a b, map_mul ..⟩

theorem scalars_central {s} : s ∈ scalars X D → s ∈ Subring.center 𝔽 | ⟨z, _, e⟩ => e ▸ fn_central z

theorem scalars_mem {s} (cv : IsConvex D) : s ∈ scalars X D → s ∈ secs X D | ⟨z, m, e⟩ => mem_secs_of_mem_self_secs cv ⟨z, m, e⟩

theorem wide_congr {s} (m : s ∈ X.self.wide.sec D) (e : D = D' := by module) : s ∈ X.self.wide.sec D' := e ▸ m

variable [NeZero d]

theorem skoda_first (h : (convex P).Convex) {s} (m : s ∈ X.self.wide.sec (d • h.1 + h.1)) :
    ∃ w : _ → X.self.flat.Fn, (∀ j, w j ∈ X.self.wide.sec (d • h.1)) ∧ ∑ j, termwise X (axis X h j) * w j = s := by
  let φ : Grand.AxesMap (X.self.all.axes h) (X.self.wide.axes h) := FormsAsCovers.Summit.Far.Line.termAxes ..
  let 𝔸 := X.self.all.axes h; let g := (convex P).polar h
  have strong (a : Deg h) i : ∃ n : ℕ, φ.ring (𝔸.x i) ^ n ∈ Ideal.span (⋃ m : ℤ, (X.self.wide.deg h (a + m • g) : Set _)) := (𝔸.strong a i).imp fun n m => by
    rw [← map_pow, ← Ideal.mem_comap]
    exact Ideal.span_le.2 (Set.iUnion_subset fun k x o => Ideal.mem_comap.2 (Ideal.subset_span (Set.mem_iUnion_of_mem k (φ.mem _ _ o)))) m
  let 𝔹 : Axes (X.self.wide.deg h) d := { h := g, x i := φ.ring (𝔸.x i), mem i := φ.mem _ _ (𝔸.mem i), central i := Line.term_commute (𝔸.mem i) (𝔸.central i), strong }
  have self : (X.self.wide.axes h).NoZero (.range (X.self.wide.axes h).x) := fun j => ⟨1, by simpa using Ideal.subset_span (Set.mem_range_self j)⟩
  have : Same _ _ := ⟨self, self⟩
  have : Same (X.self.wide.axes h) 𝔹 := ⟨FormsAsCovers.Summit.Far.Line.noZero_image φ (show 𝔸.NoZero (.range 𝔸.x) from fun j => ⟨1, by simpa using Ideal.subset_span (Set.mem_range_self j)⟩)
    (Set.forall_mem_range.2 fun i => Ideal.subset_span ⟨i, rfl⟩), fun i => ⟨d + 1, Transport.mem_span (A := X.self.wide.rich h) (𝔸' := X.self.wide.axes h) (X.self.wide.rich h).mem
      (Set.mem_of_eq_of_mem (sub_self _) (zero_mem (X.self.wide.rich h).nef)) (SetLike.pow_mem_graded _ (𝔹.mem i))⟩⟩
  have deg : X.self.wide.of (d • g + g) s ∈ X.self.wide.deg h (d • g + g) := of_mem ..
  obtain ⟨w, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Transport.mem_span (A := X.self.wide.rich h) (𝔸' := 𝔹) (X.self.wide.rich h).mem
    (Set.mem_of_eq_of_mem (show d • g + g - (d + 1) • g = 0 by module) (zero_mem (X.self.wide.rich h).nef)) deg)
  have value i : X.self.wide.value (𝔹.x i) = termwise X (axis X h i) := (congrArg (X.self.wide.value <| φ.ring ·) (Tests.Filtration.of_value (𝔸.mem i))).symm.trans
    ((congrArg _ ((PartialClassEmbedding.termMap X h).alg_of (value_mem (𝔸.mem i)))).trans (value_of (F := X.self.wide) (fn_mem (value_mem (𝔸.mem i)))))
  refine ⟨fun i => X.self.wide.value (DirectSum.decompose (X.self.wide.deg h) (w i) (d • g)).1, fun i => value_mem (DirectSum.decompose _ (w i) (d • g)).2, ?_⟩
  rw [← value_of (F := X.self.wide) (g := d • g + g) m, ← DirectSum.decompose_of_mem_same _ deg, ← e, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
    AddSubmonoidClass.coe_finsetSum, map_sum]
  exact sum_congr rfl fun i _ => by rw [DirectSum.coe_decompose_mul_add_of_right_mem _ (𝔹.mem i), ← (𝔹.central i _).eq, RingHom.map_mul, value]

theorem skoda_wide (h : (convex P).Convex) (cv : IsConvex Q) {s} (m : s ∈ X.self.wide.sec (Q + (2 * d + 1) • h.1)) :
    ∃ w : _ → X.self.flat.Fn, (∀ j, w j ∈ X.self.wide.sec (Q + (2 * d) • h.1)) ∧ ∑ j, termwise X (axis X h j) * w j = s := by
  obtain ⟨x, mem, sum⟩ := Wild.Base.exists_axes X.self h.2
  have key (n k : ℕ) (e : k + n = d + 1) {u s} (a : u ∈ X.self.wide.sec (k • h.1)) (b : s ∈ X.self.wide.sec (Q + (d + n) • h.1)) :
      ∃ w : _ → X.self.flat.Fn, (∀ j, w j ∈ X.self.wide.sec (Q + (2 * d) • h.1)) ∧ ∑ j, termwise X (axis X h j) * w j = u * s := by
    induction n generalizing k u s with
    | zero =>
      obtain ⟨w, m, rfl⟩ := skoda_first h (s := u) (by rwa [← succ_nsmul, ← e])
      exact ⟨(w · * s), fun j => wide_congr (X.self.wide.mul (m j) b), by simp only [sum_mul, mul_assoc]⟩
    | succ n ih =>
      obtain ⟨c, m, rfl⟩ := sum (isConvex_add₂ cv (isConvex_nsmul h.2 n)) (wide_congr b)
      choose w k e using fun i => ih (k + 1) (by omega) (wide_congr (X.self.wide.mul a (mem i))) (wide_congr (m i))
      exact ⟨(∑ i, w i ·), fun j => sum_mem fun i _ => k i j, by simp only [mul_sum]; rw [sum_comm]; simp only [e, mul_assoc]⟩
  simpa only [one_mul] using key (d + 1) 0 (zero_add _) (X.self.wide.one (zero_smul ℕ _).ge) (wide_congr m)

theorem skoda (h : (convex P).Convex) (cv : IsConvex Q) {s} (m : s ∈ secs X (Q + (2 * d + 1) • h.1)) :
    ∃ w : _ → 𝔽, (∀ j, w j ∈ secs X (Q + (2 * d) • h.1)) ∧ ∑ j, axis X h j * w j = s := by
  obtain ⟨⟨w, mem, sum⟩, U, r⟩ := And.intro (skoda_wide h cv (mem_sections_iff_termwise.1 m)) (Line.exists_retraction X)
  have adds (t : Finset (Fin (d + 1))) (f : _ → _) : ∀ᶠ r : _ → _ in U.toFilter, r (∑ i ∈ t, f i) = ∑ i ∈ t, r (f i) := by
    induction t using cons_induction with
    | empty => simpa using r.back 0
    | cons i t _ ih => filter_upwards [ih, r.add (f i) (∑ i ∈ t, f i)] with _ x y; rw [sum_cons, sum_cons, y, x]
  obtain ⟨r, total, back, each⟩ := ((adds univ fun j => termwise X (axis X h j) * w j).and ((r.back s).and (eventually_all.2 fun j =>
    (r.mem (mem j)).and ((r.back (axis X h j)).and (r.mul (termwise X (axis X h j)) (w j)))))).exists
  exact ⟨(r <| w ·), (each · |>.1), by rw [← back, ← sum, total]; exact sum_congr rfl fun j _ => by rw [(each j).2.2, (each j).2.1]⟩

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) (ρ : X.self.Fn →+* Module.End R V) (W : (P → ℝ) → Submodule R V)

theorem exists_effective {A : P → ℝ} (cv : IsConvex A) : ∃ B, IsConvex B ∧ 0 ≤ A + B := let ⟨M, k⟩ := Divisors.exists_le cv
  ⟨_, Pairing.convex_majorant ⌈M⌉₊, fun p => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le ((k p).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil M) (Divisors.majorant_pos p).le)))⟩

structure IsSpanned : Prop where
  keeps {D A D' : P → ℝ} {s} : s ∈ secs X A → D + A ≤ D' → W D ≤ (W D').comap (ρ s)
  spans (h : (convex P).Convex) {Q} : IsConvex Q → W (Q + (2 * d + 1) • h.1) ≤ ⨆ j, (W (Q + (2 * d) • h.1)).map (ρ (axis X h j))

namespace IsSpanned
omit [NeZero d]
variable {ρ W} (k : IsSpanned ρ W)
include k

theorem mono : Monotone W := fun D D' l v m => by simpa using k.keeps (one_mem_secs_of_nonneg le_rfl) ((add_zero D).trans_le l) m

theorem exists_scalars (q : IsConvex Q) (cv : IsConvex A) (large : IsLarge U) :
    ∃ s : Finset 𝔽, ↑s ⊆ scalars X A ∧ W (Q + A) ≤ s.sup fun z => (W (Q + U)).map (ρ z) := by
  classical
  have key {Q} (q : IsConvex Q) (h : (convex P).Convex) (n : ℕ) : ∃ s : Finset 𝔽, ↑s ⊆ scalars X (n • h.1) ∧ W (Q + n • h.1 + (2 * d) • h.1) ≤ s.sup fun z => (W (Q + (2 * d) • h.1)).map (ρ z) := by
    induction n with
    | zero => exact ⟨{1}, coe_singleton (1 : 𝔽) ▸ Set.singleton_subset_iff.2 ⟨1, X.self.all.one (zero_smul ℕ _).ge, map_one _⟩, by simp [Module.End.one_eq_id]⟩
    | succ n ih =>
      obtain ⟨s, mem, ih⟩ := ih
      refine ⟨image₂ (axis X h · * ·) univ s, forall_mem_image₂.2 fun j _ z m => succ_nsmul' h.1 n ▸ scalars_mul (axis_mem h j) (mem m), (k.mono (le_of_eq (by module))).trans
        ((k.spans h (isConvex_add₂ q (isConvex_nsmul h.2 n))).trans (iSup_le fun j => Submodule.map_le_iff_le_comap.2 (ih.trans (Finset.sup_le fun z m => ?_))))⟩
      rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul]
      exact le_sup_of_le (mem_image₂_of_mem (mem_univ j) m) le_rfl
  obtain ⟨B, above, pos⟩ := exists_effective cv
  obtain ⟨n, le, p⟩ := (tendsto_natCast_atTop_atTop.eventually ((large.eventually_le (isConvex_nsmul (isConvex_add₂ cv above) (2 * d))).and (eventually_gt_atTop (0 : ℝ)))).exists
  specialize key (isConvex_add₂ q (isConvex_smul (isConvex_nsmul above (2 * d)) (n : ℝ)⁻¹)) ⟨(n : ℝ)⁻¹ • A, isConvex_smul cv _⟩ n
  rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ p.ne'] at key
  exact key.imp fun s => .imp_right fun key => (k.mono ((le_add_of_nonneg_right (smul_nonneg (inv_pos.2 p).le (nsmul_nonneg pos (2 * d)))).trans_eq (by dsimp only; module))).trans
    (key.trans (sup_mono_fun fun z _ => Submodule.map_mono (k.mono (le_of_eq_of_le (by dsimp only; module) (add_le_add_right ((inv_smul_le_iff_of_pos p).2 le) Q)))))

theorem exists_generators (q : IsConvex Q) (cv : IsConvex A) (_ : 0 ≤ A) (large : IsLarge U) :
    ∃ s : Finset 𝔽, ↑s ⊆ scalars X A ∧ W (Q + A) ≤ s.sup fun z => (W (Q + U)).map (ρ z) := k.exists_scalars q cv large

theorem generates (q : IsConvex Q) (cv : IsConvex A) (pos : 0 ≤ A) (large : IsLarge U) : W (Q + A) ≤ ⨆ z ∈ scalars X A, (W (Q + U)).map (ρ z) :=
  let ⟨_, mem, le⟩ := k.exists_generators q cv pos large; le.trans (Finset.sup_le fun z m => le_iSup₂_of_le z (mem m) le_rfl)

theorem gap_le (cv : IsConvex L) (pos : 0 ≤ L) {n : ℕ} (room : IsConvex (D - ((2 * d + 1) * n) • L)) : n * G (W (D + L)) (W D) ≤ (d + 1) * G (W D) ⊥ := by
  have step j (m : j ∈ range n) : G (W (D + L)) (W D) ≤ (d + 1) * G (W (D - j • L)) (W (D - (j + 1) • L)) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 m)
    let h : (convex P).Convex := ⟨(j + 1) • L, isConvex_nsmul cv _⟩
    refine (G.mono_left ((k.mono (le_of_eq (by simp only [h]; module))).trans (k.spans h (isConvex_add₂ room (isConvex_nsmul cv ((2 * d + 1) * i + 1)))))).trans ((G.iSup_le_sum ..).trans
      ((sum_le_card_nsmul _ _ (G (W (D - j • L)) (W (D - (j + 1) • L))) fun c _ => ?_).trans_eq (by simp)))
    rw [G.map_left]; exact G.mono (k.mono (le_of_eq (by simp only [h]; module))) (k.keeps (scalars_mem h.2 (axis_mem h c)) (sub_add_cancel ..).le)
  grw [← G.anti_right (X := W D) (bot_le (a := W (D - n • L)))]
  have chain := G.sum_chain (X := fun j => W (D - j • L)) (fun _ _ l => k.mono (sub_le_sub_left (nsmul_le_nsmul_left pos l) _)) n
  simpa only [card_range, nsmul_eq_mul (α := ℝ≥0∞), ← mul_sum, chain, zero_smul, sub_zero] using card_nsmul_le_sum _ _ _ step

theorem eventually_gap (cv : IsConvex L) (pos : 0 ≤ L) {c : ℝ} (c0 : 0 < c) (room : IsConvex (D - c • L)) (fin : G (W D) ⊥ ≠ ∞) {ε} (ε0 : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, G (W (D + θ • L)) (W (D - θ • L)) ≤ ε := by
  obtain ⟨n, n0, l⟩ := ENNReal.exists_nat_pos_mul_gt ε0.ne' (show (d + 1) * G (W D) ⊥ ≠ ∞ by finiteness)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < c / (2 * (2 * d + 1) * n + 1) by positivity)] with θ ⟨p, small⟩
  rw [lt_div_iff₀ (by positivity)] at small
  have key := k.gap_le G (D := D - θ • L) (n := n) (isConvex_smul cv (2 * θ)) (smul_nonneg (by positivity) pos) (isConvex_congr (isConvex_add₂ room (isConvex_smul cv _ (sub_nonneg.2 small.le))))
  rw [show D - θ • L + (2 * θ) • L = D + θ • L by module] at key
  exact (ENNReal.mul_le_mul_iff_right (mod_cast n0.ne') (by simp)).1 (key.trans ((mul_le_mul_right (G.mono_left (k.mono (sub_le_self _ (smul_nonneg p.le pos)))) _).trans l.le))

end IsSpanned
end FormsAsCovers.Summit.Far.Second
