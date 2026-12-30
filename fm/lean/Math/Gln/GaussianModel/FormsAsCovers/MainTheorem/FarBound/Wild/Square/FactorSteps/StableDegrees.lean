import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.PolarisationChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.UnitStrip

namespace FormsAsCovers.Summit.Far.WingBlurStep

open Filter Set
open Grand.Limit (Divisors IsConvex majorant majorant_pos)

variable {P : Type} [Divisors P] {u : P → ℝ} {v : ℕ → P → ℝ} {c : ℝ}

theorem convex_of_hasSum (cv : ∀ n, IsConvex (v n)) (le : ∀ n, v n ∈ Icc 0 ((c / 2 / 2 ^ n) • majorant)) (eq : ∀ p, HasSum (v · p) (u p)) : IsConvex u :=
  Divisors.limit_mem fun ε pos => by
  obtain ⟨s, near⟩ := (Metric.tendstoUniformly_iff.1 (tendstoUniformly_tsum (f := fun i p => v i p / majorant p) (summable_geometric_two' c) fun i p => by
    rw [Real.norm_of_nonneg (div_nonneg ((le i).1 p) (majorant_pos p).le), div_le_iff₀ (majorant_pos p)]; exact (le i).2 p) ε pos).exists
  refine ⟨∑ i ∈ s, v i, (convex P).Convex.sum_mem fun i _ => cv i, fun p => (div_le_iff₀ (majorant_pos p)).1 ?_⟩
  simpa [Real.dist_eq, tsum_div_const, (eq p).tsum_eq, ← Finset.sum_div, ← sub_div, abs_div, abs_of_pos (majorant_pos p)] using (near p).le

theorem exists_series (cv : ∀ n, IsConvex (v n)) (le : ∀ n, v n ∈ Icc 0 ((c / 2 / 2 ^ n) • majorant)) :
    ∃ u, (IsConvex u ∧ u ∈ Icc 0 (c • majorant)) ∧ (∀ n, IsConvex (u - v n) ∧ v n ≤ u) ∧ ∀ p, HasSum (v · p) (u p) := by
  have top (p : P) := (hasSum_geometric_two' c).mul_right (majorant p)
  have sum (p) : HasSum (v · p) _ := ((top p).summable.of_nonneg_of_le (le · |>.1 p) (le · |>.2 p)).hasSum
  refine ⟨_, ⟨convex_of_hasSum cv le sum, fun p => (sum p).nonneg (le · |>.1 p), fun p => hasSum_le (le · |>.2 p) (sum p) (top p)⟩, fun n =>
    ⟨convex_of_hasSum (c := c) (v := fun m => if m = n then 0 else v m) (fun m => ?_) (fun m => ?_) fun p => ?_, fun p => le_hasSum (sum p) n fun m _ => (le m).1 p⟩, sum⟩
  · split; exacts [.zero, cv m]
  · split; exacts [⟨le_rfl, (le m).1.trans (le m).2⟩, le m]
  simpa only [ite_apply] using! hasSum_ite_sub_hasSum (sum p) n

theorem frequently_stable {𝓡 : Set (P → P)} (count : 𝓡.Countable) (pulls : ∀ ρ ∈ 𝓡, Exact.Pulls ρ) : ∃ᶠ H in Fibres.polars P, majorant ≤ H.1 ∧ ∀ ρ ∈ 𝓡, H.1 ∘ ρ ∈ Deg H := fun bad => by
  obtain ⟨⟨G, cG, bad⟩, ρ, eq⟩ := And.intro (Fibres.exists_polar bad) ((count.insert id).exists_eq_range ⟨_, .inl rfl⟩)
  replace pulls (n) : Exact.Pulls (ρ n) := (eq.ge ⟨n, rfl⟩).elim (· ▸ fun _ => id) (pulls _)
  have maj : IsConvex (majorant (P := P)) := Divisors.majorant_mem
  choose M size using fun n => (pulls n maj).exists_size
  let a (n) : ℝ := 1 / 4 / 2 ^ n / (M n + 1)
  have a0 (n) : 0 < a n := have := (size n).nonneg; by positivity
  choose! next good above _ using fun (u : P → ℝ) (c : ℝ) (z : 0 ≤ c) (h : IsConvex u ∧ u ∈ Icc 0 (c • majorant)) =>
    exists_series (c := c / 2) (fun n => convex_smul (pulls n h.1) (a0 n).le) fun n => ⟨fun _ => mul_nonneg (a0 n).le (h.2.1 _), fun p => by
      have := a0 n; have := (size n).nonneg; have := majorant_pos p
      change a n * u (ρ n p) ≤ _ * majorant p
      grw [show u (ρ n p) ≤ c * majorant (ρ n p) from h.2.2 _, show majorant (ρ n p) ≤ (M n + 1) * majorant p from (le_of_abs_le (size n p)).trans (by gcongr; simp)]
      simp only [a]; apply le_of_eq; field_simp; ring⟩
  obtain ⟨L, l⟩ := cG.exists_size
  have L0 := l.nonneg
  let v (k) : P → ℝ := Nat.rec (G + (L + 1) • majorant) (fun k u => next u ((4 * L + 2) / 2 / 2 ^ k)) k
  have low : majorant ≤ v 0 := fun p => show _ ≤ G p + (L + 1) * majorant p by linarith [abs_le.1 (l p)]
  have all (k) : IsConvex (v k) ∧ v k ∈ Icc 0 (((4 * L + 2) / 2 / 2 ^ k) • majorant) := by
    induction k with
    | zero => exact ⟨convex_add cG (convex_smul maj (by positivity)), fun p => (majorant_pos p).le.trans (low p), fun p =>
        show G p + (L + 1) * majorant p ≤ _ * majorant p by linarith [abs_le.1 (l p)]⟩
    | succ k ih => rw [pow_succ, ← div_div]; exact good _ _ (by positivity) ih
  obtain ⟨H, ⟨cH, -⟩, more, sum⟩ := exists_series (all · |>.1) (all · |>.2)
  have mem {u} {x : ℝ} (z : 0 < x) (c : IsConvex u) (l : IsConvex (H - x • u)) : u ∈ Deg ⟨H, cH⟩ :=
    ⟨x⁻¹, convex_add (convex_smul cH (inv_pos.2 z).le) c, convex_of (convex_smul l (inv_pos.2 z).le) (by rw [smul_sub, inv_smul_smul₀ z.ne'])⟩
  refine bad ⟨H, cH⟩ (mem one_pos cG (convex_of (convex_add (more 0).1 (convex_smul maj (x := L + 1) (by positivity))) (by simp only [v, Nat.rec_zero]; module)))
    ⟨low.trans (more 0).2, fun _ m => ?_⟩
  obtain ⟨n, rfl⟩ := eq.le (.inr m)
  replace above (k) := above _ _ (by positivity) (all k) n
  refine mem (a0 n) (pulls n cH) (convex_of (convex_add (all 0).1 (convex_of_hasSum (u := H - v 0 - a n • H ∘ ρ n) (c := (4 * L + 2) / 2) (above · |>.1) (fun k =>
    ⟨sub_nonneg.2 (above k).2, (sub_le_self _ fun _ => mul_nonneg (a0 n).le ((all k).2.1 _)).trans ((all (k + 1)).2.2.trans_eq (by congr 1; ring))⟩) fun p => ?_)))
  simpa only [Finset.sum_range_one] using! ((hasSum_nat_add_iff' 1).2 (sum p)).sub ((sum (ρ n p)).mul_left (a n))

end FormsAsCovers.Summit.Far.WingBlurStep
