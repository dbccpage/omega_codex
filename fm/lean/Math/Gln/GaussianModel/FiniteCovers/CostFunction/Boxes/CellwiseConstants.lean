import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Divisor
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.TestProfileDivisors
import Gln.GaussianModel.FiniteCovers.Cells.Energy

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs MeasureTheory Set Filter Topology Lin.Sub
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
open Plane.Band Cells
namespace Cost
variable {P : Plane L Z} {N : Z → L.Sub Unit} {η : ℝ}

theorem Fine.isFine_finset {ι : Type} {f : Z → ι} {b x : ℝ} (h : Fine b x f) (u : Z) {s : Finset ι} (m : ∀ z, f z ∈ s) {U : Set Z}
    (l : ∀ z ∈ U, Z.pos z + Z.pos u ∈ Icc (-b) b) : IsFine U (2 ^ x) fun i : s => cellOf (fun z => f (z * u)) i := by
  have e i : cellOf (fun z => f (z * u)) i = (1 * · * u) ⁻¹' cellOf f i := by simpa [cellOf] using ((Homeomorph.mulRight u).preimage_interior {z | f z = i}).symm
  simp only [e]
  exact ((h.isFine.shift 1 u).mono (fun z o => by simpa [Z.pos_mul] using l z o) le_rfl).comp Subtype.val_injective fun i z _ o =>
    ⟨⟨_, m _⟩, eq_of_mem_cellOf o⟩

namespace Target
variable (T : Target P)

theorem energy_cells [Linear Z] : ∃ C > 0, ∀ {ι : Type} {f : Z → ι} {b x h ξ ℓ : ℝ} (u) (s : Finset ι), Fine b x f → 1 ≤ x → 0 < h → ℓ ∈ Ioc 0 1 →
    -b ≤ ξ + Z.pos u → ξ + ℓ + Z.pos u ≤ b →
      ∑ i ∈ s, P.energy ((cellOf (fun z => f (z * u)) i).indicator (stripOn T.H h ξ ℓ)) ≤ .ofReal (C * h ^ 2 * Real.exp ξ * ℓ * (x + Real.log ℓ⁻¹)) := by
  classical
  obtain ⟨C, c, le⟩ := T.noDiffusion.strip_cells_le
  obtain ⟨K, k, lip⟩ := exists_lipschitz_onGroup T.H
  refine ⟨C * (2 * K + 1), by positivity, fun {ι f b x h ξ ℓ} u s F x1 p l lo hi => ?_⟩
  have two : 1 ≤ (2 : ℝ) ^ x := Real.one_le_rpow one_le_two (by linarith)
  have l0 := l.1
  refine (Finset.sum_le_sum_of_subset (s.subset_union_left (s₂ := F.finite.toFinset))).trans ?_
  rw [← Finset.sum_coe_sort, stripOn_eq_mul]
  refine (le _ _ _ h ξ ℓ (K * 2 ^ x) p l (one_le_mul_of_one_le_of_one_le k two)
    ((F.isFine_finset u (by simp) fun z o => ⟨by linarith [o.1], by linarith [o.2]⟩).mono le_rfl (le_mul_of_one_le_left (by positivity) k))
    (fun z => by rw [onGroup_apply]; split_ifs <;> simp) fun y z => (lip y z).trans (by gcongr; nlinarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  have : Real.log (2 * (K * 2 ^ x) / ℓ) ≤ (2 * K + 1) * (x + Real.log ℓ⁻¹) := by
    rw [← mul_assoc, div_eq_mul_inv, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_rpow two_pos]
    nlinarith [Real.log_le_self (by positivity : 0 ≤ 2 * K), Real.log_two_lt_d9, Real.log_nonneg ((one_le_inv₀ l0).2 l.2)]
  grw [this]; linarith

theorem ht_cells [Linear Z] : ∃ C > 0, ∀ {N : Z → L.Sub Unit} {x : ℝ}, Fine 1 x N → 1 ≤ x → (∀ z, P.ConstW (N z)) →
    Bdl (cellwise (P.K T.B.w) T.B.ψ N) ∧ ht (cellwise (P.K T.B.w) T.B.ψ N) ≤ C * x := by
  classical
  obtain ⟨C, c, le⟩ := T.noDiffusion.cells_le 1
  obtain ⟨K, k, var⟩ : ∃ K ≥ 1, ∀ u, variation T.B.ψ u ≤ K * dist u 1 := by
    obtain ⟨K, k, lip⟩ := exists_lipschitz_onGroup T.H
    obtain ⟨Q, q, lip'⟩ := exists_lipschitz_const_hump
    refine ⟨(K + Q) * (2 * volume.real (Function.support T.B.ψ)) + 1, le_add_of_nonneg_left (by positivity), fun u =>
      (variation_lipschitz (N := K + Q) T.B.profile (by positivity) (fun y z => ?_) u).trans (by linarith [dist_nonneg (x := u) (y := 1)])⟩
    have e z : T.B.ψ z = onGroup T.H 1 z * halfIntervalBump (Z.pos z) := by by_cases m : z ∈ T.H <;> simp [targetProfileOn, onGroup, m]
    have a : |onGroup T.H 1 z| ≤ 1 := by rw [onGroup_apply]; split_ifs <;> simp
    have : 0 ≤ halfIntervalBump (Z.pos y) := halfIntervalBump.nonneg
    rw [e, e]
    refine (abs_sub_le _ (onGroup T.H 1 z * halfIntervalBump (Z.pos y)) _).trans ?_
    grw [← sub_mul, ← mul_sub, abs_mul, abs_mul, a, abs_of_nonneg halfIntervalBump.nonneg, lip, lip', halfIntervalBump.le_one, Z.abs_pos_sub_le]; linarith
  have i := T.B.profile.profile.integrable_mul Z.continuous_exp
  have z z : 0 ≤ Z.exp z * T.B.ψ z := mul_nonneg (Z.exp_pos z).le (T.B.profile.nonneg z)
  have ν : 0 ≤ comass T.B.ψ := integral_nonneg z
  refine ⟨comass T.B.ψ + C * (K + 3), by positivity, fun {N x} F x1 n => ?_⟩
  have two : 1 ≤ (2 : ℝ) ^ x := Real.one_le_rpow one_le_two (by linarith)
  have pos {z} (h : T.B.ψ z ≠ 0) : Z.pos z ∈ Icc (-1) 1 := by have := (targetProfileOn_ne_zero.1 h).2; constructor <;> linarith [this.1, this.2]
  have e := le _ _ _ T.B.ψ 1 0 1 (K * 2 ^ x) one_pos one_pos (by positivity)
    ((F.isFine_finset 1 (s := F.finite.toFinset) (by simp) (U := Function.support T.B.ψ) fun z o => by simpa using pos o).mono le_rfl
      (le_mul_of_one_le_left (by positivity) k)) le_rfl T.B.profile
    (le_indicator (fun z _ => targetProfileOn_le_one _ z) fun z o => (not_not.1 fun h => o (by simpa using pos h) : T.B.ψ z = 0).le)
    ((mass_targetProfileOn _).2.trans (by simp)) fun u => (var u).trans (by gcongr; nlinarith)
  simp only [mul_one, one_pow, Real.exp_zero, div_one] at e
  rw [Finset.sum_coe_sort _ fun i => P.energy ((cellOf N i).indicator T.B.ψ)] at e
  have l : Real.log (2 + K * 2 ^ x) ≤ (K + 3) * x := (Real.log_le_log (y := (K + 2) * 2 ^ x) (by positivity) (by linarith)).trans (by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow two_pos]; nlinarith [Real.log_le_self (by positivity : 0 ≤ K + 2), Real.log_two_lt_d9])
  refine (P.ht_cellwise_le T.B.profile T.B.lt F.1 n (F.isPartition _) (fun _ _ _ a _ b _ _ => (eq_of_mem_cellOf a).trans (eq_of_mem_cellOf b).symm)
    (E := C * (K + 3) * x) (by positivity) (e.trans (by grw [l, mul_assoc]))).imp_right (·.trans ?_)
  rw [add_mul]
  refine add_le_add (le_trans ?_ (le_mul_of_one_le_right ν x1)) (div_le_self (by positivity) (Nat.one_le_cast.2 (le_trans (by norm_num) T.le_w)))
  exact integral_mono ((F.1.comp (1 - rk ·)).integrable i) i fun y => mul_le_of_le_one_right (z y) (by simp)

end Target
end Cost

namespace Plane.Band.Crossing
variable {P : Plane L Z} {B : P.Band} (X : B.Crossing) {N N' : Z → L.Sub Unit} {η : ℝ} {p : Nat.Primes} (m : p ∈ X.S)
include m

theorem ae_ne_zero : ∀ᵐ v ∂placesOver P.D p, ∀ z, X.β z ≠ 0 → B.ψ (z * (P.θ (p, v))⁻¹) ≠ 0 := (X.le p m).mono fun v h z n => by
  have l := (X.profile.nonneg z).lt_of_ne' n
  have := X.pos p m; have := Z.exp_pos (z * (P.θ (p, v))⁻¹)
  refine (lt_of_lt_of_le ?_ (h _ (by simpa using l))).ne'
  rw [inv_mul_cancel_right]; exact add_pos_of_pos_of_nonneg l (by positivity)

theorem beyond_cellwise_le (n : Stepwise N) (w : ∀ z, P.IsSubspaceOfW (N z)) (h : ∀ᵐ v ∂placesOver P.D p, ∀ z, X.β z ≠ 0 → dist (N (z * (P.θ (p, v))⁻¹)) (N z) ≤ η) :
    X.beyond p (cellwise (P.K B.w) B.ψ N) (cellwise (P.K B.w) X.β N) + X.beyond p (cellwise (P.K B.w) X.β N) (cellwise (P.K B.w) B.ψ N) ≤ η := by
  rw [X.beyond_eq _ _ m, X.beyond_eq _ _ m, ← integral_add (X.integrable_excess_hat _ _ m) (X.integrable_excess_hat _ _ m)]
  refine (integral_mono_ae ((X.integrable_excess_hat _ _ m).fun_add (X.integrable_excess_hat _ _ m)) (integrable_const η) ?_).trans (by simp)
  filter_upwards [X.ae_at m, h] with v t h
  have e A A' : exc (X.hat p v A) (X.hat p v A') ≤ exc A A' / cork X.K :=
    (excess_jet_le_div_jetCorank ..).trans (by rw [corank_reduction]; exact div_le_div_of_nonneg_right (Spec.excess_spec_le ..) (jetCorank_nonneg _))
  have n' := n.mul_right (P.θ (p, v))⁻¹
  rw [t.hat_cellwise n w]
  refine (add_le_add (e ..) (e ..)).trans (le_trans ?_ (meanOver_le X.profile X.mass_mem.1 (n'.map₂ n dist) (.of_forall h)))
  rw [← add_div, ← dist_eq_excess_add_excess, X.jetCorank_eq_mass_div, div_div_eq_mul_div, mul_comm]
  exact (congrArg (· / mass X.β) (X.probe.fibred.dist_cellwise n' (fun _ => w _) n w)).le

end Plane.Band.Crossing

theorem Cost.Target.Probes.sh_le {P : Plane L Z} {T : Cost.Target P} {B : P.Band} {X : B.Crossing} {δ ξ ε : ℝ} (h : T.Probes X δ ξ ε) {N : Z → L.Sub Unit}
    (n : Stepwise N) (w : ∀ z, P.IsSubspaceOfW (N z)) {Y : L.Sub Unit} (l : X.K ≤ Y) :
    sh X.K Y ≤ meanOver B.ψ (rk <| N ·) + X.mean (X.beyond · Y (cellwise (P.K B.w) B.ψ N)) + 2 * ε / mass B.ψ := by
  have ev := (abs_le.1 (h.even (n.comp rk) fun z => (abs_of_nonneg (rk_nonneg _)).trans_le (GaussianFoundations.rk_le_one _))).2
  rw [Finset.sum_congr rfl fun p m => by rw [← integral_congr_ae ((X.ae_at m).mono fun v t => t.rk_hat_cellwise n w), ← X.share_eq], ← X.deg_mul_mean] at ev
  generalize cellwise (P.K B.w) B.ψ N = A at *
  have r p v : rk (X.hat p v Y) = sh X.K Y := by
    rw [X.hat_apply, rk_jet, sh, sh, X.corank_reduction, excess_of_ge₂ ((X.red p v).mono l), excess_of_ge₂ l, Spec.rk_eq, Spec.rk_eq]
  have a := X.sum_mono (f := fun _ => sh X.K Y) (g := fun p => X.share p A + X.beyond p Y A) fun p m => by
    linarith [X.beyond_swap p A Y, X.beyond_nonneg A Y m, (by simp [X.share_eq, r] : X.share p Y = sh X.K Y)]
  rw [← Finset.sum_mul, ← Crossing.deg, ← X.deg_mul_mean, X.mean_add] at a
  have b0 := X.mean_nonneg fun _ m => X.beyond_nonneg Y A m
  have b1 := X.mean_le (f := (X.beyond · Y A)) zero_le_one fun p m => (sub_le_self _ (X.span_nonneg ..)).trans (X.span_le_one _ _ m)
  have d := mul_le_mul h.abs_deg_sub (abs_le.2 ⟨by linarith [sh_nonneg X.K Y], by linarith [sh_le_one X.K Y]⟩ : |sh X.K Y - X.mean (X.beyond · Y A)| ≤ 1)
    (abs_nonneg _) ((abs_nonneg _).trans h.abs_deg_sub)
  rw [← abs_mul, abs_le] at d
  rw [meanOver, add_right_comm, ← add_div, ← sub_le_iff_le_add, le_div_iff₀ B.pos]
  exact le_of_mul_le_mul_left (by linarith [d.1]) (Real.exp_pos ξ)

end FiniteCoverTheory
