import Gln.GaussianModel.AllRanks.LabelsAndSlopes.LevelChange
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.LatticeIntegrals

namespace Grand.Label
open MeasureTheory Matrix Set Tube Limit
variable {n M : ℕ} [HasField n] [NeZero M] {P ι : Type} [Setting n P] {U : Chart n (.sym M)} {D : P → ℂ} {k : ι → ℤ} {x : ι → P → ℝ}

theorem isLabel_steps (hs : U.HasSharp) (s : Finset ι) (k : ι → ℤ) : U.IsLabel fun p : P => ((∏ i ∈ s, (1 - stepAt (k i) (U.ball (chain p)).density) : ℝ) : ℂ) :=
  (hs.isLabel (f := fun Δ => ∏ i ∈ s, (1 - stepAt (k i) Δ)) fun _ _ => ContDiff.contDiffAt (by fun_prop)).ofReal

theorem z_mul_cuts (d : fieldLevel n ∣ M) (cl : U.datum.Clean) (hs : U.HasSharp) (tx : ∀ i, Tame (x i)) (ex : ∀ i p, U.IsSharp (chain p) → x i p = U.cutTime (k i) (chain p))
    (hD : U.Supports D) (s : Finset ι) : cls (z : P → ℝ) * cls D * cls (last P U) ^ (frank n - 1) * ∏ i ∈ s, cls (x i) =
      cls (z : P → ℝ) * cls (fun p => (∏ i ∈ s, (1 - stepAt (k i) (U.ball (chain p)).density) : ℝ) * D p) * cls (last P U) ^ (frank n - 1) * cls (first P U) ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    have h := (isLabel_steps hs s k).mul hD
    have slope := Chart.z_slope h (isLabel_steps hs {i} k) ((tx i).sub (tame_last P U)).ofReal ((tame_first P U).sub (tame_last P U)).ofReal <| .of_zero fun p hp => by
      rw [ex i p hp, first_eq cl p hp, last_eq p hp, Chart.cutTime, Finset.prod_singleton]; push_cast; ring
    have zero {D : P → ℂ} (h : U.Supports D) : cls (z : P → ℝ) * cls D * cls (last P U) ^ (frank n - 1 + 1) = 0 := by
      rw [Nat.sub_add_cancel (fieldRank_pos n), h.tame.cls_parts]
      simp [mul_add, add_mul, leave_pow d cl h.re (tame_last P U) last_eq, leave_pow d cl h.im (tame_last P U) last_eq]
    rw [cls_ofReal, cls_ofReal, cls_sub (tx i) (tame_last P U), cls_sub (tame_first P U) (tame_last P U)] at slope
    have z := zero ((isLabel_steps hs {i} k).mul h)
    simp only [Finset.prod_singleton] at slope z
    simp only [Finset.prod_cons, Finset.card_cons, Complex.ofReal_mul, mul_assoc (G := ℂ)]
    linear_combination cls (x i) * ih + cls (first P U) ^ s.card * (cls (last P U) ^ (frank n - 1) * slope + zero h - z)

theorem num_cuts [Fintype ι] (d : fieldLevel n ∣ M) (card : Fintype.card ι = frank n - 1) (cl : U.datum.Clean) (hD : U.Supports D) {f : Square n → ℂ}
    (e : ∀ p, U.IsSharp (chain p) → D p = f (of.symm (U.g (chain p))) * U.time (chain p)) (tx : ∀ i, Tame (x i))
    (ex : ∀ i p, z p = 0 → D p ≠ 0 → x i p = (chain p).total _ (exactCut (.sym M) (k i) 0)) {j : ℤ} {u : P → ℝ} (tu : Tame u)
    (eu : ∀ p, z p = 0 → D p ≠ 0 → u p = (chain p).total _ (exactCut (.sym M) j 0)) (one : ∀ p, z p = 0 → D p ≠ 0 → stepAt j (U.ball (chain p)).density = 1) :
    HasDegree P U (fun y => (∏ i, (1 - stepAt (k i) |(of y).det|⁻¹) : ℝ) * f y) (num (cls (z : P → ℝ) * cls D * cls u ^ (frank n - 1) * ∏ i, cls (x i))) := by
  by_cases hs : U.HasSharp
  swap; · simpa only [Chart.z_mul_of_blurred hD hs, zero_mul, map_zero] using HasDegree.zero.congr fun _ s => (hs s.hasSharp).elim
  choose v tv ev same using U.exists_cut P
  have eu := (same j hD tu eu).trans <| (livesOn_z.mul_cls D).congr (tv j) (tame_last P U) fun p hp => by
    have s := Chart.isSharp_of_ne hD hp.2 hp.1
    rw [ev j p s, last_eq p s, Chart.cutTime, one p hp.1 hp.2]; ring
  rw [mul_pow_congr eu, mul_right_comm, mul_prod_congr fun i _ => same (k i) hD (tx i) (ex i), mul_right_comm,
    z_mul_cuts d cl hs (fun i => tv (k i)) (fun i => ev (k i)) hD, Finset.card_univ, card, mul_right_comm, mul_assoc, ← mul_pow]
  exact ⟨_, (isLabel_steps hs .univ k).mul hD, fun p s => by simp [e p s, s.density_ball, cl.1, mul_assoc], rfl⟩

end Grand.Label
