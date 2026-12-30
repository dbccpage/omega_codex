import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.TruncatedMeanBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.hCS
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem theta_pos (c : Consts) : 0 < c.ϑ := by unfold Consts.ϑ; positivity

theorem nm_rpow_eq_rpow_pow_deg (c : Consts) (p : B.P) (hq : 2 ≤ B.q (pl p)) :
    (nm p : ℝ) ^ (-c.ϑ / 2) = ((B.q (pl p) : ℝ) ^ (-c.ϑ / 2)) ^ deg p := by
  unfold nm; push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

theorem summable_loc (hA : B.toPlaces.HasBoundedNormMultiplicity) (c : Consts) (M : ℝ) (a : B.P → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (v : B.V) : Summable fun p => ‖loc v a p‖ := by
  set r := (B.q v : ℝ) ^ (-c.ϑ / 2) with hr
  have hq := q_two hA v
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < B.q v))
    (by have := theta_pos c; linarith)
  have hg : Summable fun m : ℕ => r ^ m := summable_geometric_of_lt_one hr0 hr1
  set M' := max M 0
  refine summable_of_sum_le (c := 2 * (M' * ∑' m : ℕ, r ^ m)) (fun p => norm_nonneg _) fun S => ?_
  have hpt : ∀ p, ‖loc v a p‖ ≤ if pl p = v then M' * r ^ deg p else 0 := by
    intro p
    unfold loc
    split_ifs with h
    · refine (ha p).trans ?_
      rw [nm_rpow_eq_rpow_pow_deg c p (h ▸ hq), h]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr0 _)
    · simp
  have hside : ∀ sd : Bool, ∑ p ∈ S.filter (fun p => pl p = v ∧ p.1.2.1 = sd), M' * r ^ deg p ≤
      M' * ∑' m : ℕ, r ^ m := by
    intro sd
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
    have hinj : Set.InjOn (fun p : B.P => deg p) (S.filter (fun p => pl p = v ∧ p.1.2.1 = sd) : Set B.P) := by
      intro p hp p' hp' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hp'
      apply Subtype.ext
      refine Prod.ext (hp.2.1.trans hp'.2.1.symm) (Prod.ext (hp.2.2.trans hp'.2.2.symm) ?_)
      exact PNat.coe_inj.mp h
    rw [← Finset.sum_image (f := fun m => r ^ m) hinj]
    exact hg.sum_le_tsum _ fun m _ => pow_nonneg hr0 _
  calc ∑ p ∈ S, ‖loc v a p‖ ≤ ∑ p ∈ S, (if pl p = v then M' * r ^ deg p else 0) := Finset.sum_le_sum fun p _ => hpt p
    _ = ∑ p ∈ S.filter (fun p => pl p = v), M' * r ^ deg p := by rw [Finset.sum_filter]
    _ = ∑ p ∈ S.filter (fun p => pl p = v ∧ p.1.2.1 = true), M' * r ^ deg p +
        ∑ p ∈ S.filter (fun p => pl p = v ∧ p.1.2.1 = false), M' * r ^ deg p := by
        rw [← Finset.sum_union]
        · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_union]; cases p.1.2.1 <;> simp
        · rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h1.2] at h2; simp at h2
    _ ≤ M' * ∑' m : ℕ, r ^ m + M' * ∑' m : ℕ, r ^ m := add_le_add (hside true) (hside false)
    _ = _ := by ring


theorem loc_le (v : B.V) (a b : B.P → ℂ) (hba : ∀ p, ‖b p‖ ≤ ‖a p‖) (p : B.P) : ‖loc v b p‖ ≤ ‖loc v a p‖ := by
  unfold loc; split_ifs
  · exact hba p
  · simp

theorem bar_le (hA : B.toPlaces.HasBoundedNormMultiplicity) (c : Consts) (M : ℝ) (a : B.P → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (v : B.V) (p : B.P) : ‖loc v a p‖ ≤ max M 0 := by
  unfold loc; split_ifs
  · refine (ha p).trans ?_
    have h1 : (1 : ℝ) ≤ nm p := by
      have := (residueCard_le_primeNorm p).trans' (q_two hA (pl p)); exact_mod_cast (by omega : 1 ≤ nm p)
    have h2 : (nm p : ℝ) ^ (-c.ϑ / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by have := theta_pos c; linarith)
    have h3 : 0 ≤ (nm p : ℝ) ^ (-c.ϑ / 2) := Real.rpow_nonneg (by linarith) _
    rcases le_total 0 M with hM | hM
    · rw [max_eq_left hM]; nlinarith
    · rw [max_eq_right hM]; nlinarith
  · simp

def Cv (a : B.P → ℂ) (v : B.V) (M : ℝ) : ℝ :=
  (∑' p, ‖loc v a p‖ * (2 * W.n + 2)) + (∑' p, ‖loc v a p‖ * max M 0) / 2

theorem localGroupFactor_le (hA : B.toPlaces.HasBoundedNormMultiplicity) (c : Consts) (M : ℝ) (a : B.P → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (i : W.Fam) (v : B.V) (b : B.P → ℂ) (hba : ∀ p, ‖b p‖ ≤ ‖a p‖)
    (h : grp W.n (B.split v)) : ‖LocalGroupFactor W i v b h‖ ≤ Real.exp (Cv W a v M) := by
  have hs := summable_loc hA c M a ha v
  have hb1 : ∀ p, ‖loc v b p * W.x i p (associatedPoint W v h)‖ ≤ ‖loc v a p‖ * (2 * W.n + 2) := fun p => by
    rw [norm_mul]; exact mul_le_mul (loc_le v a b hba p) (x_le W i p _) (norm_nonneg _) (norm_nonneg _)
  have hb2 : ∀ p, ‖loc v b p * loc v b (bar p)‖ ≤ ‖loc v a p‖ * max M 0 := fun p => by
    rw [norm_mul]
    exact mul_le_mul (loc_le v a b hba p) ((loc_le v a b hba (bar p)).trans (bar_le hA c M a ha v (bar p)))
      (norm_nonneg _) (norm_nonneg _)
  have hs1 : Summable fun p => ‖loc v a p‖ * (2 * W.n + 2) := hs.mul_right _
  have hs2 : Summable fun p => ‖loc v a p‖ * max M 0 := hs.mul_right _
  unfold LocalGroupFactor TowerWithFamilies.NormalizedExponentialFunction
  rw [Complex.norm_exp, Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
  · exact (norm_tsum_le_tsum_norm (hs1.of_nonneg_of_le (fun _ => norm_nonneg _) hb1)).trans
      (Summable.tsum_le_tsum hb1 (hs1.of_nonneg_of_le (fun _ => norm_nonneg _) hb1) hs1)
  · unfold pr
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact (norm_tsum_le_tsum_norm (hs2.of_nonneg_of_le (fun _ => norm_nonneg _) hb2)).trans
      (Summable.tsum_le_tsum hb2 (hs2.of_nonneg_of_le (fun _ => norm_nonneg _) hb2) hs2)

theorem loc_part_tendsto (hA : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (v : B.V) (p : B.P) :
    Tendsto (fun t : ℕ => loc v (part 0 (t : ℝ) a) p) atTop (𝓝 (loc v a p)) := by
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨nm p, fun t ht => ?_⟩
  have h1 : 1 ≤ nm p := (residueCard_le_primeNorm p).trans' (by have := q_two hA (pl p); omega)
  unfold loc part
  split_ifs with h2 h3
  · rfl
  · exfalso; apply h3; constructor
    · exact_mod_cast (by omega : 0 < nm p)
    · exact_mod_cast ht
  · rfl

theorem localGroupFactor_tendsto (hA : B.toPlaces.HasBoundedNormMultiplicity) (c : Consts) (M : ℝ) (a : B.P → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (i : W.Fam) (v : B.V) (h : grp W.n (B.split v)) :
    Tendsto (fun t : ℕ => LocalGroupFactor W i v (part 0 (t : ℝ) a) h) atTop (𝓝 (LocalGroupFactor W i v a h)) := by
  have hs := summable_loc hA c M a ha v
  unfold LocalGroupFactor TowerWithFamilies.NormalizedExponentialFunction pr
  refine (Complex.continuous_exp.tendsto _).comp (Tendsto.sub ?_ (Tendsto.div_const ?_ 2))
  · refine tendsto_tsum_of_dominated_convergence (bound := fun p => ‖loc v a p‖ * (2 * W.n + 2)) (hs.mul_right _)
      (fun p => (loc_part_tendsto hA a v p).mul_const _) (Eventually.of_forall fun t p => ?_)
    rw [norm_mul]
    exact mul_le_mul (loc_le v a _ (part_le _ a) p) (x_le W i p _) (norm_nonneg _) (norm_nonneg _)
  · refine tendsto_tsum_of_dominated_convergence (bound := fun p => ‖loc v a p‖ * max M 0) (hs.mul_right _)
      (fun p => (loc_part_tendsto hA a v p).mul (loc_part_tendsto hA a v (bar p))) (Eventually.of_forall fun t p => ?_)
    rw [norm_mul]
    exact mul_le_mul (loc_le v a _ (part_le _ a) p)
      ((loc_le v a _ (part_le _ a) (bar p)).trans (bar_le hA c M a ha v (bar p))) (norm_nonneg _) (norm_nonneg _)
end ArtinGaloisProofs.hCS
