import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.PolynomialMeanConvergence
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base}

theorem primePowerNorm_bar (p : B.P) : nm (bar p) = nm p := by
  unfold nm bar pl deg; by_cases h : B.split p.1.1 <;> simp [h]

theorem deg_pos (p : B.P) : 1 ≤ deg p := p.1.2.2.pos

def om (v : B.V) (M ϑ : ℝ) (p : B.P) : ℝ := if pl p = v then M * (nm p : ℝ) ^ (-ϑ / 2) else 0

theorem om_nonneg_of_nonneg (v : B.V) {M ϑ : ℝ} (hM : 0 ≤ M) (p : B.P) : 0 ≤ om v M ϑ p := by
  unfold om; split_ifs <;> positivity

theorem om_bar_eq (v : B.V) (M ϑ : ℝ) (p : B.P) : om v M ϑ (bar p) = om v M ϑ p := by
  simp [om, place_bar₆, primePowerNorm_bar]

def code (p : B.P) : ℕ := 2 * deg p + (if p.1.2.1 then 1 else 0)

theorem code_inj (v : B.V) : Set.InjOn (code (B := B)) {p | pl p = v} := by
  intro p hp q hq h
  simp only [Set.mem_setOf_eq] at hp hq
  unfold code at h
  have hd : deg p = deg q := by split_ifs at h <;> omega
  have hs : p.1.2.1 = q.1.2.1 := by
    rw [hd] at h; cases hb : p.1.2.1 <;> cases hb' : q.1.2.1 <;> simp_all
  apply Subtype.ext
  ext
  · exact hp.trans hq.symm
  · exact hs
  · exact PNat.eq hd

theorem summable_om (hAx : B.toPlaces.HasBoundedNormMultiplicity) (v : B.V) {M ϑ : ℝ} (hM : 0 ≤ M) (hϑ : 0 < ϑ) :
    Summable (om v M ϑ) := by
  have hq : (2 : ℝ) ≤ B.q v := by exact_mod_cast hAx.1 v
  set r : ℝ := (B.q v : ℝ) ^ (-ϑ / 4) with hr
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hle : ∀ p, om v M ϑ p ≤ if pl p = v then M / r * r ^ code p else 0 := by
    intro p
    unfold om
    split_ifs with h
    · have e : (nm p : ℝ) ^ (-ϑ / 2) = r ^ (2 * deg p) := by
        rw [hr, nm, ← h, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [e]
      have : r ^ (2 * deg p) ≤ r ^ code p / r := by
        unfold code
        split_ifs
        · rw [pow_succ, mul_div_assoc, div_self r0.ne', mul_one]
        · rw [add_zero, le_div_iff₀ r0]; nlinarith [pow_pos r0 (2 * deg p)]
      calc M * r ^ (2 * deg p) ≤ M * (r ^ code p / r) := mul_le_mul_of_nonneg_left this hM
        _ = M / r * r ^ code p := by ring
    · exact le_rfl
  refine summable_of_sum_le (c := M / r * ∑' n : ℕ, r ^ n) (fun p => om_nonneg_of_nonneg v hM p) fun u => ?_
  calc ∑ p ∈ u, om v M ϑ p ≤ ∑ p ∈ u, (if pl p = v then M / r * r ^ code p else 0) :=
        Finset.sum_le_sum fun p _ => hle p
    _ = ∑ p ∈ u.filter (fun p => pl p = v), M / r * r ^ code p := (Finset.sum_filter _ _).symm
    _ = ∑ n ∈ (u.filter (fun p => pl p = v)).image code, M / r * r ^ n :=
        (Finset.sum_image (s := u.filter (fun p => pl p = v)) (g := code) (f := fun n => M / r * r ^ n)
          fun p hp q hq h => code_inj v (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 h).symm
    _ = M / r * ∑ n ∈ (u.filter (fun p => pl p = v)).image code, r ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ M / r * ∑' n : ℕ, r ^ n := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one r0.le r1).sum_le_tsum _ fun n _ => by positivity) (by positivity)

end ArtinGaloisProofs.FactorizationOverPlaces
