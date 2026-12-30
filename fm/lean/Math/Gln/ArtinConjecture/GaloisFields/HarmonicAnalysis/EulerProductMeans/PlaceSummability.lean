import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.LocalMeanHolomorphic
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base}

theorem tsum_om_le (hAx : B.toPlaces.HasBoundedNormMultiplicity) (v : B.V) {M ϑ : ℝ} (hM : 0 ≤ M) (hϑ : 0 < ϑ) :
    ∑' p, om v M ϑ p ≤ M / (2 : ℝ) ^ (-ϑ / 4) * (1 - (2 : ℝ) ^ (-ϑ / 4))⁻¹ := by
  set σ : ℝ := (2 : ℝ) ^ (-ϑ / 4) with hσ
  have σ0 : 0 < σ := by positivity
  have σ1 : σ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq : (2 : ℝ) ≤ B.q v := by exact_mod_cast hAx.1 v
  have hle : ∀ p, om v M ϑ p ≤ if pl p = v then M / σ * σ ^ code p else 0 := by
    intro p
    unfold om
    split_ifs with h
    · have e : (nm p : ℝ) ^ (-ϑ / 2) ≤ σ ^ (2 * deg p) := by
        rw [nm, h, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hσ,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        calc (B.q v : ℝ) ^ ((deg p : ℝ) * (-ϑ / 2)) ≤ (2 : ℝ) ^ ((deg p : ℝ) * (-ϑ / 2)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hq (by
                have : (0 : ℝ) ≤ deg p := Nat.cast_nonneg _
                nlinarith)
          _ = _ := by congr 1; push_cast; ring
      have : σ ^ (2 * deg p) ≤ σ ^ code p / σ := by
        unfold code
        split_ifs
        · rw [pow_succ, mul_div_assoc, div_self σ0.ne', mul_one]
        · rw [add_zero, le_div_iff₀ σ0]; nlinarith [pow_pos σ0 (2 * deg p)]
      calc M * (nm p : ℝ) ^ (-ϑ / 2) ≤ M * (σ ^ code p / σ) := mul_le_mul_of_nonneg_left (e.trans this) hM
        _ = M / σ * σ ^ code p := by ring
    · exact le_rfl
  refine tsum_le_of_sum_le' (by positivity) fun u => ?_
  calc ∑ p ∈ u, om v M ϑ p ≤ ∑ p ∈ u, (if pl p = v then M / σ * σ ^ code p else 0) :=
        Finset.sum_le_sum fun p _ => hle p
    _ = ∑ p ∈ u.filter (fun p => pl p = v), M / σ * σ ^ code p := (Finset.sum_filter _ _).symm
    _ = ∑ n ∈ (u.filter (fun p => pl p = v)).image code, M / σ * σ ^ n :=
        (Finset.sum_image (s := u.filter (fun p => pl p = v)) (g := code) (f := fun n => M / σ * σ ^ n)
          fun p hp q hq h => code_inj v (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 h).symm
    _ = M / σ * ∑ n ∈ (u.filter (fun p => pl p = v)).image code, σ ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ M / σ * ∑' n : ℕ, σ ^ n := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one σ0.le σ1).sum_le_tsum _ fun n _ => by positivity) (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one σ0.le σ1]

theorem place_summable (hAx : B.toPlaces.HasBoundedNormMultiplicity) {σ : ℝ} (hσ : 1 < σ) : Summable fun v : B.V => (B.q v : ℝ) ^ (-σ) := by
  obtain ⟨-, Mx, hMx⟩ := hAx
  have hs : Summable fun m : ℕ => (m : ℝ) ^ (-σ) := Real.summable_nat_rpow.2 (by linarith)
  let ι : B.V → B.P := fun v => ⟨(v, false, 1), fun h => absurd h Bool.false_ne_true⟩
  have hι : Function.Injective ι := fun v w h => by
    have := congrArg (fun p : B.P => p.1.1) h; simpa [ι] using this
  have hnm : ∀ v, nm (ι v) = B.q v := fun v => by simp [ι, nm, pl, deg]
  refine summable_of_sum_le (c := Mx * ∑' m : ℕ, (m : ℝ) ^ (-σ)) (fun v => by positivity) fun u => ?_
  calc ∑ v ∈ u, (B.q v : ℝ) ^ (-σ)
      = ∑ m ∈ u.image B.q, ∑ v ∈ u.filter (fun v => B.q v = m), (B.q v : ℝ) ^ (-σ) :=
        (Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem _ hv) _).symm
    _ = ∑ m ∈ u.image B.q, ((u.filter (fun v => B.q v = m)).card : ℝ) * (m : ℝ) ^ (-σ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => (m : ℝ) ^ (-σ)) fun v hv => by
          rw [(Finset.mem_filter.1 hv).2], Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ u.image B.q, (Mx : ℝ) * (m : ℝ) ^ (-σ) := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hfin := (hMx m).1
        have h1 : ((u.filter (fun v => B.q v = m)).image ι).card = (u.filter (fun v => B.q v = m)).card :=
          Finset.card_image_of_injective _ hι
        have h2 : (u.filter (fun v => B.q v = m)).image ι ⊆ hfin.toFinset := fun p hp => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
          simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hnm, (Finset.mem_filter.1 hv).2]
        have h3 := Finset.card_le_card h2
        rw [← Set.ncard_eq_toFinset_card _ hfin] at h3
        exact_mod_cast (h1 ▸ h3).trans (hMx m).2
    _ = Mx * ∑ m ∈ u.image B.q, (m : ℝ) ^ (-σ) := (Finset.mul_sum _ _ _).symm
    _ ≤ Mx * ∑' m : ℕ, (m : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ fun m _ => by positivity) (by positivity)

end ArtinGaloisProofs.FactorizationOverPlaces
