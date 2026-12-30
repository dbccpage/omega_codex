import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.DyadicWeight
set_option autoImplicit false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

set_option maxHeartbeats 800000 in
theorem low_bound {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (KE K3 θ : ℝ) (hθ : 0 < θ)
    (hKE : 0 ≤ KE) (hK3 : 0 ≤ K3) (K0 : ℝ) (hK0 : 0 ≤ K0)
    (hEK : ∀ l : ℝ, 1 ≤ l → l ≤ W.X i ^ c.A → ∀ f ∈ W.LenK i l,
      ‖W.E i (fun z => f z.2) - ∫ g, f g ∂W.μK‖ ≤ KE * l ^ (θ / 4) * W.integralLpNorm 2 f)
    (hl31 : ∀ l : ℝ, 1 ≤ l → ∀ f ∈ W.LenK i l, W.integralLpNorm 2 f ≤ K3 * l ^ (θ / 8) * W.integralLpNorm 1 f)
    (horth : ∀ (F : Finset B.P) (a : B.P → ℂ), (∀ p ∈ F, pl p ∉ W.S ∧ 2 * deg p ≤ W.n) →
      ∫ g, ‖∑ p ∈ F, a p * W.x i p g‖ ^ 2 ∂W.μK ≤ K0 * ∑ p ∈ F, ‖a p‖ ^ 2)
    (F : Finset B.P) (a : B.P → ℂ)
    (hF : ∀ p ∈ F, pl p ∉ W.S ∧ 2 * deg p ≤ W.n ∧ 2 * (nm p : ℝ) ≤ W.X i ^ ((c.A : ℝ) / 2)) (hX : 0 ≤ W.X i) :
    ∑ τ, W.mass i τ * ‖∑ p ∈ F, a p * W.x i p (W.ev i τ).2‖ ^ 2 ≤
      (1 / (1 - (2 : ℝ) ^ (-(θ / 4)))) * (1 + KE * K3 * (2 : ℝ) ^ (3 * θ / 4)) * K0 *
        ∑ p ∈ F, ‖a p‖ ^ 2 * (nm p : ℝ) ^ θ := by
  have hB := hW.pl
  set blk : B.P → ℕ := fun p => Nat.log 2 (nm p - 1) with hblk
  set J := F.sup blk + 1 with hJ
  have hmaps : ∀ p ∈ F, blk p ∈ Finset.range J := fun p hp =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hp))
  set w : ℕ → ℝ := fun j => (2 : ℝ) ^ ((j : ℝ) * (θ / 4)) with hw
  have hwpos : ∀ j, 0 < w j := fun j => Real.rpow_pos_of_pos (by norm_num) _
  set Fj : ℕ → Finset B.P := fun j => F.filter (fun p => blk p = j) with hFj
  set gj : ℕ → W.K → ℂ := fun j g => ∑ p ∈ Fj j, a p * W.x i p g with hgj
  set WS := 1 / (1 - (2 : ℝ) ^ (-(θ / 4))) with hWS
  have hr1 : (2 : ℝ) ^ (-(θ / 4)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hweightSumNonneg : 0 ≤ WS := by rw [hWS]; have := hr1; exact le_of_lt (one_div_pos.2 (by linarith))
  have hsplit : ∀ g, ∑ p ∈ F, a p * W.x i p g = ∑ j ∈ Finset.range J, gj j g := fun g =>
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hmass : ∀ τ, 0 ≤ W.mass i τ := fun τ => hW.a5.pos i τ
  have hpt : ∀ τ, ‖∑ p ∈ F, a p * W.x i p (W.ev i τ).2‖ ^ 2 ≤
      WS * ∑ j ∈ Finset.range J, w j * ‖gj j (W.ev i τ).2‖ ^ 2 := by
    intro τ
    rw [hsplit]
    refine (cs_weighted _ _ w (fun j _ => hwpos j)).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have e : ∀ j ∈ Finset.range J, 1 / w j = ((2 : ℝ) ^ (-(θ / 4))) ^ j := fun j _ => by
        rw [hw]
        simp only
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div, ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [Finset.sum_congr rfl e]
      exact geom_bound _ (Real.rpow_nonneg (by norm_num) _) hr1 J
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (hwpos j).le (sq_nonneg _)
  have hblock : ∀ j ∈ Finset.range J, ∑ τ, W.mass i τ * ‖gj j (W.ev i τ).2‖ ^ 2 ≤
      (1 + KE * K3 * ((2 : ℝ) ^ (j + 1) * 2 ^ (j + 1)) ^ (θ / 4 + θ / 8)) * (K0 * ∑ p ∈ Fj j, ‖a p‖ ^ 2) := by
    intro j _
    by_cases hne : (Fj j).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀F := Finset.mem_filter.1 hp₀
      have hb := blk_spec hB p₀
      rw [show Nat.log 2 (nm p₀ - 1) = j from hp₀F.2] at hb
      have hL : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      have hLX : (2 : ℝ) ^ (j + 1) * 2 ^ (j + 1) ≤ W.X i ^ c.A := by
        have h1 : (2 : ℝ) ^ (j + 1) ≤ W.X i ^ ((c.A : ℝ) / 2) := by
          have := (hF p₀ hp₀F.1).2.2
          rw [pow_succ]; linarith [hb.1]
        rw [← sq_rpow_half (W.X i) hX c.A, sq]
        exact mul_le_mul h1 h1 (by positivity) (Real.rpow_nonneg hX _)
      refine block_bound hW i KE K3 (θ / 4) (θ / 8) hKE hK3 K0 hK0 hEK hl31 (Fj j) a _ hL hLX (fun p hp => ?_)
        (horth _ a (fun p hp => ⟨(hF p (Finset.mem_filter.1 hp).1).1, (hF p (Finset.mem_filter.1 hp).1).2.1⟩))
      have hpF := Finset.mem_filter.1 hp
      refine ⟨(hF p hpF.1).1, ?_⟩
      have := (blk_spec hB p).2
      rw [show Nat.log 2 (nm p - 1) = j from hpF.2] at this
      exact this
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hgj, hne]
  have hswap : ∑ τ, W.mass i τ * (WS * ∑ j ∈ Finset.range J, w j * ‖gj j (W.ev i τ).2‖ ^ 2) =
      WS * ∑ j ∈ Finset.range J, w j * ∑ τ, W.mass i τ * ‖gj j (W.ev i τ).2‖ ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => by ring
  calc ∑ τ, W.mass i τ * ‖∑ p ∈ F, a p * W.x i p (W.ev i τ).2‖ ^ 2
      ≤ ∑ τ, W.mass i τ * (WS * ∑ j ∈ Finset.range J, w j * ‖gj j (W.ev i τ).2‖ ^ 2) :=
        Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hpt τ) (hmass τ)
    _ = WS * ∑ j ∈ Finset.range J, w j * ∑ τ, W.mass i τ * ‖gj j (W.ev i τ).2‖ ^ 2 := hswap
    _ ≤ WS * ∑ j ∈ Finset.range J, w j *
          ((1 + KE * K3 * ((2 : ℝ) ^ (j + 1) * 2 ^ (j + 1)) ^ (θ / 4 + θ / 8)) * (K0 * ∑ p ∈ Fj j, ‖a p‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hweightSumNonneg
        exact mul_le_mul_of_nonneg_left (hblock j hj) (hwpos j).le
    _ ≤ WS * ∑ j ∈ Finset.range J, ∑ p ∈ Fj j,
          (1 + KE * K3 * (2 : ℝ) ^ (3 * θ / 4)) * K0 * (‖a p‖ ^ 2 * (nm p : ℝ) ^ θ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hweightSumNonneg
        rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpF := Finset.mem_filter.1 hp
        have hb := (blk_spec hB p).1
        rw [show Nat.log 2 (nm p - 1) = j from hpF.2] at hb
        have := weight_le θ (KE * K3) hθ (mul_nonneg hKE hK3) j (nm p) hb
        have ha : 0 ≤ ‖a p‖ ^ 2 := sq_nonneg _
        calc w j * (1 + KE * K3 * ((2 : ℝ) ^ (j + 1) * 2 ^ (j + 1)) ^ (θ / 4 + θ / 8)) * (K0 * ‖a p‖ ^ 2)
            ≤ (1 + KE * K3 * (2 : ℝ) ^ (3 * θ / 4)) * (nm p : ℝ) ^ θ * (K0 * ‖a p‖ ^ 2) :=
              mul_le_mul_of_nonneg_right this (mul_nonneg hK0 ha)
          _ = _ := by ring
    _ = WS * (1 + KE * K3 * (2 : ℝ) ^ (3 * θ / 4)) * K0 * ∑ p ∈ F, ‖a p‖ ^ 2 * (nm p : ℝ) ^ θ := by
        rw [Finset.sum_fiberwise_of_maps_to hmaps (fun p => (1 + KE * K3 * (2 : ℝ) ^ (3 * θ / 4)) * K0 *
          (‖a p‖ ^ 2 * (nm p : ℝ) ^ θ)), ← Finset.mul_sum]
        ring

end ArtinGaloisProofs.TraceWeightEstimate
