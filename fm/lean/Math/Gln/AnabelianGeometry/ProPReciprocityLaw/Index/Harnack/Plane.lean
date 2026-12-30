import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Harnack.Discs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Harnack.Barrier

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Harnack
open Metric Set
open Real (circleAverage exp)

variable {Z : Finset ℂ} {z₀ z₁ z : ℂ} {L δ η ε κ ρ N R : ℝ} {u : ℂ → ℝ}

theorem notMem_of_mem_ball (h : ∀ a ∈ Z, R ≤ ‖z - a‖) : ∀ w ∈ ball z R, w ∉ Z :=
  fun w hw hZ => (h w hZ).not_gt (mem_ball_iff_norm'.1 hw)

structure IsAlmostSuperharmonicOff (Z : Finset ℂ) (L δ : ℝ) (u : ℂ → ℝ) : Prop where
  pos : ∀ z, 0 < u z
  disc : ∀ z R, 0 < R → (∀ w ∈ ball z R, w ∉ Z) → IsAlmostSuperharmonic L δ u z R

namespace IsAlmostSuperharmonicOff

theorem continuousOn (hu : IsAlmostSuperharmonicOff Z L δ u) : ContinuousOn u (↑Z)ᶜ := fun z hz => by
  obtain ⟨R, hR, h⟩ := Metric.isOpen_iff.1 Z.finite_toSet.isClosed.isOpen_compl z hz
  exact ((hu.disc z R hR fun w hw => h hw).continuousAt hR (.of_forall hu.pos)).continuousWithinAt

theorem exists_near_le (hu : IsAlmostSuperharmonicOff Z L δ u) (hη : 0 < η) (hρ : 0 < ρ)
    (hδ₀ : 0 ≤ δ) (hδ : δ < η ^ 2 / 256) (hε : 0 ≤ ε) (hεκ : (Z.card + 1) * ε ≤ κ) (hκ : κ ≤ 1 / 4)
    (hup : ∀ z, ρ ≤ ‖z - z₀‖ → ∀ p ∈ Z.insertNone, ratio z₀ p z ^ η ≤ 1 + ε)
    (hlow : ρ ≤ ‖z₁ - z₀‖ → ∀ p ∈ Z.insertNone, 1 - ε ≤ ratio z₀ p z₁ ^ η) :
    ∃ z, ‖z - z₀‖ ≤ 2 * ρ ∧ (1 - 4 * κ) * u z ≤ u z₁ := by
  have hκ₀ : 0 ≤ κ := le_trans (by positivity) hεκ
  rcases le_total ‖z₁ - z₀‖ ρ with h₁ | h₁
  · exact ⟨z₁, by linarith, by nlinarith [hu.pos z₁]⟩
  have hsum (z : ℂ) : barrier Z z₀ η z = ∑ p ∈ Z.insertNone, ratio z₀ p z ^ η - Z.card - 1 / 2 := by
    rw [barrier, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_insertNone]
    ring
  have hle (z : ℂ) (hz : ρ ≤ ‖z - z₀‖) (p : Option ℂ) (hp : p ∈ Z.insertNone) :
      barrier Z z₀ η z ≤ ratio z₀ p z ^ η + κ - ε - 1 / 2 := by
    have := Finset.single_le_sum (fun p hp => sub_nonneg.2 (hup z hz p hp)) hp
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_insertNone, nsmul_eq_mul] at this
    push_cast at this
    linarith [hsum z]
  have hβ₁ : 1 / 2 - κ ≤ barrier Z z₀ η z₁ := by
    have := Finset.card_nsmul_le_sum _ _ _ (hlow h₁)
    rw [Finset.card_insertNone, nsmul_eq_mul] at this
    push_cast at this
    linarith [hsum z₁]
  have hne : {z | ρ ≤ ‖z - z₀‖} ⊆ {z₀}ᶜ := by
    rintro z hz rfl
    simp [hρ.not_ge] at hz
  have hcont := (continuousOn_barrier (Z := Z) hη.le).mono hne
  let K := {z | ρ ≤ ‖z - z₀‖ ∧ 0 ≤ barrier Z z₀ η z}
  have hterm (z : ℂ) (hz : z ∈ K) : ∀ p ∈ Z.insertNone, 1 / 4 ≤ ratio z₀ p z ^ η := fun p hp => by
    linarith [hle z hz.1 p hp, hz.2]
  have hKZ : K ⊆ (↑Z)ᶜ := fun z hz h => by
    have := hterm z hz (some z) (by simpa using h)
    norm_num [ratio, hη.ne'] at this
  have hK : IsCompact K := by
    refine (isCompact_closedBall z₀ (4 ^ η⁻¹)).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed (isClosed_le (by fun_prop) (by fun_prop)) isClosed_Ici)
      fun z hz => ?_
    have h := hterm z hz none (by simp)
    have hpos := hρ.trans_le hz.1
    rw [ratio, Option.elim_none, norm_one, Real.div_rpow zero_le_one hpos.le, Real.one_rpow] at h
    rw [mem_closedBall_iff_norm, Real.le_rpow_inv_iff_of_pos hpos.le (by norm_num) hη]
    exact le_of_one_div_le_one_div (by norm_num) h
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨z₁, h₁, by linarith⟩
    ((hcont.mono fun _ h => h.1).div (hu.continuousOn.mono hKZ) fun z _ => (hu.pos z).ne')
  obtain ⟨m, hm, hmz, hmu⟩ : ∃ m, 0 ≤ m ∧ m * u z = barrier Z z₀ η z ∧
      ∀ v, ρ ≤ ‖v - z₀‖ → barrier Z z₀ η v ≤ m * u v := by
    have hm := div_nonneg hz.2 (hu.pos z).le
    refine ⟨_, hm, div_mul_cancel₀ _ (hu.pos z).ne', fun v hv => ?_⟩
    rcases le_total 0 (barrier Z z₀ η v) with h | h
    exacts [(div_le_iff₀ (hu.pos v)).1 (hmax ⟨hv, h⟩), h.trans (mul_nonneg hm (hu.pos v).le)]
  have hβ : barrier Z z₀ η z ≤ 1 / 2 + κ := by
    linarith [hle z hz.1 none (by simp), hup z hz.1 none (by simp)]
  refine ⟨z, le_of_not_gt fun hfar => ?_, ?_⟩
  · obtain ⟨R, hR, hR₀, hRZ, hgain⟩ := exists_barrier_add_le hη.le (hKZ hz) (hne hz.1) (hterm z hz)
    have hr := half_pos hR
    have hout : ∀ v ∈ sphere z (R / 2), ρ ≤ ‖v - z₀‖ := fun v hv => by
      linarith [mem_sphere_iff_norm.1 hv, norm_sub_rev v z,
        norm_sub_le_norm_sub_add_norm_sub z v z₀]
    have hc : ContinuousOn u (sphere z (R / 2)) := hu.continuousOn.mono fun v hv =>
      notMem_of_mem_ball hRZ v (sphere_subset_ball (half_lt_self hR) hv)
    have h := Real.circleAverage_mono ((hcont.mono hout).circleIntegrable hr.le)
      (f₂ := m • u) ((hc.const_smul m).circleIntegrable hr.le)
      fun v hv => hmu v (hout v (abs_of_pos hr ▸ hv))
    rw [Real.circleAverage_smul, smul_eq_mul] at h
    grw [(hu.disc z R hR (notMem_of_mem_ball hRZ)).circleAverage_le, mul_left_comm, hmz] at h
    nlinarith
  · have h := hmu z₁ h₁
    refine le_of_mul_le_mul_left ?_ (pos_of_mul_pos_left (by linarith : 0 < m * u z₁) (hu.pos _).le)
    rw [mul_left_comm, hmz]
    nlinarith [sq_nonneg κ]

theorem exists_near_le_of_size (hu : IsAlmostSuperharmonicOff Z L (N ^ 14)⁻¹ u) (hN : 4 ≤ N)
    (hZ : Z.card + 1 ≤ N) (h₀ : ∀ a ∈ Z, ‖z₀ - a‖ ≤ exp N) (h₁ : ∀ a ∈ Z, (exp N)⁻¹ ≤ ‖z₁ - a‖)
    (h₁₀ : ‖z₁ - z₀‖ ≤ exp N) :
    ∃ z, ‖z - z₀‖ ≤ 2 * (exp N ^ 2)⁻¹ ∧ (1 - 4 * N⁻¹) * u z ≤ u z₁ := by
  have hN₀ : 0 < N := by linarith
  have hM : 2 ≤ exp N := by linarith [Real.add_one_le_exp N]
  have hε : 0 < (N ^ 2)⁻¹ := by positivity
  refine hu.exists_near_le (η := (8 * N ^ 3)⁻¹) (ε := (N ^ 2)⁻¹) (by positivity) (by positivity)
    (by positivity) ?_ hε.le ?_ ?_ (fun z hz p hp => ?_) fun hz p hp => ?_
  · field_simp
    linarith [pow_le_pow_left₀ (by norm_num) hN 8]
  · field_simp
    exact hZ
  · rw [one_div]
    gcongr
  · have hpos : 0 < ‖z - z₀‖ := lt_of_lt_of_le (by positivity) hz
    have h : ‖p.elim 1 (z - ·)‖ ≤ ‖z - z₀‖ + exp N := by
      cases p with
      | none => rw [Option.elim_none, norm_one]; linarith
      | some a =>
        rw [Option.elim_some]
        linarith [norm_sub_le_norm_sub_add_norm_sub z z₀ a, h₀ a (by simpa using hp)]
    have hle : ratio z₀ p z ≤ exp N ^ 4 := by
      grw [ratio, h, add_div, div_self hpos.ne', ← hz, div_inv_eq_mul]
      nlinarith [pow_le_pow_left₀ (by norm_num) hM 3]
    have hε₁ : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have habs := abs_of_pos (half_pos hε)
    calc _ ≤ (exp N ^ 4) ^ (8 * N ^ 3)⁻¹ := Real.rpow_le_rpow (ratio_nonneg ..) hle (by positivity)
      _ = exp ((N ^ 2)⁻¹ / 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_mul]
        congr 1
        field_simp
        norm_num
      _ ≤ _ := by
        linarith [le_of_abs_le (Real.abs_exp_sub_one_le (x := (N ^ 2)⁻¹ / 2) (by linarith))]
  · have hpos : 0 < ‖z₁ - z₀‖ := lt_of_lt_of_le (by positivity) hz
    have h : (exp N)⁻¹ ≤ ‖p.elim 1 (z₁ - ·)‖ := by
      cases p with
      | none => simpa using inv_le_one_of_one_le₀ (one_le_two.trans hM)
      | some a => exact h₁ a (by simpa using hp)
    calc _ ≤ exp (-(N ^ 2)⁻¹ / 4) := by linarith [Real.add_one_le_exp (-(N ^ 2)⁻¹ / 4)]
      _ = ((exp N)⁻¹ / exp N) ^ (8 * N ^ 3)⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_sub, ← Real.exp_mul]
        congr 1
        field_simp
        norm_num
      _ ≤ _ := by
        unfold ratio
        gcongr

theorem sub_le (hu : IsAlmostSuperharmonicOff Z L (N ^ 14)⁻¹ u) (hL : 0 ≤ L) (hN : 4 ≤ N)
    (hZ : Z.card + 1 ≤ N) (h₀ : ∀ a ∈ Z, ‖z₀ - a‖ ≤ exp N) (h₀' : ∀ a ∈ Z, (exp N)⁻¹ ≤ ‖z₀ - a‖)
    (h₁ : ∀ a ∈ Z, (exp N)⁻¹ ≤ ‖z₁ - a‖) (h₁₀ : ‖z₁ - z₀‖ ≤ exp N) :
    u z₀ - u z₁ ≤ (2 * L + 4) / N * u z₀ := by
  have hN₀ : 0 < N := by linarith
  have hM : N ≤ exp N := by linarith [Real.add_one_le_exp N]
  obtain ⟨z, hz, hle⟩ := hu.exists_near_le_of_size hN hZ h₀ h₁ h₁₀
  have hlip := (hu.disc z₀ _ (by positivity) (notMem_of_mem_ball h₀')).abs_log_sub_le z
    (mem_closedBall_iff_norm.2 (hz.trans (by field_simp; linarith)))
  have hsmall : L * ‖z - z₀‖ / (exp N)⁻¹ ≤ 2 * L / N := by
    grw [hz]
    field_simp
    gcongr
  have hpos := hu.pos z₀
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hu.pos z) hpos)
  rw [Real.log_div (hu.pos z).ne' hpos.ne'] at hlog
  have h : (1 - 2 * L / N) * u z₀ ≤ u z := (le_div_iff₀ hpos).1 (by linarith [neg_le_of_abs_le hlip])
  have hκ : 0 ≤ 1 - 4 * N⁻¹ := sub_nonneg.2 ((div_le_one hN₀).2 hN)
  have hprod : 0 ≤ 4 * N⁻¹ * (2 * L / N) * u z₀ := by positivity
  linear_combination hle + mul_le_mul_of_nonneg_left h hκ + hprod

end IsAlmostSuperharmonicOff
end MainClauses.AnabelianReciprocity.ProP.Index.Harnack
