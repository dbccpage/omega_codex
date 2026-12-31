import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.WronskianIdentity

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r : ℝ}

local notation "D" => PowerSeries.derivative (R := CC)

theorem fn_key (hr : 0 < r) {F g : PowerSeries CC} (hF : Conv r F) (hg : Conv r g) (hF0 : F ≠ 0)
    (hg0 : g ≠ 0) {μ : CC} (hW : g * D F - F * D g = PowerSeries.C μ * (F * g)) (k : ℕ) :
    ‖μ‖ ^ k * r ^ k ≤ ‖((k.factorial : ℕ) : CC)‖ := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  have hexp := fn_A_exp μ F k
  rw [Finset.sum_range_succ'] at hexp
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Function.iterate_zero, id] at hexp
  set S := ∑ m ∈ Finset.range k,
    PowerSeries.C (((k.choose (m + 1) : ℕ) : CC) * (-μ) ^ (k - (m + 1))) * D^[m + 1] F with hSdef
  have hid := fn_A_id hg0 hW k
  rw [hexp] at hid
  have hmain : PowerSeries.C ((-μ) ^ k) * (g * F) = F * D^[k] g + -(g * S) := by rw [← hid]; ring
  have hFp := discGaussNorm_pos hr hF hF0
  have hgp := discGaussNorm_pos hr hg hg0
  have hrk0 := pow_pos hr k
  have hS : Conv r S := fn_conv_sum hr.le _ _ fun m _ =>
    fn_conv_mul hr.le (fn_conv_C _) (fn_conv_iter hr hF _)
  have hb1 : discGaussNorm₂ r (F * D^[k] g) * r ^ k ≤ ‖((k.factorial : ℕ) : CC)‖ * (discGaussNorm₂ r F * discGaussNorm₂ r g) := by
    rw [discGaussNorm_mul hr hF (fn_conv_iter hr hg k)]
    have := discGaussNorm_iterate_derivative hr hg k
    calc discGaussNorm₂ r F * discGaussNorm₂ r (D^[k] g) * r ^ k = discGaussNorm₂ r F * (discGaussNorm₂ r (D^[k] g) * r ^ k) := by ring
      _ ≤ discGaussNorm₂ r F * (‖((k.factorial : ℕ) : CC)‖ * discGaussNorm₂ r g) := mul_le_mul_of_nonneg_left this hFp.le
      _ = _ := by ring
  have hterm : ∀ m ∈ Finset.range k, discGaussNorm₂ r (PowerSeries.C (((k.choose (m + 1) : ℕ) : CC) * (-μ) ^ (k - (m + 1))) *
      D^[m + 1] F) * r ^ k ≤ ‖((k.factorial : ℕ) : CC)‖ * discGaussNorm₂ r F := by
    intro m hm
    have hm' : m + 1 ≤ k := Finset.mem_range.mp hm
    rw [discGaussNorm_C_mul hr.le, norm_mul, norm_pow, norm_neg]
    have IH' := IH (k - (m + 1)) (by omega)
    have hD := discGaussNorm_iterate_derivative hr hF (m + 1)
    have hfac : ‖(((k.choose (m + 1)) : ℕ) : CC)‖ * ‖(((m + 1).factorial : ℕ) : CC)‖ *
        ‖(((k - (m + 1)).factorial : ℕ) : CC)‖ = ‖((k.factorial : ℕ) : CC)‖ := by
      rw [← norm_mul, ← norm_mul, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hm']
    have hrk : r ^ k = r ^ (k - (m + 1)) * r ^ (m + 1) := by rw [← pow_add]; congr 1; omega
    calc ‖(((k.choose (m + 1)) : ℕ) : CC)‖ * ‖μ‖ ^ (k - (m + 1)) * discGaussNorm₂ r (D^[m + 1] F) * r ^ k
        = ‖(((k.choose (m + 1)) : ℕ) : CC)‖ * (‖μ‖ ^ (k - (m + 1)) * r ^ (k - (m + 1))) *
          (discGaussNorm₂ r (D^[m + 1] F) * r ^ (m + 1)) := by rw [hrk]; ring
      _ ≤ ‖(((k.choose (m + 1)) : ℕ) : CC)‖ * ‖(((k - (m + 1)).factorial : ℕ) : CC)‖ *
          (‖(((m + 1).factorial : ℕ) : CC)‖ * discGaussNorm₂ r F) := by
          have h0 : 0 ≤ discGaussNorm₂ r (D^[m + 1] F) * r ^ (m + 1) :=
            mul_nonneg (discGaussNorm_nonneg₂ hr.le _) (pow_nonneg hr.le _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left IH' (norm_nonneg _)) hD h0 (by positivity)
      _ = ‖((k.factorial : ℕ) : CC)‖ * discGaussNorm₂ r F := by rw [← hfac]; ring
  have hb2 : discGaussNorm₂ r (g * S) * r ^ k ≤ ‖((k.factorial : ℕ) : CC)‖ * (discGaussNorm₂ r F * discGaussNorm₂ r g) := by
    rw [discGaussNorm_mul hr hg hS]
    have hs : discGaussNorm₂ r S ≤ ‖((k.factorial : ℕ) : CC)‖ * discGaussNorm₂ r F / r ^ k :=
      discGaussNorm_sum_le₂ hr (by positivity) _ _ fun m hm =>
        ⟨fn_conv_mul hr.le (fn_conv_C _) (fn_conv_iter hr hF _), (le_div_iff₀ hrk0).mpr (hterm m hm)⟩
    calc discGaussNorm₂ r g * discGaussNorm₂ r S * r ^ k ≤ discGaussNorm₂ r g * (‖((k.factorial : ℕ) : CC)‖ * discGaussNorm₂ r F / r ^ k) * r ^ k := by
          gcongr
      _ = _ := by field_simp
  have hR : discGaussNorm₂ r (F * D^[k] g + -(g * S)) * r ^ k ≤ ‖((k.factorial : ℕ) : CC)‖ * (discGaussNorm₂ r F * discGaussNorm₂ r g) := by
    have := discGaussNorm_add_le_max₂ hr.le (fn_conv_mul hr.le hF (fn_conv_iter hr hg k)) (fn_conv_neg (fn_conv_mul hr.le hg hS))
    rw [discGaussNorm_neg] at this
    calc _ ≤ max (discGaussNorm₂ r (F * D^[k] g)) (discGaussNorm₂ r (g * S)) * r ^ k := mul_le_mul_of_nonneg_right this hrk0.le
      _ = max (discGaussNorm₂ r (F * D^[k] g) * r ^ k) (discGaussNorm₂ r (g * S) * r ^ k) := max_mul_of_nonneg _ _ hrk0.le
      _ ≤ _ := max_le hb1 hb2
  rw [← hmain, discGaussNorm_C_mul hr.le, discGaussNorm_mul hr hg hF, norm_pow, norm_neg] at hR
  have hpos : 0 < discGaussNorm₂ r F * discGaussNorm₂ r g := mul_pos hFp hgp
  refine le_of_mul_le_mul_right ?_ hpos
  calc ‖μ‖ ^ k * r ^ k * (discGaussNorm₂ r F * discGaussNorm₂ r g) = ‖μ‖ ^ k * (discGaussNorm₂ r g * discGaussNorm₂ r F) * r ^ k := by ring
    _ ≤ _ := hR
end
end AbsoluteGrothendieck.W71.Fn
