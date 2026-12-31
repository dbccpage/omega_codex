import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

section Field

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem norm_le_of_norm_sub_le_mul_norm {δ : ℝ} (hδ : δ ≤ 1) {u a : F} (h : ‖u - a‖ ≤ δ * ‖a‖) : ‖u‖ ≤ ‖a‖ := by
  have e : u = a + (u - a) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (h.trans ?_))
  exact mul_le_of_le_one_left (norm_nonneg _) hδ

theorem norm_mul_sub_mul_le_mul_norm {δ : ℝ} (hδ : δ ≤ 1) {u a v b : F} (h1 : ‖u - a‖ ≤ δ * ‖a‖)
    (h2 : ‖v - b‖ ≤ δ * ‖b‖) : ‖u * v - a * b‖ ≤ δ * ‖a * b‖ := by
  have e : u * v - a * b = (u - a) * v + a * (v - b) := by ring
  rw [e, norm_mul a b]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    calc ‖u - a‖ * ‖v‖ ≤ (δ * ‖a‖) * ‖b‖ :=
          mul_le_mul h1 (norm_le_of_norm_sub_le_mul_norm hδ h2) (norm_nonneg _)
            (le_trans (norm_nonneg _) h1)
      _ = δ * (‖a‖ * ‖b‖) := by ring
  · rw [norm_mul]
    calc ‖a‖ * ‖v - b‖ ≤ ‖a‖ * (δ * ‖b‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = δ * (‖a‖ * ‖b‖) := by ring

theorem norm_pow_sub_pow_le_mul_norm {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) {u a : F} (h : ‖u - a‖ ≤ δ * ‖a‖)
    (n : ℕ) : ‖u ^ n - a ^ n‖ ≤ δ * ‖a ^ n‖ := by
  induction n with
  | zero => simp only [pow_zero, sub_self, norm_zero]; positivity
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul_le_mul_norm hδ ih h

end Field

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def hasRelSharpApprox (TP : PreTiltData p Cb) (H : Subgroup (baseGaloisGroup p)) : Prop :=
  ∀ y : ℂ_[p], isFixedBySubgroup p H y →
    ∃ x : Cb, isFixedBySubgroup p H x ∧ ‖TP.sharp x - y‖ ≤ (Real.sqrt p)⁻¹ * ‖y‖

theorem preTiltData_sharp_zero (TP : PreTiltData p Cb) : TP.sharp 0 = 0 := by
  have h := TP.sharp_norm 0
  rw [norm_zero] at h
  exact norm_eq_zero.1 h

theorem sharp_inv (TP : PreTiltData p Cb) (x : Cb) : TP.sharp x⁻¹ = (TP.sharp x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, preTiltData_sharp_zero, inv_zero]
  · have h : TP.sharp x * TP.sharp x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    exact (inv_eq_of_mul_eq_one_right h).symm

theorem sharp_fix (TP : PreTiltData p Cb) {H : Subgroup (baseGaloisGroup p)} {x : Cb}
    (hx : isFixedBySubgroup p H x) : isFixedBySubgroup p H (TP.sharp x) :=
  fun σ hσ => by
    have h := TP.sharp_equiv σ x
    rw [hx σ hσ] at h
    exact h.symm

theorem norm_sharp_sum_sub_sum_le (TP : PreTiltData p Cb) {ι : Type} (s : Finset ι) (f : ι → Cb)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖TP.sharp (∑ i ∈ s, f i) - ∑ i ∈ s, TP.sharp (f i)‖ ≤ (p : ℝ)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, preTiltData_sharp_zero, sub_zero, norm_zero]; positivity
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ‖∑ i ∈ s, f i‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      zero_le_one (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 := TP.sharp_add (f a) (∑ i ∈ s, f i) (hf a (Finset.mem_insert_self a s)) hs
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have e : TP.sharp (f a + ∑ i ∈ s, f i) - (TP.sharp (f a) + ∑ i ∈ s, TP.sharp (f i)) =
        (TP.sharp (f a + ∑ i ∈ s, f i) - TP.sharp (f a) - TP.sharp (∑ i ∈ s, f i)) +
        (TP.sharp (∑ i ∈ s, f i) - ∑ i ∈ s, TP.sharp (f i)) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem sharp_sum_sc (TP : PreTiltData p Cb) {ι : Type} (s : Finset ι) (f : ι → Cb)
    (z : Cb) (hz : z ≠ 0) (hf : ∀ i ∈ s, ‖f i‖ ≤ ‖z‖) :
    ‖TP.sharp (∑ i ∈ s, f i) - ∑ i ∈ s, TP.sharp (f i)‖ ≤ ‖z‖ * (p : ℝ)⁻¹ := by
  have e : ∀ i, f i = z * (f i / z) := fun i => by field_simp
  have key := norm_sharp_sum_sub_sum_le TP s (fun i => f i / z) (fun i hi => by
    rw [norm_div, div_le_one (norm_pos_iff.2 hz)]; exact hf i hi)
  have e1 : ∑ i ∈ s, f i = z * ∑ i ∈ s, f i / z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => e i)
  have e2 : ∑ i ∈ s, TP.sharp (f i) = TP.sharp z * ∑ i ∈ s, TP.sharp (f i / z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [← map_mul, ← e])
  rw [e1, map_mul, e2, ← mul_sub, norm_mul, TP.sharp_norm]
  exact mul_le_mul_of_nonneg_left key (norm_nonneg _)

theorem isFixedBySubgroup_eps_sub_one (TP : PreTiltData p Cb) (n : ℕ) :
    isFixedBySubgroup p (cyclotomicCharKer p) (TP.eps n - 1) := by
  intro σ hσ
  have h1 : inertiaCyclotomicChar p σ = 1 := MonoidHom.mem_ker.1 hσ
  have h := TP.eps_act σ n 1 (by rw [h1]; simp)
  rw [smul_sub, smul_one, h, pow_one]

theorem eps_pow_p2 (TP : PreTiltData p Cb) : TP.eps 2 ^ (p ^ 2) = TP.eps 0 := by
  rw [sq, pow_mul, TP.eps_pow 1, TP.eps_pow 0]

theorem norm_eps_two_sub_one_bounds (TP : PreTiltData p Cb) :
    (p : ℝ)⁻¹ ≤ ‖TP.eps 2 - 1‖ ^ 2 ∧ ‖TP.eps 2 - 1‖ < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hq : ‖TP.eps 2 - 1‖ ^ (p ^ 2) = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) := by
    rw [← norm_pow, sub_pow_char_pow, one_pow, eps_pow_p2, TP.norm_eps_sub_one]
  set q := ‖TP.eps 2 - 1‖ with hqdef
  have hp2n : p ^ 2 ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hρ1 : (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg hp1
    have : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hp2n, ← pow_mul, mul_comm,
      pow_mul, hq]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hp1.le
    have hd : (p : ℝ) / ((p : ℝ) - 1) ≤ ((p ^ 2 : ℕ) : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      push_cast
      nlinarith
    push_cast at hd ⊢
    linarith
  · by_contra h
    push Not at h
    have : (1 : ℝ) ≤ q ^ (p ^ 2) := one_le_pow₀ h
    linarith

theorem exists_fixed_norm_between_sqrt_mul (TP : PreTiltData p Cb) {r : ℝ} (hr : 0 < r) :
    ∃ z : Cb, isFixedBySubgroup p (cyclotomicCharKer p) z ∧ r ≤ ‖z‖ ∧ ‖z‖ ≤ Real.sqrt p * r := by
  obtain ⟨hq2, hq1⟩ := norm_eps_two_sub_one_bounds TP
  set e := TP.eps 2 - 1 with hedef
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hq0 : 0 < ‖e‖ := by
    by_contra h
    have h0 : ‖e‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0] at hq2
    have : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
    nlinarith
  have he0 : e ≠ 0 := norm_pos_iff.1 hq0
  set b := ‖e‖⁻¹ with hb
  have hb1 : 1 < b := by rw [hb]; exact one_lt_inv₀ hq0 |>.2 hq1
  have hbp : b ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by positivity) hp0.le, hb, inv_pow]
    rw [inv_le_comm₀ (by positivity) hp0]
    exact hq2
  obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (K := ℝ) hr hb1
  have hn1 := hn.1
  have hn2 := hn.2
  refine ⟨e ^ (-(n + 1)), ?_, ?_, ?_⟩
  · intro σ hσ
    have h := isFixedBySubgroup_eps_sub_one TP 2 σ hσ
    show (MulSemiringAction.toRingHom (baseGaloisGroup p) Cb σ) (e ^ (-(n + 1))) = _
    rw [map_zpow₀]
    exact congrArg (· ^ (-(n + 1))) h
  · rw [norm_zpow, zpow_neg, ← inv_zpow, ← hb]
    exact hn2.le
  · rw [norm_zpow, zpow_neg, ← inv_zpow, ← hb, zpow_add_one₀ (by positivity), mul_comm]
    exact mul_le_mul hbp hn1 (by positivity) (Real.sqrt_nonneg _)

theorem rel_of_P (TP : PreTiltData p Cb) {H : Subgroup (baseGaloisGroup p)}
    (hH : H ≤ cyclotomicCharKer p) (hP : hasSharpApproxModP TP H) : hasRelSharpApprox TP H := by
  intro y hy
  by_cases hy0 : y = 0
  · refine ⟨0, fun σ _ => smul_zero σ, ?_⟩
    rw [preTiltData_sharp_zero, hy0, sub_zero, norm_zero, mul_zero]
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨z, hz, hz1, hz2⟩ := exists_fixed_norm_between_sqrt_mul TP hr
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz1; linarith
  have hsz : ‖TP.sharp z‖ = ‖z‖ := TP.sharp_norm z
  have hsz0 : TP.sharp z ≠ 0 := by
    intro h; rw [h, norm_zero] at hsz; exact hz0 (norm_eq_zero.1 hsz.symm)
  have hfy : isFixedBySubgroup p H (y / TP.sharp z) := by
    intro σ hσ
    have h1 := sharp_fix TP hz σ (hH hσ)
    rw [smul_div₀', hy σ hσ, h1]
  obtain ⟨x', hx', hx'1, hx'2⟩ := hP (y / TP.sharp z) hfy (by
    rw [norm_div, hsz, div_le_one (norm_pos_iff.2 hz0)]; exact hz1)
  refine ⟨x' * z, fun σ hσ => by rw [smul_mul', hx' σ hσ, hz σ (hH hσ)], ?_⟩
  have e : TP.sharp (x' * z) - y = -((y / TP.sharp z - TP.sharp x') * TP.sharp z) := by
    rw [map_mul]; field_simp; ring
  rw [e, norm_neg, norm_mul, hsz]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  calc ‖y / TP.sharp z - TP.sharp x'‖ * ‖z‖ ≤ (p : ℝ)⁻¹ * (Real.sqrt p * ‖y‖) :=
        mul_le_mul hx'2 hz2 (norm_nonneg _) (by positivity)
    _ = (Real.sqrt p)⁻¹ * ‖y‖ := by
        have hpinv : (p : ℝ)⁻¹ = (Real.sqrt p)⁻¹ * (Real.sqrt p)⁻¹ := by rw [← mul_inv, hsq]
        rw [hpinv, mul_assoc, ← mul_assoc (Real.sqrt p)⁻¹ (Real.sqrt p), inv_mul_cancel₀ hs0.ne',
          one_mul]

theorem hasSharpApproxModP_of_rel (TP : PreTiltData p Cb) {H : Subgroup (baseGaloisGroup p)}
    (hR : hasRelSharpApprox TP H) : hasSharpApproxModP TP H := by
  intro y hy hy1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hs1 : (Real.sqrt p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hp1)
  have hs0 : 0 ≤ (Real.sqrt p)⁻¹ := by positivity
  have hsq : (Real.sqrt p)⁻¹ * (Real.sqrt p)⁻¹ = (p : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hp0.le]
  obtain ⟨x1, hx1, h1⟩ := hR y hy
  have hn1 : ‖x1‖ ≤ 1 := by
    rw [← TP.sharp_norm]; exact (norm_le_of_norm_sub_le_mul_norm hs1 h1).trans hy1
  set z := y - TP.sharp x1 with hzdef
  have hz : isFixedBySubgroup p H z := by
    intro σ hσ; rw [hzdef, smul_sub, hy σ hσ, sharp_fix TP hx1 σ hσ]
  have hzn : ‖z‖ ≤ (Real.sqrt p)⁻¹ := by
    rw [hzdef, norm_sub_rev]
    exact h1.trans (mul_le_of_le_one_right hs0 hy1)
  obtain ⟨x2, hx2, h2⟩ := hR z hz
  have hn2 : ‖x2‖ ≤ 1 := by
    rw [← TP.sharp_norm]; exact (norm_le_of_norm_sub_le_mul_norm hs1 h2).trans (hzn.trans hs1)
  refine ⟨x1 + x2, fun σ hσ => by rw [smul_add, hx1 σ hσ, hx2 σ hσ], ?_, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn1 hn2)
  · have e : y - TP.sharp (x1 + x2) = -(TP.sharp x2 - z) +
        -(TP.sharp (x1 + x2) - TP.sharp x1 - TP.sharp x2) := by rw [hzdef]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    swap
    · rw [norm_neg]; exact TP.sharp_add _ _ hn1 hn2
    rw [norm_neg]
    calc _ ≤ (Real.sqrt p)⁻¹ * ‖z‖ := h2
      _ ≤ (Real.sqrt p)⁻¹ * (Real.sqrt p)⁻¹ := mul_le_mul_of_nonneg_left hzn hs0
      _ = _ := hsq

theorem hasSharpApproxModP_bot (TP : PreTiltData p Cb) : hasSharpApproxModP TP ⊥ := by
  intro y _ hy1
  obtain ⟨x, hx1, hx2⟩ := TP.sharp_lift y hy1
  refine ⟨x, fun σ hσ => by rw [Subgroup.mem_bot.1 hσ, one_smul], hx1, ?_⟩
  rw [norm_sub_rev]; exact hx2

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
