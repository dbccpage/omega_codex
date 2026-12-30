import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix

namespace MumfordTateTateForms.LG

section BFourHelpers

open MeasureTheory Set UnitAddTorus

noncomputable def bFourPhi {d : ℕ} (m : Fin d → ℤ) (F : (Fin d → ℂ) → ℂ) (v : Fin d → ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * I * ∑ i, (m i : ℂ) * v i) * F v

theorem bFourPhi_norm {d : ℕ} (m : Fin d → ℤ) (F : (Fin d → ℂ) → ℂ) (v : Fin d → ℂ) :
    ‖bFourPhi m F v‖ = Real.exp (-(2 * Real.pi * ∑ i, (m i : ℝ) * (v i).im)) * ‖F v‖ := by
  unfold bFourPhi
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum, Finset.mul_sum]

theorem bFourPhi_per {d : ℕ} (m : Fin d → ℤ) (F : (Fin d → ℂ) → ℂ)
    (hper : ∀ x (l : Fin d → ℤ), F (x + zc l) = F x) (v : Fin d → ℂ) (l : Fin d → ℤ) :
    bFourPhi m F (v + zc l) = bFourPhi m F v := by
  unfold bFourPhi
  rw [hper]
  congr 1
  have h : (2 * (Real.pi : ℂ) * I * ∑ i, (m i : ℂ) * (v + zc l) i) =
      2 * Real.pi * I * ∑ i, (m i : ℂ) * v i + ((∑ i, m i * l i : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [Pi.add_apply, zc, mul_add, Finset.sum_add_distrib]
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem bFourPhi_diff {d : ℕ} (m : Fin d → ℤ) (F : (Fin d → ℂ) → ℂ) (hF : Differentiable ℂ F) :
    Differentiable ℂ (bFourPhi m F) := by
  unfold bFourPhi
  fun_prop

theorem bFourPhi_real {d : ℕ} (m : Fin d → ℤ) (F : (Fin d → ℂ) → ℂ) (B : ℝ)
    (hB : ∀ x, (∀ i, |(x i).im| ≤ 1) → ‖F x‖ ≤ B) (x : Fin d → ℝ) :
    ‖bFourPhi m F (rc x)‖ ≤ B := by
  rw [bFourPhi_norm]
  have h1 : ∀ i, (rc x i).im = 0 := fun i => by simp [rc]
  simp only [h1, mul_zero, Finset.sum_const_zero, neg_zero, Real.exp_zero, one_mul]
  exact hB _ fun i => by simp [h1]

theorem norm_circle_character_eq_one (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  have h : (2 * (Real.pi : ℂ) * I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem bFour_mFourier {d : ℕ} (m : Fin d → ℤ) (x : Fin d → ℝ) :
    mFourier m (fun i => (x i : UnitAddCircle)) = ee (∑ i, (m i : ℝ) * x i) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ee]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem character_mul_eq_fourier_integrand {d : ℕ} (m : Fin d → ℤ) (F : (Fin d → ℂ) → ℂ) (x : Fin d → ℝ) :
    ee (∑ i, (m i : ℝ) * x i) * F (rc x) = bFourPhi m F (rc x) := by
  unfold ee bFourPhi
  congr 2
  push_cast
  simp [rc]

theorem bFour_isOpenQuotientMap {d : ℕ} :
    IsOpenQuotientMap (fun (x : Fin d → ℝ) (i : Fin d) => (x i : UnitAddCircle)) := by
  refine ⟨fun y => ⟨fun i => (AddCircle.equivIco 1 0 (y i) : ℝ), by funext i; simp⟩, ?_, ?_⟩
  · exact continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
  · exact IsOpenMap.piMap (f := fun _ : Fin d => ((↑) : ℝ → UnitAddCircle))
      (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

noncomputable def torusFunctionOfRepresentatives {d : ℕ} (F : (Fin d → ℂ) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  fun y => F (rc fun i => (AddCircle.equivIco 1 0 (y i) : ℝ))

theorem torusFunctionOfRepresentatives_coe {d : ℕ} (F : (Fin d → ℂ) → ℂ) (hper : ∀ x (l : Fin d → ℤ), F (x + zc l) = F x)
    (x : Fin d → ℝ) : torusFunctionOfRepresentatives F (fun i => (x i : UnitAddCircle)) = F (rc x) := by
  have h : ∀ i, ∃ k : ℤ, (AddCircle.equivIco 1 0 (x i : UnitAddCircle) : ℝ) = x i + k := by
    intro i
    have h1 : (((AddCircle.equivIco 1 0 (x i : UnitAddCircle) : ℝ)) : UnitAddCircle) =
        (x i : UnitAddCircle) := AddCircle.coe_equivIco
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h1)
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    push_cast
    linarith
  choose l hl using h
  unfold torusFunctionOfRepresentatives
  have h2 : (rc fun i => (AddCircle.equivIco 1 0 (x i : UnitAddCircle) : ℝ)) = rc x + zc l := by
    funext i
    simp only [rc, zc, Pi.add_apply, hl i]
    push_cast
    ring
  rw [h2, hper]

theorem continuous_torusFunctionOfRepresentatives {d : ℕ} (F : (Fin d → ℂ) → ℂ) (hF : Continuous F)
    (hper : ∀ x (l : Fin d → ℤ), F (x + zc l) = F x) : Continuous (torusFunctionOfRepresentatives F) := by
  rw [← (bFour_isOpenQuotientMap (d := d)).continuous_comp_iff]
  have h : torusFunctionOfRepresentatives F ∘ (fun (x : Fin d → ℝ) (i : Fin d) => (x i : UnitAddCircle)) =
      fun x => F (rc x) := funext fun x => torusFunctionOfRepresentatives_coe F hper x
  rw [h]
  exact hF.comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

theorem bFour_summable {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun m : Fin d → ℤ => Real.exp (-c * ∑ i, |(m i : ℝ)|) := by
  classical
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -c < 0 by linarith)
    simpa [hr] using h
  set gg : ℤ → ℝ := fun k => r ^ k.natAbs with hgg
  have hg0 : ∀ k, 0 ≤ gg k := fun k => pow_nonneg hr0 _
  have hgs : Summable gg := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa [hgg] using summable_geometric_of_lt_one hr0 hr1
    · simpa [hgg] using summable_geometric_of_lt_one hr0 hr1
  have heq : (fun m : Fin d → ℤ => Real.exp (-c * ∑ i, |(m i : ℝ)|)) = fun m => ∏ i, gg (m i) := by
    funext m
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hgg, hr]
    rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]
    ring_nf
  rw [heq]
  refine summable_of_sum_le (c := (∑' k, gg k) ^ d) (fun m => Finset.prod_nonneg fun i _ => hg0 _)
    fun u => ?_
  set t : Finset ℤ := u.biUnion fun m => Finset.univ.image m
  have hsub : u ⊆ Fintype.piFinset fun _ => t := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  calc ∑ m ∈ u, ∏ i, gg (m i) ≤ ∑ m ∈ Fintype.piFinset (fun _ : Fin d => t), ∏ i, gg (m i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => Finset.prod_nonneg fun i _ => hg0 _
    _ = ∏ _i : Fin d, ∑ k ∈ t, gg k := (Finset.prod_univ_sum (fun _ => t) fun _ k => gg k).symm
    _ = (∑ k ∈ t, gg k) ^ d := by simp
    _ ≤ (∑' k, gg k) ^ d :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hg0 k) (hgs.sum_le_tsum t fun k _ => hg0 k) d

theorem bFour_rect (h : ℂ → ℂ) (hd : Differentiable ℂ h) (hp : ∀ z, h (z + 1) = h z) (s : ℝ) :
    ∫ t : ℝ in (0:ℝ)..1, h t = ∫ t : ℝ in (0:ℝ)..1, h (t + s * I) := by
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h 0 (1 + s * I)
    hd.differentiableOn
  have e1 : (1 + (s : ℂ) * I).re = 1 := by simp
  have e2 : (1 + (s : ℂ) * I).im = s := by simp
  rw [e1, e2] at H
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero, zero_add,
    Complex.ofReal_one, smul_eq_mul] at H
  have hv : (∫ y : ℝ in (0:ℝ)..s, h (1 + y * I)) = ∫ y : ℝ in (0:ℝ)..s, h (y * I) := by
    congr 1
    funext y
    rw [add_comm, hp]
  rw [hv] at H
  linear_combination H

end BFourHelpers

end MumfordTateTateForms.LG
