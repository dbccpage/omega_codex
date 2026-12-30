import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.SubexponentialGrowth
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.SeparatingCharacteristics

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.H
variable {n : ℕ} (i : Fin (n + 1))

def res {R : Type} (x : Fin ((n + 1) + (n + 1)) → R) : Fin (n + n) → R :=
  Fin.append (fun j => fs x (i.succAbove j)) (fun j => sn x (i.succAbove j))
def ext (y : CharacteristicVector₂ (n + n)) : CharacteristicVector₂ ((n + 1) + (n + 1)) :=
  Fin.append (i.insertNth 0 (fs y) : Fin (n + 1) → Fin 4) (i.insertNth 0 (sn y) : Fin (n + 1) → Fin 4)
def cut (u : Mat ℂ (n + 1)) : Mat ℂ n := u.submatrix i.succAbove i.succAbove
def tm {g : ℕ} (u : Mat ℂ g) (x : Vr g) (l : Fin g → ℤ) : ℂ := exp (Real.pi * I * ((zc l + rc (fs x)) ⬝ᵥ u *ᵥ (zc l + rc (fs x))
    + ((2 : ℂ) • zc l + rc (fs x)) ⬝ᵥ rc (sn x)))

theorem fs_res {R : Type} (x : Fin ((n + 1) + (n + 1)) → R) (j : Fin n) : fs (res i x) j = fs x (i.succAbove j) := by
  rw [fs, res, Fin.append_left]
theorem secondHalf_restrict {R : Type} (x : Fin ((n + 1) + (n + 1)) → R) (j : Fin n) : sn (res i x) j = sn x (i.succAbove j) := by
  rw [sn, res, Fin.append_right]
theorem res_ext (y : CharacteristicVector₂ (n + n)) : res i (ext i y) = y := by
  funext a
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a
  · refine (fs_res i _ j).trans ((Fin.append_left _ _ _).trans ?_)
    rw [Fin.insertNth_apply_succAbove]; rfl
  · refine (secondHalf_restrict i _ j).trans ((Fin.append_right _ _ _).trans ?_)
    rw [Fin.insertNth_apply_succAbove]; rfl
theorem ext_i (y : CharacteristicVector₂ (n + n)) : fs (ext i y) i = 0 := (Fin.append_left _ _ _).trans (Fin.insertNth_apply_same _ _ _)
theorem thetaCharacteristic_restrict (β) : ch (res i β) = res i (ch β) := by
  funext a
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a
  · refine Eq.trans ?_ (fs_res i _ j).symm
    exact congrArg (fun t : Fin 4 => ((t : ℕ) : ℝ) / 4) (fs_res i β j)
  · refine Eq.trans ?_ (secondHalf_restrict i _ j).symm
    exact congrArg (fun t : Fin 4 => ((t : ℕ) : ℝ) / 4) (secondHalf_restrict i β j)
theorem sieg_cut {u} (h : Sieg u) : Sieg (cut i u) :=
  ⟨h.1.submatrix _, h.2.submatrix Fin.succAbove_right_injective⟩

theorem thetaTerm_insertNth_zero_eq (u x) (h : fs x i = 0) (l : Fin n → ℤ) : tm u x (i.insertNth 0 l) = tm (cut i u) (res i x) l := by
  simp only [tm, dotProduct, mulVec, Fin.sum_univ_succAbove _ i, zc, rc, Pi.add_apply, Pi.smul_apply, h, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, fs_res, secondHalf_restrict, cut, submatrix_apply]
  simp

theorem main_part (u) (β : CharacteristicVector₂ ((n + 1) + (n + 1))) : ∑' l, (if (l i : ℝ) + fs (ch β) i = 0 then tm u (ch β) l else 0) =
    if fs β i = 0 then nul (cut i u) (res i β) else 0 := by
  have e : fs (ch β) i = ((fs β i).val : ℝ) / 4 := rfl
  split_ifs with h
  · have h0 : fs (ch β) i = 0 := by rw [e, h]; simp
    rw [← Function.Injective.tsum_eq (g := fun l : Fin n → ℤ => (i.insertNth 0 l : Fin (n + 1) → ℤ)) (Fin.insertNth_right_injective (α := fun _ => ℤ) 0)]
    · simp only [Fin.insertNth_apply_same, h0, thetaTerm_insertNth_zero_eq i u _ h0, ← thetaCharacteristic_restrict]
      simp [nul, thetaConstantWithChar, tm]
    · intro l hl
      have : l i = 0 := by
        by_contra c
        exact hl (by simp [h0, c])
      exact ⟨i.removeNth l, by simp only [← this, Fin.insertNth_self_removeNth]⟩
  · rw [tsum_congr (g := fun _ => 0), tsum_zero]
    intro l
    refine if_neg fun c => h ?_
    have : 4 * l i + ((fs β i).val : ℤ) = 0 := by
      have : (4 : ℝ) * l i + ((fs β i).val : ℝ) = 0 := by rw [e] at c; linarith
      exact_mod_cast this
    have := (fs β i).2
    exact Fin.ext (by simp only [Fin.val_zero]; omega)

theorem red_reg {g C} {u : Mat ℂ g} (h : AH.Red C u) : Reg (C ^ 2 + 1) u := reg_mono_of_le (sq_nonneg C) (by linarith) h.reg

theorem cusp {C} {u : ℕ → Mat ℂ (n + 1)} (h : ∀ k, AH.Red C (u k)) (t : Tendsto (fun k => (u k i i).im) atTop atTop) (β) :
    Tendsto (fun k => nul (u k) β - if fs β i = 0 then nul (cut i (u k)) (res i β) else 0) atTop (𝓝 0) := by
  have H1 : 1 ≤ C ^ 2 + 1 := by nlinarith [sq_nonneg C]
  have s := (gaussian_sum_bound H1 (fs (ch β))).1.summable
  have b : ∀ k l, ‖tm (u k) (ch β) l‖ ≤ _ := fun k l => norm_theta_term_le_prod_gaussianWeight (by linarith) (red_reg (h k)) (fs (ch β)) (sn (ch β)) l
  have b' : ∀ k l (p : Prop) [Decidable p], ‖if p then tm (u k) (ch β) l else 0‖ ≤ _ := fun k l p _ =>
    le_trans (by split_ifs <;> simp) (b k l)
  have e : ∀ k, (nul (u k) β - if fs β i = 0 then nul (cut i (u k)) (res i β) else 0) =
      ∑' l, if (l i : ℝ) + fs (ch β) i ≠ 0 then tm (u k) (ch β) l else 0 := fun k => by
    rw [← main_part, sub_eq_iff_eq_add, ← Summable.tsum_add (s.of_norm_bounded fun l => b' k l _) (s.of_norm_bounded fun l => b' k l _)]
    refine tsum_congr fun l => ?_
    by_cases c : (l i : ℝ) + fs (ch β) i = 0 <;> simp [c, tm]
  simp only [e]
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ => 0) s
    (f := fun k l => if (l i : ℝ) + fs (ch β) i ≠ 0 then tm (u k) (ch β) l else 0) (fun l => ?_) (.of_forall fun k l => b' k l _)
  · simpa using this
  split_ifs with c
  swap
  · exact tendsto_const_nhds
  have C0 : 0 < C := by
    have := (h 0).2.2.1 i
    have p : 0 < (u 0 i i).im := (h 0).1.2.diag_pos (i := i)
    by_contra c
    nlinarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [tm, intVector_add_realVector_eq_shifted l, norm_cexp_quadratic_form _ _ _ (theta_linear_part_im_eq_zero l _ _)]
  refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop Real.pi_pos ?_)
  refine tendsto_atTop_mono (fun k => ?_) ((t.atTop_mul_const (sq_pos_of_ne_zero c)).atTop_div_const C0)
  rw [div_le_iff₀' C0]
  refine le_trans ?_ ((h k).2.2.2.2 _)
  exact Finset.single_le_sum (f := fun j => (u k j j).im * shiftedIntegerVector l (fs (ch β)) j ^ 2)
    (fun j _ => mul_nonneg ((h k).1.2.diag_pos (i := j)).le (sq_nonneg _)) (Finset.mem_univ i)

theorem nul_low {g} (hF : Facts g) (hR : RieRow) {H : ℝ} (hH : 1 ≤ H) : ∃ K : ℝ, ∀ u : Mat ℂ g, Sieg u → Reg H u → 1 ≤ K * ‖nul u‖ ^ 3 := by
  obtain ⟨C, -, hC⟩ := norm_thetaSeries_le_mul_pow g
  refine ⟨Fintype.card (Fin (g + g) → Fin 2) * (C * H ^ g), fun u s r => ?_⟩
  obtain ⟨x, hx⟩ := hF.big u s
  have e := congrArg norm (hR g u s fun _ => x)
  have z : ∀ h : Fin (g + g) → Fin 2, ‖thetaConstantWithChar u (rr 2 (iz h))‖ ≤ ‖nul u‖ := fun h => by
    refine le_of_eq_of_le ?_ (norm_le_pi_norm _ fun a => ⟨2 * h a, by omega⟩)
    unfold nul
    congr 2
    funext a
    simp [rr, iz, ch]; ring
  calc (1 : ℝ) ≤ 2 ^ g * ‖thetaConstantWithChar u x‖ ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hx)
    _ = _ := by rw [← e]; simp
    _ ≤ ∑ _h : Fin (g + g) → Fin 2, C * H ^ g * ‖nul u‖ ^ 3 := norm_sum_le_of_le _ fun h _ => by
      have := hC H u ((1 / 2 : ℝ) • (x + x + x + x) + rr 2 (iz h)) hH r
      have := z h
      simp only [norm_mul, norm_neg_one_zpow_complex, one_mul, Fin.prod_univ_four, norm_translate_apply, hd]
      simp only [cons_val, add_sub_cancel_right, sub_self, smul_zero, zero_add, zero_sub, neg_add_cancel, pow_three', ← mul_assoc]
      have : 0 ≤ C * H ^ g := le_trans (norm_nonneg _) ‹_›
      gcongr
    _ = _ := by simp [mul_assoc]

end MumfordTateTateForms.LG.LevelRing.H
