import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegralInterchange.ShiftedIntegrand
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Swap
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.GroupExpansionBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem tame_part {nB : ℕ} {a : B.P → ℂ} (h : Tame W c i nB a) (lo hi : ℝ) : Tame W c i nB (part lo hi a) := by
  obtain ⟨m, s, d, u, J, hm, hk, rfl⟩ := h
  refine ⟨m, s, d, u, fun k => J k ∩ Set.Ioc lo hi, hm,
    fun k => ⟨(hk k).1, (hk k).2.1, (hk k).2.2.1.inter Set.ordConnected_Ioc, (hk k).2.2.2⟩, ?_⟩
  funext p
  by_cases h : lo < (nm p : ℝ) ∧ (nm p : ℝ) ≤ hi
  · simp only [part]
    rw [if_pos h]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (nm p : ℝ) ∈ J k
    · rw [if_pos hk, if_pos ⟨hk, h⟩]
    · rw [if_neg hk, if_neg fun h' => hk h'.1]
  · simp only [part]
    rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun k _ => if_neg fun hk => h hk.2

theorem tame_mono {nB nB' : ℕ} {a : B.P → ℂ} (h : Tame W c i nB a) (h' : nB ≤ nB') : Tame W c i nB' a := by
  obtain ⟨m, s, d, u, J, hm, hk, he⟩ := h
  exact ⟨m, s, d, u, J, hm.trans h', hk, he⟩

theorem tame_zero (nB : ℕ) : Tame W c i nB 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun k => k.elim0, by funext p; simp⟩

theorem tame_S (hbar : ∀ p : B.P, pl (bar p) = pl p) {nB : ℕ} {a : B.P → ℂ} (h : Tame W c i nB a) (p : B.P)
    (hp : pl p ∈ W.S) : a p = 0 := by
  obtain ⟨m, s, d, u, J, -, hk, rfl⟩ := h
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs
  · rcases (hk k).2.2.2 with h | h | ⟨π, -, h⟩ <;> simp [h, sh, TowerWithFamilies.φ, TowerWithFamilies.dat, st, off, hp, hbar]
  · rfl

theorem supp_part (lo hi : ℝ) (a : B.P → ℂ) (p : B.P) (h : part lo hi a p ≠ 0) : lo < nm p ∧ (nm p : ℝ) ≤ hi := by
  unfold part at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

theorem continuous_kk_line_and_norm_le (hcut : LabelledConfigurationBounds.CutInt) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun t : ℝ => kk ((σ : ℂ) + t * I)) ∧ ∃ K, ∀ t : ℝ, ‖kk ((σ : ℂ) + t * I)‖ ≤ K * (1 + t ^ 2)⁻¹ := by
  obtain ⟨-, G, hG, -, hkk, hGb⟩ := hcut
  obtain ⟨K, hK⟩ := hGb 2 σ
  have hre : ∀ t : ℝ, ((σ : ℂ) + t * I).re = σ := fun t => by simp
  have hne : ∀ t : ℝ, (σ : ℂ) + t * I ≠ 0 := fun t h => by have := hre t; rw [h] at this; simp at this; linarith
  have he : (fun t : ℝ => kk ((σ : ℂ) + t * I)) = fun t : ℝ => G ((σ : ℂ) + t * I) / ((σ : ℂ) + t * I) := by
    funext t; rw [hkk _ (by rw [hre]; exact hσ)]
  have hal : Continuous fun t : ℝ => (σ : ℂ) + t * I := by fun_prop
  refine ⟨by rw [he]; exact (hG.continuous.comp hal).div hal hne, |K| / σ, fun t => ?_⟩
  rw [show kk ((σ : ℂ) + t * I) = G ((σ : ℂ) + t * I) / ((σ : ℂ) + t * I) from congrFun he t, norm_div]
  have hn : σ ≤ ‖(σ : ℂ) + t * I‖ := by
    have := Complex.re_le_norm ((σ : ℂ) + t * I); rwa [hre] at this
  have hn' : |t| ≤ ‖(σ : ℂ) + t * I‖ := by simpa using Complex.abs_im_le_norm ((σ : ℂ) + t * I)
  have hg := hK ((σ : ℂ) + t * I) (by rw [hre, abs_of_pos hσ])
  have h2 : ‖G ((σ : ℂ) + t * I)‖ ≤ |K| * (1 + t ^ 2)⁻¹ := by
    refine hg.trans (mul_le_mul (le_abs_self K) ?_ (by positivity) (abs_nonneg _))
    rw [Real.rpow_neg (by positivity), show ((2 : ℕ) : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_abs t, abs_nonneg t, norm_nonneg ((σ : ℂ) + t * I)]
  calc ‖G ((σ : ℂ) + t * I)‖ / ‖(σ : ℂ) + t * I‖ ≤ |K| * (1 + t ^ 2)⁻¹ / σ :=
        div_le_div₀ (by positivity) h2 hσ hn
    _ = |K| / σ * (1 + t ^ 2)⁻¹ := by ring

theorem integrable_weight_on_line (hcut : LabelledConfigurationBounds.CutInt) {σ : ℝ} (hσ : 0 < σ) {Y : ℝ} (hY : 0 < Y) (b : B.P → ℂ)
    (hb : (Function.support b).Finite) (hn1 : ∀ p : B.P, 1 ≤ (nm p : ℝ)) (hbar : ∀ p : B.P, nm (bar p) = nm p) (k : ℕ) :
    Continuous (fun t : ℝ => ((Y : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I) *
      pr (sh b ((σ : ℂ) + t * I)) (sh b ((σ : ℂ) + t * I)) ^ k) ∧
    Integrable (fun t : ℝ => ((Y : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I) *
      pr (sh b ((σ : ℂ) + t * I)) (sh b ((σ : ℂ) + t * I)) ^ k) := by
  obtain ⟨hkc, K, hK⟩ := continuous_kk_line_and_norm_le hcut hσ
  have hal : Continuous fun t : ℝ => (σ : ℂ) + t * I := by fun_prop
  have hnm : ∀ p : B.P, (nm p : ℂ) ≠ 0 := fun p => by
    have := hn1 p; exact_mod_cast (show nm p ≠ 0 by intro h; rw [h] at this; norm_num at this)
  have hshf : ∀ u : ℂ, (Function.support (sh b u)).Finite := fun u =>
    hb.subset fun p hp => by simp only [Function.mem_support, sh] at hp ⊢; exact left_ne_zero_of_mul hp
  have hpr : ∀ t : ℝ, pr (sh b ((σ : ℂ) + t * I)) (sh b ((σ : ℂ) + t * I)) =
      ∑ p ∈ hb.toFinset, b p * (nm p : ℂ) ^ (-((σ : ℂ) + t * I)) * (b (bar p) * (nm p : ℂ) ^ (-((σ : ℂ) + t * I))) := by
    intro t
    unfold pr
    rw [tsum_eq_sum (s := hb.toFinset) fun p hp => by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hp; simp [sh, hp]]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [sh, hbar]
  have hprc : Continuous fun t : ℝ => pr (sh b ((σ : ℂ) + t * I)) (sh b ((σ : ℂ) + t * I)) := by
    simp only [hpr]
    exact continuous_finsetSum _ fun p _ => (continuous_const.mul (hal.neg.const_cpow (Or.inl (hnm p)))).mul
      (continuous_const.mul (hal.neg.const_cpow (Or.inl (hnm p))))
  have hc : Continuous (fun t : ℝ => ((Y : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I) *
      pr (sh b ((σ : ℂ) + t * I)) (sh b ((σ : ℂ) + t * I)) ^ k) :=
    ((hal.const_cpow (Or.inl (ofReal_ne_zero.2 hY.ne'))).mul hkc).mul (hprc.pow k)
  refine ⟨hc, ?_⟩
  set Cb := ∑ p ∈ hb.toFinset, ‖b p‖ * ‖b (bar p)‖
  have hcp : ∀ (p : B.P) (t : ℝ), ‖(nm p : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤ 1 := by
    intro p t
    have hpos : (0 : ℝ) < nm p := lt_of_lt_of_le one_pos (hn1 p)
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hpos)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (hn1 p) (by simp; linarith)
  have hprb : ∀ t : ℝ, ‖pr (sh b ((σ : ℂ) + t * I)) (sh b ((σ : ℂ) + t * I))‖ ≤ Cb := by
    intro t
    rw [hpr t]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖b p‖ * ‖(nm p : ℂ) ^ (-((σ : ℂ) + t * I))‖ * (‖b (bar p)‖ * ‖(nm p : ℂ) ^ (-((σ : ℂ) + t * I))‖)
        ≤ ‖b p‖ * 1 * (‖b (bar p)‖ * 1) := by
          gcongr
          · exact hcp p t
          · exact hcp p t
      _ = ‖b p‖ * ‖b (bar p)‖ := by ring
  have hY' : ∀ t : ℝ, ‖((Y : ℝ) : ℂ) ^ ((σ : ℂ) + t * I)‖ = Y ^ σ := by
    intro t; rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp
  refine (integrable_inv_one_add_sq.const_mul (Y ^ σ * K * Cb ^ k)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_mul, norm_pow, hY']
  have hK0 : 0 ≤ K * (1 + t ^ 2)⁻¹ := (norm_nonneg _).trans (hK t)
  calc Y ^ σ * ‖kk ((σ : ℂ) + t * I)‖ * ‖pr (sh b ((σ : ℂ) + t * I)) (sh b ((σ : ℂ) + t * I))‖ ^ k
      ≤ Y ^ σ * (K * (1 + t ^ 2)⁻¹) * Cb ^ k :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hK t) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) (hprb t) k) (by positivity) (mul_nonneg (by positivity) hK0)
    _ = Y ^ σ * K * Cb ^ k * (1 + t ^ 2)⁻¹ := by ring

end ArtinGaloisProofs.A6Swap
