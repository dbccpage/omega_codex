import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.ArchimedeanIntegrability
section
open Finset
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability.XiExponentBound

theorem cnt {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, ∑ a : Fin (m + 1) with i.val + 1 ≤ a.val, f a = ∑ a, (a.val : ℝ) * f a := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have hb := b.2
  have e : (range m).filter (fun i => i + 1 ≤ b.val) = range b.val := by
    ext x; simp only [mem_filter, mem_range]; omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 ≤ b.val then f b else 0) m, ← Finset.sum_filter, e,
    sum_const, card_range, nsmul_eq_mul]

theorem last_sub_zero_le_four_mul_weighted_sum {m : ℕ} {H : Fin (m + 1) → ℝ} (hH : Monotone H) :
    H (Fin.last m) - H 0 ≤ 4 * ∑ a, ((a.val : ℝ) - m / 2) * H a := by
  set T := ∑ a, ((a.val : ℝ) - m / 2) * H a with hT
  have rv (a : Fin (m + 1)) : ((a.rev.val : ℕ) : ℝ) = m - a.val := by
    have : a.rev.val + a.val = m := by rw [Fin.val_rev]; omega
    have : ((a.rev.val : ℕ) : ℝ) + a.val = m := by exact_mod_cast this
    linarith
  have r1 : T = ∑ a : Fin (m + 1), -((a.val : ℝ) - m / 2) * H a.rev := by
    rw [hT, ← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fin.revPerm_apply, rv]; ring
  have r2 : 2 * T = ∑ a : Fin (m + 1), ((a.val : ℝ) - m / 2) * (H a - H a.rev) := by
    have : 2 * T = T + ∑ a : Fin (m + 1), -((a.val : ℝ) - m / 2) * H a.rev := by rw [← r1]; ring
    rw [this, hT, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have t (a : Fin (m + 1)) : 0 ≤ ((a.val : ℝ) - m / 2) * (H a - H a.rev) := by
    have q := rv a
    rcases le_total a a.rev with h | h
    · have x : (a.val : ℝ) ≤ a.rev.val := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hH h])
    · have x : (a.rev.val : ℝ) ≤ a.val := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith [hH h])
  have s := single_le_sum (f := fun a : Fin (m + 1) => ((a.val : ℝ) - m / 2) * (H a - H a.rev))
    (fun a _ => t a) (mem_univ (Fin.last m))
  simp only [Fin.rev_last, Fin.val_last, ← r2] at s
  have D : 0 ≤ H (Fin.last m) - H 0 := by linarith [hH (Fin.zero_le (Fin.last m))]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : 0 ≤ 2 * T := r2 ▸ sum_nonneg fun a _ => t a
    have e : H (Fin.last 0) = H 0 := rfl
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

theorem expo {m : ℕ} {H l : Fin (m + 1) → ℝ} {lam : Fin m → ℝ} {θ lc : ℝ} (hH : Monotone H) (t0 : 0 ≤ θ) (t1 : θ ≤ 1)
    (h0 : ∑ a, l a = ∑ a, H a)
    (h1 : ∀ i : Fin m, (∑ a : Fin (m + 1) with i.val + 1 ≤ a.val, H a) + lam i ≤
      (∑ a : Fin (m + 1) with i.val + 1 ≤ a.val, l a) + lc)
    (h2 : ∀ c, H 0 ≤ l c) :
    ∑ a : Fin (m + 1), ((m : ℝ) / 2 - a.val) * l a ≤
      (4 * ((m : ℝ) + 1) ^ 2 * θ - 1) * (∑ a : Fin (m + 1), ((a.val : ℝ) - m / 2) * H a) -
        (1 - θ) * ∑ i, lam i + (1 - θ) * m * lc := by
  have per (i : Fin m) : (1 - θ) * ((∑ a : Fin (m + 1) with i.val + 1 ≤ a.val, H a) + lam i - lc) +
      θ * ∑ a : Fin (m + 1) with i.val + 1 ≤ a.val, H 0 ≤ ∑ a : Fin (m + 1) with i.val + 1 ≤ a.val, l a := by
    have u : ∑ a : Fin (m + 1) with i.val + 1 ≤ a.val, H 0 ≤ ∑ a : Fin (m + 1) with i.val + 1 ≤ a.val, l a :=
      sum_le_sum fun c _ => h2 c
    have v := h1 i
    nlinarith [mul_le_mul_of_nonneg_left u t0, mul_le_mul_of_nonneg_left (show
      (∑ a : Fin (m + 1) with i.val + 1 ≤ a.val, H a) + lam i - lc ≤ ∑ a : Fin (m + 1) with i.val + 1 ≤ a.val, l a by linarith)
      (sub_nonneg.2 t1)]
  have A := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => per i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const, cnt, cnt, cnt, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at A
  set Ah := ∑ a : Fin (m + 1), (a.val : ℝ) * H a
  set A0 := ∑ a : Fin (m + 1), (a.val : ℝ) * H 0
  have e1 : ∑ a : Fin (m + 1), ((m : ℝ) / 2 - a.val) * l a = m / 2 * ∑ a, H a - ∑ a : Fin (m + 1), (a.val : ℝ) * l a := by
    rw [← h0, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun a _ => by ring
  have e2 : ∑ a : Fin (m + 1), ((a.val : ℝ) - m / 2) * H a = Ah - m / 2 * ∑ a, H a := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun a _ => by ring
  have R := last_sub_zero_le_four_mul_weighted_sum hH
  have B : Ah - A0 ≤ ((m : ℝ) + 1) ^ 2 * (H (Fin.last m) - H 0) := by
    have : Ah - A0 = ∑ a : Fin (m + 1), (a.val : ℝ) * (H a - H 0) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun a _ => by ring
    rw [this]
    have w (a : Fin (m + 1)) : (a.val : ℝ) * (H a - H 0) ≤ ((m : ℝ) + 1) * (H (Fin.last m) - H 0) := by
      have x : (a.val : ℝ) ≤ m + 1 := by
        have := a.2
        exact_mod_cast this.le
      exact mul_le_mul x (by linarith [hH (Fin.le_last a)]) (by linarith [hH (Fin.zero_le a)]) (by positivity)
    refine (sum_le_sum fun a _ => w a).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have C := mul_le_mul_of_nonneg_left (B.trans (mul_le_mul_of_nonneg_left R (by positivity))) t0
  rw [e2] at C
  rw [e1, e2]
  nlinarith [A, C]

end RamanujanSelberg.HarishChandraXiIntegrability.XiExponentBound
end
end
section
open MeasureTheory Matrix
open scoped ENNReal Nat
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability.XiExponentBound
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.B SymplecticTransfer AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜]

theorem log_sphericalVector_zero {m : ℕ} (g : GLFin (m + 1) 𝕜) : Real.log (ph 0 g) =
    dk 𝕜 * ∑ a : Fin (m + 1), ((m : ℝ) / 2 - a.val) * Real.log (dI g a) := by
  rw [ph, Real.log_prod fun a _ => (Real.rpow_pos_of_pos (iwasawaDiag_pos g a) _).ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (rhoB (m + 1) a).re = (m : ℝ) / 2 - a.val := by
    simp [rhoB]
  rw [Real.log_rpow (iwasawaDiag_pos g a), Pi.zero_apply, zero_add, this]
  ring

theorem rho_eq_weighted_sum {m : ℕ} (H : Fin (m + 1) → ℝ) :
    rh 𝕜 H = dk 𝕜 * ∑ a : Fin (m + 1), ((a.val : ℝ) - m / 2) * H a := by
  rw [rh, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (rhoB (m + 1) a).re = (m : ℝ) / 2 - a.val := by
    simp [rhoB]
  rw [this]; ring

theorem log_trailingDiagonalProd {n : ℕ} (i : ℕ) (g : GLFin n 𝕜) : Real.log (RowExteriorNorm i g) = ∑ a : Fin n with i ≤ a.val, Real.log (dI g a) := by
  rw [RowExteriorNorm, Real.log_prod fun a _ => (iwasawaDiag_pos g a).ne']

theorem trailingMinor_rpow_bound_le_exp_neg_rho {m : ℕ} {H : Fin (m + 1) → ℝ} {a : GLFin (m + 1) 𝕜} (hH : Monotone H) (hD : IsDiagonalExp H a)
    {k : GLFin (m + 1) 𝕜} (hk : k ∈ MaximalCompactGL 𝕜 (m + 1)) {θ η : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) (te : 4 * ((m : ℝ) + 1) ^ 2 * θ ≤ η) :
    ph 0 (k * a) * ∏ i : Fin (m + 1), ‖mn i k‖ ^ ((dk 𝕜 : ℝ) * (1 - θ)) ≤
      Real.exp (-(1 - η) * rh 𝕜 H + (dk 𝕜 : ℝ) * (1 - θ) * m * Real.log ((m + 1)! : ℝ)) := by
  have d0 : (0 : ℝ) < dk 𝕜 := by exact_mod_cast (Module.finrank_pos : 0 < dk 𝕜)
  have s0 : 0 < (dk 𝕜 : ℝ) * (1 - θ) := mul_pos d0 (by linarith)
  by_cases hz : ∃ i : Fin (m + 1), mn i k = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, norm_zero, Real.zero_rpow s0.ne']), mul_zero]
    exact (Real.exp_pos _).le
  push Not at hz
  have p0 : 0 < ph 0 (k * a) := Finset.prod_pos fun c _ => Real.rpow_pos_of_pos (iwasawaDiag_pos _ c) _
  have nz (i : Fin m) : 0 < ‖mn (i.val + 1) k‖ := norm_pos_iff.2 (by simpa using hz i.succ)
  have c1 : (0 : ℝ) < ((m + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h0 : ∑ c, Real.log (dI (k * a) c) = ∑ c, H c := by
    obtain ⟨k', hk', e⟩ := key hD 0 k
    rw [mn0 hk, mn0 hk', one_mul, mul_one] at e
    have := congrArg Real.log e
    rw [Real.log_exp, log_trailingDiagonalProd] at this
    simpa using this.symm
  have h1 (i : Fin m) : (∑ c : Fin (m + 1) with i.val + 1 ≤ c.val, H c) + Real.log ‖mn (i.val + 1) k‖ ≤
      (∑ c : Fin (m + 1) with i.val + 1 ≤ c.val, Real.log (dI (k * a) c)) + Real.log ((m + 1)! : ℝ) := by
    obtain ⟨k', hk', e⟩ := key hD (i.val + 1) k
    have b : ‖mn (i.val + 1) k‖ * Real.exp (∑ q : Fin (m + 1) with i.val + 1 ≤ q.val, H q) ≤
        RowExteriorNorm (i.val + 1) (k * a) * ((m + 1)! : ℝ) := by
      rw [e]; exact mul_le_mul_of_nonneg_left (norm_trailingMinor_le_factorial hk' _) (zero_lt_rowExteriorNorm _ _).le
    have := Real.log_le_log (mul_pos (nz i) (Real.exp_pos _)) b
    rw [Real.log_mul (nz i).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_mul (zero_lt_rowExteriorNorm _ _).ne' c1.ne', log_trailingDiagonalProd] at this
    linarith
  have h2 (c) : H 0 ≤ Real.log (dI (k * a) c) := (Real.le_log_iff_exp_le (iwasawaDiag_pos _ c)).2 (exp_le_dI_mul hH hD hk c)
  have E := expo (l := fun c => Real.log (dI (k * a) c)) (lam := fun i => Real.log ‖mn (i.val + 1) k‖)
    hH t0 t1.le h0 h1 h2
  have R0 : 0 ≤ ∑ c : Fin (m + 1), ((c.val : ℝ) - m / 2) * H c := by
    linarith [last_sub_zero_le_four_mul_weighted_sum hH, hH (Fin.zero_le (Fin.last m))]
  have pr : ∏ i : Fin (m + 1), ‖mn i k‖ ^ ((dk 𝕜 : ℝ) * (1 - θ)) =
      Real.exp ((dk 𝕜 : ℝ) * (1 - θ) * ∑ i : Fin m, Real.log ‖mn (i.val + 1) k‖) := by
    rw [Fin.prod_univ_succ, Fin.val_zero, mn0 hk, Real.one_rpow, one_mul, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.val_succ, Real.rpow_def_of_pos (nz i), mul_comm]
  rw [pr]
  nth_rewrite 1 [← Real.exp_log p0]
  rw [← Real.exp_add, Real.exp_le_exp, log_sphericalVector_zero, rho_eq_weighted_sum]
  have Ed := mul_le_mul_of_nonneg_left E d0.le
  have Y := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right te R0) d0.le
  beta_reduce at Ed
  nlinarith [Ed, Y]

end RamanujanSelberg.HarishChandraXiIntegrability.XiExponentBound
namespace RamanujanSelberg.HarishChandraXiIntegrability
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.B SymplecticTransfer AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath XiExponentBound

theorem xiI (𝕜 : Type) [RCLike 𝕜] : XiI 𝕜 := by
  intro hM n η hη
  cases n with
  | zero =>
    refine ⟨1, fun H a _ _ => ?_⟩
    have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 0)
    simp [HarishChandraXi₃, ph, rh]
  | succ m =>
    have d0 : (0 : ℝ) < dk 𝕜 := by exact_mod_cast (Module.finrank_pos : 0 < dk 𝕜)
    have N0 : (0 : ℝ) < 4 * ((m : ℝ) + 1) ^ 2 := by positivity
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (1 / 2 : ℝ) (η / (4 * ((m : ℝ) + 1) ^ 2)) := ⟨_, rfl⟩
    have t0 : 0 < θ := hθ ▸ lt_min (by norm_num) (div_pos hη N0)
    have t1 : θ < 1 := hθ ▸ (min_le_left _ _).trans_lt (by norm_num)
    have te : 4 * ((m : ℝ) + 1) ^ 2 * θ ≤ η := by
      have : θ ≤ η / (4 * ((m : ℝ) + 1) ^ 2) := hθ ▸ min_le_right _ _
      exact (le_div_iff₀' N0).1 this
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (dk 𝕜 : ℝ) * (1 - θ) := ⟨_, rfl⟩
    have s0 : 0 < s := hs ▸ mul_pos d0 (by linarith)
    have s1 : s < dk 𝕜 := by rw [hs]; nlinarith
    have hMf := hM (m + 1) s s0.le s1
    obtain ⟨lc, hlc⟩ : ∃ lc : ℝ, lc = Real.log ((m + 1)! : ℝ) := ⟨_, rfl⟩
    obtain ⟨M, hMd⟩ : ∃ M, M = ∫⁻ k : MaximalCompactGL 𝕜 (m + 1), ∏ i : Fin (m + 1), (‖mn i k.1‖ₑ ^ s)⁻¹ ∂hm _ := ⟨_, rfl⟩
    rw [← hMd] at hMf
    refine ⟨Real.exp (s * m * lc) * M.toReal, fun H a hH hD => ?_⟩
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = -(1 - η) * rh 𝕜 H + s * m * lc := ⟨_, rfl⟩
    have pt (k : MaximalCompactGL 𝕜 (m + 1)) : ENNReal.ofReal (ph 0 (k.1 * a)) ≤
        ENNReal.ofReal (Real.exp E) * ∏ i : Fin (m + 1), (‖mn i k.1‖ₑ ^ s)⁻¹ := by
      have b := trailingMinor_rpow_bound_le_exp_neg_rho hH hD k.2 t0.le t1 te
      rw [← hs, ← hlc, ← hE] at b
      have q : (∏ i : Fin (m + 1), ‖mn i k.1‖ₑ ^ s) = ENNReal.ofReal (∏ i : Fin (m + 1), ‖mn i k.1‖ ^ s) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) s0.le]
      have p0 : 0 ≤ ph 0 (k.1 * a) := Finset.prod_nonneg fun c _ => Real.rpow_nonneg (iwasawaDiag_pos _ c).le _
      rw [← ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr (ENNReal.rpow_ne_top_of_nonneg s0.le enorm_ne_top)),
        ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inr (by simpa using Real.exp_pos E))
          (Or.inr ENNReal.ofReal_ne_top), q, ← ENNReal.ofReal_mul p0]
      exact ENNReal.ofReal_le_ofReal b
    haveI := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 (m + 1))
    have ci : Integrable (fun k : MaximalCompactGL 𝕜 (m + 1) => ph 0 (k.1 * a)) (hm _) :=
      ((continuous_sphericalVector 0).comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have e1 : ENNReal.ofReal (HarishChandraXi₃ a) = ∫⁻ k : MaximalCompactGL 𝕜 (m + 1), ENNReal.ofReal (ph 0 (k.1 * a)) ∂hm _ :=
      ofReal_integral_eq_lintegral_ofReal ci
        (Filter.Eventually.of_forall fun k => Finset.prod_nonneg fun c _ => Real.rpow_nonneg (iwasawaDiag_pos _ c).le _)
    have e2 : ENNReal.ofReal (HarishChandraXi₃ a) ≤ ENNReal.ofReal (Real.exp E) * M := by
      rw [e1, hMd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono pt
    have e3 := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMf.ne)).1 e2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hE, Real.exp_add] at e3
    calc HarishChandraXi₃ a ≤ _ := e3
      _ = _ := by ring

end RamanujanSelberg.HarishChandraXiIntegrability
end
end
section
open Matrix
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability.Lil
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem adj_bound (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : ∃ c : ℝ, ∀ A : Matrix (Fin n) (Fin n) 𝕜,
    (∀ i j, ‖A i j‖ ≤ 2) → ∀ i j, ‖A.adjugate i j‖ ≤ c := by
  have h : IsCompact ((Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : 𝕜) 2 :
      Set (Fin n → Fin n → 𝕜)) : Set (Matrix (Fin n) (Fin n) 𝕜)) :=
    isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
      isCompact_closedBall (0 : 𝕜) 2
  obtain ⟨c, hc⟩ := h.exists_bound_of_continuousOn
    (f := fun (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin n) => A.adjugate i j)
    (continuous_pi fun i => continuous_pi fun j =>
      (continuous_id.matrix_adjugate).matrix_elem i j).continuousOn
  refine ⟨c, fun A hA i j => ?_⟩
  refine ((norm_le_pi_norm (fun j => A.adjugate i j) j).trans
    (norm_le_pi_norm (fun i j => A.adjugate i j) i)).trans (hc A ?_)
  exact fun i _ j _ => mem_closedBall_zero_iff.2 (hA i j)
def BoundedWithInverse (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (c : ℝ) : Set (GL (Fin n) 𝕜) :=
  {g | (∀ i j, ‖g.val i j‖ ≤ c) ∧ ∀ i j, ‖(g⁻¹).val i j‖ ≤ c}
theorem isCompact_Ub (c : ℝ) : IsCompact (BoundedWithInverse 𝕜 n c) := by
  have h := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
    isCompact_closedBall (0 : 𝕜) c
  have := (SymplecticTransfer.gl_closedEmb (A := 𝕜) (ι := Fin n)).isCompact_preimage
    (K := (Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : 𝕜) c) ×ˢ
      (Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : 𝕜) c)) (h.prod h)
  convert this using 1
  ext g
  exact ⟨fun ⟨a, b⟩ => ⟨fun i _ j _ => mem_closedBall_zero_iff.2 (a i j),
      fun i _ j _ => mem_closedBall_zero_iff.2 (b i j)⟩,
    fun ⟨a, b⟩ => ⟨fun i j => mem_closedBall_zero_iff.1 (a i trivial j trivial),
      fun i j => mem_closedBall_zero_iff.1 (b i trivial j trivial)⟩⟩
theorem diag_mul {u m : Matrix (Fin n) (Fin n) 𝕜} (hu : u.BlockTriangular id) (hm' : m.BlockTriangular id)
    (du : ∀ a, u a a = 1) (dm : ∀ a, m a a = 1) (a : Fin n) : (u * m) a a = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [du, dm]
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with c | c
    · have z : u a b = 0 := hu c
      simp [z]
    · have z : m b a = 0 := hm' c
      simp [z]
  · simp
theorem gamma_bound {u m : Matrix (Fin n) (Fin n) 𝕜} (hu : u.BlockTriangular id) (hm' : m.BlockTriangular id)
    (du : ∀ a, u a a = 1) (bm : ∀ i j, ‖m i j‖ ≤ 2) {H : Fin n → ℝ} (hH : Monotone H) {R : ℝ}
    (bu : ∀ i j, i < j → ‖u i j‖ ≤ R * Real.exp (H j - H i)) (i j : Fin n) :
    ‖(u * m) i j‖ ≤ 2 * n * (|R| + 1) * Real.exp (H j - H i) := by
  have hR : 0 ≤ |R| := abs_nonneg R
  have he : 0 < Real.exp (H j - H i) := Real.exp_pos _
  have term : ∀ l, ‖u i l * m l j‖ ≤ 2 * (|R| + 1) * Real.exp (H j - H i) := by
    intro l
    have hpos : 0 ≤ 2 * (|R| + 1) * Real.exp (H j - H i) := by positivity
    by_cases c1 : l < i
    · have z : u i l = 0 := hu c1
      simpa [z] using hpos
    by_cases c2 : j < l
    · have z : m l j = 0 := hm' c2
      simpa [z] using hpos
    have c1' := not_lt.1 c1
    have c2' := not_lt.1 c2
    have b1 : ‖u i l‖ ≤ (|R| + 1) * Real.exp (H j - H i) := by
      have hl : Real.exp (H l - H i) ≤ Real.exp (H j - H i) :=
        Real.exp_le_exp.2 (by linarith [hH c2'])
      rcases c1'.eq_or_lt with e | e
      · subst e
        have : 1 ≤ Real.exp (H j - H i) := Real.one_le_exp (by linarith [hH c2'])
        rw [du, norm_one]
        nlinarith
      · calc ‖u i l‖ ≤ R * Real.exp (H l - H i) := bu i l e
          _ ≤ |R| * Real.exp (H l - H i) := by
            exact mul_le_mul_of_nonneg_right (le_abs_self R) (Real.exp_pos _).le
          _ ≤ |R| * Real.exp (H j - H i) := mul_le_mul_of_nonneg_left hl hR
          _ ≤ _ := by nlinarith
    rw [norm_mul]
    calc ‖u i l‖ * ‖m l j‖ ≤ ((|R| + 1) * Real.exp (H j - H i)) * 2 :=
          mul_le_mul b1 (bm l j) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => term l).trans ?_)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq; ring
theorem sum_diff (H : Fin n → ℝ) : ∑ i : Fin n, ∑ j : Fin n, (if i < j then H j - H i else 0) =
    -2 * ∑ a : Fin n, (((n : ℝ) - 1) / 2 - (a.val : ℝ)) * H a := by
  have e1 : ∑ i : Fin n, ∑ j : Fin n, (if i < j then H j else 0) = ∑ j : Fin n, (j.val : ℝ) * H j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun i : Fin n => i < j) = Finset.Iio j := by ext; simp
    rw [this, Fin.card_Iio]
  have e2 : ∑ i : Fin n, ∑ j : Fin n, (if i < j then H i else 0) =
      ∑ i : Fin n, ((n : ℝ) - 1 - (i.val : ℝ)) * H i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun j : Fin n => i < j) = Finset.Ioi i := by ext; simp
    rw [this, Fin.card_Ioi]
    have h := i.2
    have : ((n - 1 - i.val : ℕ) : ℝ) = (n : ℝ) - 1 - (i.val : ℝ) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]
  have : ∀ i j : Fin n, (if i < j then H j - H i else 0) = (if i < j then H j else 0) - (if i < j then H i else 0) := by
    intro i j; split_ifs <;> simp
  simp only [this, Finset.sum_sub_distrib]
  rw [e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring
theorem sum_positive_roots_eq_two_mul_rho (H : Fin n → ℝ) : ∑ i : Fin n, ∑ j : Fin n,
    (if i < j then (dk 𝕜 : ℝ) * (H j - H i) else 0) = 2 * rh 𝕜 H := by
  have hre : ∀ a : Fin n, (rhoB n a).re = ((n : ℝ) - 1) / 2 - (a.val : ℝ) := by
    intro a; simp [rhoB]
  have : ∀ i j : Fin n, (if i < j then (dk 𝕜 : ℝ) * (H j - H i) else 0) =
      (dk 𝕜 : ℝ) * (if i < j then H j - H i else 0) := by
    intro i j; split_ifs <;> simp
  simp only [this, ← Finset.mul_sum]
  rw [sum_diff, rh]
  simp only [hre]
  ring
end RamanujanSelberg.HarishChandraXiIntegrability.Lil
end
end
section
open Matrix
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Lil
theorem lat (𝕜 : Type) [RCLike 𝕜] : Lat 𝕜 := by
  classical
  intro n R
  obtain ⟨c, hc⟩ := adj_bound 𝕜 n
  set B : ℝ := 2 * n * (|R| + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  let a : Fin n → Fin n → ℝ := fun i j => if i < j then (2 * B + 1) ^ dk 𝕜 else 1
  refine ⟨∏ i, ∏ j, a i j, BoundedWithInverse 𝕜 n (max c 2), isCompact_Ub _, fun H hH => ?_⟩
  have hch : ∀ i j : Fin n, ∃ T : Finset 𝕜,
      (T.card : ℝ) ≤ (2 * (B * Real.exp (H j - H i)) + 1) ^ dk 𝕜 ∧
      ∀ x : 𝕜, Lam x → ‖x‖ ≤ B * Real.exp (H j - H i) → x ∈ T := fun i j =>
    lam_count _ (by positivity)
  choose T T1 T2 using hch
  let W : Fin n → Fin n → Finset 𝕜 := fun i j =>
    if i < j then T i j else {(1 : Matrix (Fin n) (Fin n) 𝕜) i j}
  let PF : Finset (Fin n → Fin n → 𝕜) := Fintype.piFinset fun i => Fintype.piFinset (W i)
  let f : GL (Fin n) 𝕜 → (Fin n → Fin n → 𝕜) := fun g => g.val
  have finj : Function.Injective f := fun x y h => Units.ext h
  refine ⟨PF.preimage f finj.injOn, ?_, fun u hu bu => ?_⟩
  · have c1 : (PF.preimage f finj.injOn).card ≤ PF.card :=
      Finset.card_le_card_of_injOn f (fun x hx => Finset.mem_preimage.1 hx) finj.injOn
    have c2 : PF.card = ∏ i, ∏ j, (W i j).card := by
      simp only [PF, Fintype.card_piFinset]
    let b : Fin n → Fin n → ℝ := fun i j => if i < j then Real.exp (dk 𝕜 * (H j - H i)) else 1
    have hW : ∀ i j, ((W i j).card : ℝ) ≤ a i j * b i j := by
      intro i j
      by_cases h : i < j
      · simp only [W, a, b, if_pos h]
        have hx : 0 ≤ H j - H i := by linarith [hH h.le]
        have he : 1 ≤ Real.exp (H j - H i) := Real.one_le_exp hx
        refine (T1 i j).trans ?_
        rw [Real.exp_nat_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
      · simp [W, a, b, h]
    have hb : ∏ i, ∏ j, b i j = Real.exp (2 * rh 𝕜 H) := by
      rw [← sum_positive_roots_eq_two_mul_rho, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [b]; split_ifs <;> simp
    calc ((PF.preimage f finj.injOn).card : ℝ) ≤ (PF.card : ℝ) := by exact_mod_cast c1
      _ = ∏ i, ∏ j, ((W i j).card : ℝ) := by rw [c2]; push_cast; rfl
      _ ≤ ∏ i, ∏ j, (a i j * b i j) := Finset.prod_le_prod₀
          (fun i _ => Finset.prod_nonneg fun j _ => by positivity)
          fun i _ => Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => hW i j
      _ = _ := by simp only [Finset.prod_mul_distrib]; rw [hb]
  · obtain ⟨m, m1, m2, m3, m4⟩ := exists_m u.val hu.1 hu.2
    have hdet : m.det = 1 := by rw [Matrix.det_of_upperTriangular m1]; simp [m2]
    let M : GL (Fin n) 𝕜 := ⟨m, m.adjugate, by rw [Matrix.mul_adjugate, hdet, one_smul],
      by rw [Matrix.adjugate_mul, hdet, one_smul]⟩
    refine ⟨u * M, ?_, M⁻¹, ⟨fun i j => (hc m m3 i j).trans (le_max_left _ _), fun i j => ?_⟩, by group⟩
    · refine Finset.mem_preimage.2 (Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => ?_)
      have e : f (u * M) i j = (u.val * m) i j := rfl
      rw [e]
      by_cases h : i < j
      · simp only [W, if_pos h]
        exact T2 i j _ (m4 i j h) (gamma_bound hu.1 m1 hu.2 m3 hH bu i j)
      · simp only [W, if_neg h, Finset.mem_singleton]
        rcases (not_lt.1 h).eq_or_lt with e' | e'
        · subst e'; rw [diag_mul hu.1 m1 hu.2 m2]; simp
        · rw [Matrix.one_apply_ne e'.ne', hu.1.mul m1 e']
    · rw [inv_inv]; exact (m3 i j).trans (le_max_right _ _)
end RamanujanSelberg.HarishChandraXiIntegrability
end
end
section
open MeasureTheory Matrix
open scoped ENNReal Pointwise
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability.CompactBoxLowerTriangular
open AutomorphicRepresentationsGL
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def EntryBoundedWithInverse (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (R : ℝ) : Set (GLFin n 𝕜) :=
  {w | ∀ i j, ‖w.val i j‖ ≤ R ∧ ‖(w⁻¹).val i j‖ ≤ R}

theorem isCompact_entryBoundedWithInverse (R : ℝ) : IsCompact (EntryBoundedWithInverse 𝕜 n R) := by
  have h := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
    isCompact_closedBall (0 : 𝕜) R
  have c := (_root_.SymplecticTransfer.gl_closedEmb (A := 𝕜) (ι := Fin n)).isCompact_preimage (h.prod h)
  convert c using 1
  ext g
  constructor
  · intro hg
    exact ⟨fun i _ j _ => by simpa using (hg i j).1, fun i _ j _ => by simpa using (hg i j).2⟩
  · rintro ⟨p, q⟩ i j
    exact ⟨by simpa using p i (Set.mem_univ _) j (Set.mem_univ _),
      by simpa using q i (Set.mem_univ _) j (Set.mem_univ _)⟩

theorem SL_closed : IsClosed ((GeneralLinearGroup.det : GLFin n 𝕜 →* 𝕜ˣ).ker : Set (GLFin n 𝕜)) := by
  have : ((GeneralLinearGroup.det : GLFin n 𝕜 →* 𝕜ˣ).ker : Set (GLFin n 𝕜)) = {x | x.val.det = 1} := by
    ext x
    simp [MonoidHom.mem_ker, Units.ext_iff]
  rw [this]
  exact isClosed_eq (Units.continuous_val (M := Matrix (Fin n) (Fin n) 𝕜)).matrix_det continuous_const

theorem SL_compact {K : Set (GLFin n 𝕜)} (hK : IsCompact K) : IsCompact {x : SLn 𝕜 n | x.1 ∈ K} :=
  (SL_closed (𝕜 := 𝕜) (n := n)).isClosedEmbedding_subtypeVal.isCompact_preimage hK

theorem trans_le [MeasurableSpace (SLn 𝕜 n)] [BorelSpace (SLn 𝕜 n)] (ν : Measure (SLn 𝕜 n))
    [ν.IsHaarMeasure] {K : Set (GLFin n 𝕜)} (hK : IsCompact K) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ y : GLFin n 𝕜, ν {x : SLn 𝕜 n | ∃ k ∈ K, x.1 = y * k} ≤ M := by
  refine ⟨ν {x : SLn 𝕜 n | x.1 ∈ K⁻¹ * K}, (SL_compact (hK.inv.mul hK)).measure_lt_top, fun y => ?_⟩
  rcases Set.eq_empty_or_nonempty {x : SLn 𝕜 n | ∃ k ∈ K, x.1 = y * k} with e | ⟨x0, k0, h0, e0⟩
  · rw [e]; simp
  rw [← measure_preimage_mul ν x0⁻¹ {x : SLn 𝕜 n | x.1 ∈ K⁻¹ * K}]
  refine measure_mono ?_
  rintro x ⟨k, hk, e⟩
  refine ⟨k0⁻¹, Set.inv_mem_inv.2 h0, k, hk, ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, e, e0]
  group

variable {H : Fin n → ℝ} {a : GLFin n 𝕜}

theorem inv_val_of_isDiagonalExp (h : IsDiagonalExp H a) : (a⁻¹).val = diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜) := by
  have e : a.val * diagonal (fun i => ((Real.exp (-H i) : ℝ) : 𝕜)) = 1 := by
    rw [h, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    rw [← RCLike.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, RCLike.ofReal_one]
  calc (a⁻¹).val = (a⁻¹).val * (a.val * diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜)) := by
        rw [e, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem conj_entry (h : IsDiagonalExp H a) (w : GLFin n 𝕜) (i j : Fin n) :
    (a⁻¹ * w * a).val i j = ((Real.exp (H j - H i) : ℝ) : 𝕜) * w.val i j := by
  rw [Units.val_mul, Units.val_mul, inv_val_of_isDiagonalExp h, h, mul_diagonal, diagonal_mul, sub_eq_add_neg,
    Real.exp_add, RCLike.ofReal_mul]
  ring

theorem conj_norm (h : IsDiagonalExp H a) (w : GLFin n 𝕜) (i j : Fin n) :
    ‖(a⁻¹ * w * a).val i j‖ = Real.exp (H j - H i) * ‖w.val i j‖ := by
  rw [conj_entry h, norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]

theorem lower_inv {b : GLFin n 𝕜} (hb : ∀ i j, i < j → b.val i j = 0) (i j : Fin n) (hij : i < j) :
    (b⁻¹).val i j = 0 := by
  have t : BlockTriangular b.val (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ) := fun i j h => hb i j h
  let _ := b.invertible
  have t' := blockTriangular_inv_of_blockTriangular t
  rw [coe_units_inv]
  exact t' hij

theorem conj_low (hH : Monotone H) (h : IsDiagonalExp H a) {c : GLFin n 𝕜} {R : ℝ}
    (hc : ∀ i j, i < j → c.val i j = 0) (hR : ∀ i j, ‖c.val i j‖ ≤ R) (i j : Fin n) :
    ‖(a⁻¹ * c * a).val i j‖ ≤ R := by
  rw [conj_norm h]
  rcases lt_or_ge i j with l | l
  · rw [hc i j l]; simpa [hc i j l] using hR i j
  · have e : Real.exp (H j - H i) ≤ 1 := Real.exp_le_one_iff.2 (sub_nonpos.2 (hH l))
    exact (mul_le_of_le_one_left (norm_nonneg _) e).trans (hR i j)

end RamanujanSelberg.HarishChandraXiIntegrability.CompactBoxLowerTriangular
namespace RamanujanSelberg.HarishChandraXiIntegrability
open RamanujanSelberg.HarishChandraXiIntegrability.CompactBoxLowerTriangular
theorem volumeBoundOfCoveringAndLattice_holds (𝕜 : Type) [RCLike 𝕜] : VolumeBoundOfCoveringAndLattice 𝕜 := by
  intro hC hL n _ _ ν hν U hU
  obtain ⟨s, R, hs⟩ := hC n U hU
  obtain ⟨C, UL, hUL, hLat⟩ := hL n R
  obtain ⟨M, hM, hT⟩ := trans_le ν ((hUL.mul (isCompact_entryBoundedWithInverse (𝕜 := 𝕜) (n := n) R)).mul hU)
  refine ⟨s.card * |C| * M.toReal, fun H a hH ha => ?_⟩
  obtain ⟨t, ht, hLt⟩ := hLat H hH
  set K := UL * EntryBoundedWithInverse 𝕜 n R * U with hK
  have cover : {x : SLn 𝕜 n | ∃ u ∈ U, ∃ u' ∈ U, x.1 = u * a * u'} ⊆
      ⋃ p ∈ s ×ˢ t, {x : SLn 𝕜 n | ∃ k ∈ K, x.1 = (p.1 * a * p.2) * k} := by
    rintro x ⟨u1, h1, u2, h2, e⟩
    obtain ⟨g, hg, u, b, e1, hu, hb, hB⟩ := hs u1 h1
    have un : IsUpperUnitriangular₉ (a⁻¹ * u * a) := by
      refine ⟨fun i j l => ?_, fun i => ?_⟩
      · rw [conj_entry ha, hu.1 l, mul_zero]
      · rw [conj_entry ha, hu.2 i, sub_self, Real.exp_zero, RCLike.ofReal_one, one_mul]
    obtain ⟨γ, hγ, y, hy, e2⟩ := hLt _ un fun i j _ => by
      rw [conj_norm ha, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB i j).1 (Real.exp_pos _).le
    have hw : a⁻¹ * b * a ∈ EntryBoundedWithInverse 𝕜 n R := fun i j => by
      refine ⟨conj_low hH ha hb (fun i j => (hB i j).2.1) i j, ?_⟩
      have : (a⁻¹ * b * a)⁻¹ = a⁻¹ * b⁻¹ * a := by group
      rw [this]
      exact conj_low hH ha (lower_inv hb) (fun i j => (hB i j).2.2) i j
    refine Set.mem_biUnion (x := (g, γ)) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨hg, hγ⟩)) ?_
    refine ⟨y * (a⁻¹ * b * a) * u2, Set.mul_mem_mul (Set.mul_mem_mul hy hw) h2, ?_⟩
    have e3 : u = a * (γ * y) * a⁻¹ := by rw [← e2]; group
    rw [e, e1, e3]
    group
  calc ν _ ≤ ν (⋃ p ∈ s ×ˢ t, {x : SLn 𝕜 n | ∃ k ∈ K, x.1 = (p.1 * a * p.2) * k}) := measure_mono cover
    _ ≤ ∑ p ∈ s ×ˢ t, ν {x : SLn 𝕜 n | ∃ k ∈ K, x.1 = (p.1 * a * p.2) * k} := measure_biUnion_finset_le _ _
    _ ≤ (s ×ˢ t).card • M := Finset.sum_le_card_nsmul _ _ _ fun p _ => hT _
    _ ≤ _ := by
      have : (s ×ˢ t).card • M = ENNReal.ofReal (((s.card : ℝ) * t.card) * M.toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hM.ne, nsmul_eq_mul,
          Finset.card_product, ENNReal.ofReal_mul (by positivity)]
        simp
      rw [this]
      refine ENNReal.ofReal_le_ofReal ?_
      have c1 : (t.card : ℝ) ≤ |C| * Real.exp (2 * rh 𝕜 H) :=
        ht.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
      have c2 := mul_le_mul_of_nonneg_left c1 (mul_nonneg (Nat.cast_nonneg s.card) (ENNReal.toReal_nonneg (a := M)))
      nlinarith [c2]

end RamanujanSelberg.HarishChandraXiIntegrability
end
end
section
open MeasureTheory Matrix Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability.XiIntegrability
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem xi_cont : Continuous (HarishChandraXi₃ : GLFin n 𝕜 → ℝ) :=
  L.continuous_integral_compact_subgroup (MaximalCompactGL 𝕜 n) (f := fun (g : GLFin n 𝕜) (k : MaximalCompactGL 𝕜 n) => ph 0 (k.1 * g))
    ((F.continuous_ph_fun ext 0).comp (by fun_prop))
theorem xi_nonneg (g : GLFin n 𝕜) : 0 ≤ HarishChandraXi₃ g := integral_nonneg fun k => (F.zero_lt_sphericalFunction 0 _).le
theorem xi_right (g : GLFin n 𝕜) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : HarishChandraXi₃ (g * k) = HarishChandraXi₃ g := by
  unfold HarishChandraXi₃
  refine integral_congr_ae (.of_forall fun l => ?_)
  simp only [← mul_assoc]
  exact F.ph_mul_of_mem_maximalCompact ext 0 _ hk
theorem map_mul_right_haar_maximalCompact (k : MaximalCompactGL 𝕜 n) : Measure.map (· * k) (hm (MaximalCompactGL 𝕜 n)) = hm (MaximalCompactGL 𝕜 n) := by
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have : IsProbabilityMeasure (Measure.map (· * k) (hm (MaximalCompactGL 𝕜 n))) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
theorem xi_left (g : GLFin n 𝕜) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : HarishChandraXi₃ (k * g) = HarishChandraXi₃ g := by
  unfold HarishChandraXi₃
  have c : Continuous fun l : MaximalCompactGL 𝕜 n => ph 0 (l.1 * g) := (F.continuous_ph_fun ext 0).comp (by fun_prop)
  conv_rhs => rw [← map_mul_right_haar_maximalCompact (⟨k, hk⟩ : MaximalCompactGL 𝕜 n)]
  rw [integral_map (by fun_prop) c.aestronglyMeasurable]
  simp only [Subgroup.coe_mul, mul_assoc]
def dg (H : Fin n → ℝ) : GLFin n 𝕜 :=
  ⟨diagonal fun i => ((Real.exp (H i) : ℝ) : 𝕜), diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜),
    by simp [← RCLike.ofReal_mul, ← Real.exp_add], by simp [← RCLike.ofReal_mul, ← Real.exp_add]⟩
theorem diagonalExp_add (H H' : Fin n → ℝ) : dg (𝕜 := 𝕜) (H + H') = dg H * dg H' := Units.ext (by
  simp [dg, Real.exp_add])
theorem diagonalExp_zero : dg (𝕜 := 𝕜) (0 : Fin n → ℝ) = 1 := Units.ext (by simp [dg])
theorem continuous_diagonalExp : Continuous (dg (𝕜 := 𝕜) (n := n)) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    simp only [Function.comp, dg, diagonal_apply]
    split_ifs <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    simp only [Function.comp, dg, Units.inv_mk, diagonal_apply]
    split_ifs <;> fun_prop
theorem eq_diagonalExp_of_isDiagonalExp {H : Fin n → ℝ} {a : GLFin n 𝕜} (h : IsDiagonalExp H a) : a = dg H := Units.ext h
def UnitCubeCartanSet (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Set (GLFin n 𝕜) :=
  (fun p : (Fin n → ℝ) × GLFin n 𝕜 => dg p.1 * p.2) '' (Icc 0 1 ×ˢ (MaximalCompactGL 𝕜 n : Set (GLFin n 𝕜)))
theorem isCompact_unitCubeCartanSet : IsCompact (UnitCubeCartanSet 𝕜 n) :=
  (isCompact_Icc.prod Loc.isCompact_unitaryMaximalCompact).image ((continuous_diagonalExp.comp continuous_fst).mul continuous_snd)
theorem mem_unitCubeCartanSet_of_mem_maximalCompact {k : GLFin n 𝕜} (h : k ∈ MaximalCompactGL 𝕜 n) : k ∈ UnitCubeCartanSet 𝕜 n :=
  ⟨(0, k), ⟨by simp, h⟩, by simp [diagonalExp_zero]⟩
theorem norm_det {k : GLFin n 𝕜} (h : k ∈ MaximalCompactGL 𝕜 n) : ‖k.val.det‖ = 1 := by
  have e := congrArg det (Loc.mem_unitaryMaximalCompact.1 h)
  rw [det_mul, det_conjTranspose, det_one] at e
  have : ‖k.val.det‖ * ‖k.val.det‖ = 1 := by
    have := congrArg (fun z : 𝕜 => ‖z‖) e
    simpa using this
  nlinarith [norm_nonneg k.val.det]
theorem sum_zero {x k k' : GLFin n 𝕜} {H : Fin n → ℝ} (hx : x ∈ SLn 𝕜 n) (hk : k ∈ MaximalCompactGL 𝕜 n) (hk' : k' ∈ MaximalCompactGL 𝕜 n)
    (e : x = k * dg H * k') : ∑ a, H a = 0 := by
  have d : x.val.det = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 hx)
    simpa using this
  rw [e, Units.val_mul, Units.val_mul, det_mul, det_mul] at d
  have := congrArg (fun z : 𝕜 => ‖z‖) d
  simp only [norm_mul, norm_det hk, norm_det hk', one_mul, mul_one, norm_one] at this
  simp only [dg, det_diagonal, norm_prod, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), ← Real.exp_sum] at this
  simpa using this
theorem floor_sum {H : Fin n → ℝ} (h : ∑ a, H a = 0) : |∑ a, ⌊H a⌋| ≤ (n : ℤ) := by
  have h1 : ((∑ a, ⌊H a⌋ : ℤ) : ℝ) ≤ 0 := by
    rw [← h]; push_cast; exact Finset.sum_le_sum fun a _ => Int.floor_le _
  have h2 : -(n : ℝ) ≤ ((∑ a, ⌊H a⌋ : ℤ) : ℝ) := by
    have : ∑ a, (H a - 1) ≤ ((∑ a, ⌊H a⌋ : ℤ) : ℝ) := by
      push_cast; exact Finset.sum_le_sum fun a _ => (Int.sub_one_lt_floor _).le
    simpa [Finset.sum_sub_distrib, h] using this
  rw [abs_le]
  exact ⟨by exact_mod_cast h2, by have : (∑ a, ⌊H a⌋ : ℤ) ≤ 0 := by exact_mod_cast h1
                                  omega⟩
def cc (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : ℝ := dk 𝕜 * ∑ a : Fin n, |(rhoB n a).re|
theorem rho_le_add_of_abs_sub_le_one {H H' : Fin n → ℝ} (h : ∀ a, |H a - H' a| ≤ 1) : rh 𝕜 H' ≤ rh 𝕜 H + cc 𝕜 n := by
  have : ∑ a, (rhoB n a).re * (H a - H' a) ≤ ∑ a : Fin n, |(rhoB n a).re| :=
    Finset.sum_le_sum fun a _ => by
      calc _ ≤ |(rhoB n a).re * (H a - H' a)| := le_abs_self _
        _ = |(rhoB n a).re| * |H a - H' a| := abs_mul _ _
        _ ≤ |(rhoB n a).re| * 1 := by gcongr; exact h a
        _ = _ := mul_one _
  have d : (0 : ℝ) ≤ dk 𝕜 := by positivity
  have := mul_le_mul_of_nonneg_left this d
  simp only [mul_sub, Finset.sum_sub_distrib] at this
  simp only [rh, cc]
  linarith
theorem cover (hK : KAKDecomposition 𝕜) (x : GLFin n 𝕜) (hx : x ∈ SLn 𝕜 n) :
    ∃ (H : Fin n → ℝ) (k k' : GLFin n 𝕜), Monotone H ∧ ∑ a, H a = 0 ∧ k ∈ MaximalCompactGL 𝕜 n ∧ k' ∈ MaximalCompactGL 𝕜 n ∧ x = k * dg H * k' ∧
      HarishChandraXi₃ x = HarishChandraXi₃ (dg (𝕜 := 𝕜) H) := by
  obtain ⟨k, hk, k', hk', H, a, m, d, e⟩ := hK n x
  obtain rfl := eq_diagonalExp_of_isDiagonalExp d
  refine ⟨H, k, k', m, sum_zero hx hk hk' e, hk, hk', e, ?_⟩
  rw [e, xi_right _ hk', xi_left _ hk]
theorem piece {H : Fin n → ℝ} {k k' : GLFin n 𝕜} (hk : k ∈ MaximalCompactGL 𝕜 n) (hk' : k' ∈ MaximalCompactGL 𝕜 n) :
    ∃ u ∈ UnitCubeCartanSet 𝕜 n, ∃ u' ∈ UnitCubeCartanSet 𝕜 n, k * dg H * k' = u * dg (fun a => (⌊H a⌋ : ℝ)) * u' := by
  refine ⟨k, mem_unitCubeCartanSet_of_mem_maximalCompact hk, dg (fun a => H a - ⌊H a⌋) * k', ⟨(_, k'), ⟨⟨fun a => ?_, fun a => ?_⟩, hk'⟩, rfl⟩, ?_⟩
  · show (0 : ℝ) ≤ H a - ⌊H a⌋
    linarith [Int.floor_le (H a)]
  · show H a - ⌊H a⌋ ≤ (1 : ℝ)
    linarith [Int.lt_floor_add_one (H a)]
  · rw [mul_assoc k, mul_assoc k, ← mul_assoc (dg _) (dg _), ← diagonalExp_add]
    congr 3
    ext a; simp
end RamanujanSelberg.HarishChandraXiIntegrability.XiIntegrability
end
end
section
open MeasureTheory Matrix Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr XiIntegrability
variable {𝕜 : Type} [RCLike 𝕜]
theorem XiIntegrability.memLp_aux (hK : KAKDecomposition 𝕜) (hB : XiB 𝕜) (hV : Vol 𝕜) (hS : Ser 𝕜) (n : ℕ)
    [MeasurableSpace (SLn 𝕜 n)] [BorelSpace (SLn 𝕜 n)] (ν : Measure (SLn 𝕜 n)) [ν.IsHaarMeasure] {p : ℝ} (hp : 2 < p) :
    MemLp (fun x : SLn 𝕜 n => (HarishChandraXi₃ x.1 : ℂ)) (ENNReal.ofReal p) ν := by
  have p0 : 0 < p := by linarith
  have hc : Continuous fun x : SLn 𝕜 n => (HarishChandraXi₃ x.1 : ℂ) :=
    Complex.continuous_ofReal.comp (xi_cont.comp continuous_subtype_val)
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using p0) ENNReal.ofReal_ne_top
    hc.aestronglyMeasurable,
    ENNReal.toReal_ofReal p0.le]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (p - 2) / (2 * p) := ⟨_, rfl⟩
  have η0 : 0 < η := hη ▸ div_pos (by linarith) (by linarith)
  have η1 : 0 < 1 - η := by
    have : η < 1 := by rw [hη, div_lt_one (by linarith)]; linarith
    linarith
  have e1 : p * (1 - η) = (p + 2) / 2 := by rw [hη]; field_simp; ring
  have ε0 : 0 < (p - 2) / 2 := by linarith
  obtain ⟨C, hC⟩ := hB n η η0
  obtain ⟨D, hD⟩ := hV n ν inferInstance (UnitCubeCartanSet 𝕜 n) isCompact_unitCubeCartanSet
  let ι := {μ : Fin n → ℤ // Monotone μ ∧ |∑ a, μ a| ≤ n}
  let r : ι → Fin n → ℝ := fun μ a => (μ.1 a : ℝ)
  let A : ι → Set (SLn 𝕜 n) := fun μ => {x | ∃ u ∈ UnitCubeCartanSet 𝕜 n, ∃ u' ∈ UnitCubeCartanSet 𝕜 n, x.1 = u * dg (r μ) * u'}
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℝ, Lc = |C| * Real.exp ((1 - η) * cc 𝕜 n) := ⟨_, rfl⟩
  have hL : 0 ≤ Lc := hLc ▸ by positivity
  let w : ι → ℝ≥0∞ := fun μ => ENNReal.ofReal ((Lc * Real.exp (-(1 - η) * rh 𝕜 (r μ))) ^ p)
  have pt : ∀ x : SLn 𝕜 n, ∃ μ : ι, x ∈ A μ ∧ HarishChandraXi₃ x.1 ≤ Lc * Real.exp (-(1 - η) * rh 𝕜 (r μ)) := by
    intro x
    obtain ⟨H, k, k', m, s, hk, hk', e, X⟩ := cover hK x.1 x.2
    refine ⟨⟨fun a => ⌊H a⌋, fun a b h => Int.floor_mono (m h), floor_sum s⟩, ?_, ?_⟩
    · obtain ⟨u, hu, u', hu', e'⟩ := piece (H := H) hk hk'
      exact ⟨u, hu, u', hu', e.trans e'⟩
    · rw [X]
      have h2 : rh 𝕜 (fun a => (⌊H a⌋ : ℝ)) ≤ rh 𝕜 H + cc 𝕜 n := rho_le_add_of_abs_sub_le_one fun a => by
        rw [abs_le]
        constructor <;> linarith [Int.floor_le (H a), Int.lt_floor_add_one (H a)]
      have h3 : -(1 - η) * rh 𝕜 H ≤ (1 - η) * cc 𝕜 n + -(1 - η) * rh 𝕜 (fun a => (⌊H a⌋ : ℝ)) := by nlinarith
      calc HarishChandraXi₃ (dg H) ≤ C * Real.exp (-(1 - η) * rh 𝕜 H) := hC H (dg H) m rfl
        _ ≤ |C| * Real.exp (-(1 - η) * rh 𝕜 H) := by gcongr; exact le_abs_self C
        _ ≤ |C| * Real.exp ((1 - η) * cc 𝕜 n + -(1 - η) * rh 𝕜 (fun a => (⌊H a⌋ : ℝ))) := by gcongr
        _ = _ := by rw [Real.exp_add, hLc]; ring
  let T : ι → Set (SLn 𝕜 n) := fun μ => toMeasurable ν (A μ)
  have hle : ∀ x : SLn 𝕜 n, ‖(HarishChandraXi₃ x.1 : ℂ)‖ₑ ^ p ≤ ∑' μ, (T μ).indicator (fun _ => w μ) x := by
    intro x
    obtain ⟨μ, h1, h2⟩ := pt x
    refine le_trans ?_ (ENNReal.le_tsum μ)
    rw [Set.indicator_of_mem (subset_toMeasurable ν _ h1)]
    have : ‖(HarishChandraXi₃ x.1 : ℂ)‖ₑ = ENNReal.ofReal (HarishChandraXi₃ x.1) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (xi_nonneg _)]
    rw [this, ENNReal.ofReal_rpow_of_nonneg (xi_nonneg _) p0.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (xi_nonneg _) h2 p0.le)
  calc ∫⁻ x, ‖(HarishChandraXi₃ x.1 : ℂ)‖ₑ ^ p ∂ν ≤ ∫⁻ x, ∑' μ, (T μ).indicator (fun _ => w μ) x ∂ν := lintegral_mono hle
    _ = ∑' μ, w μ * ν (A μ) := by
      rw [lintegral_tsum fun μ => (measurable_const.indicator (measurableSet_toMeasurable _ _)).aemeasurable]
      refine tsum_congr fun μ => ?_
      rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
    _ ≤ ∑' μ : ι, ENNReal.ofReal (Lc ^ p * |D| * Real.exp (-((p - 2) / 2) * rh 𝕜 (r μ))) := by
      refine ENNReal.tsum_le_tsum fun μ => ?_
      have h3 : ν (A μ) ≤ ENNReal.ofReal (|D| * Real.exp (2 * rh 𝕜 (r μ))) :=
        (hD (r μ) (dg (r μ)) (fun a b h => Int.cast_mono (μ.2.1 h)) rfl).trans
          (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self D))
      refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hL (Real.exp_pos _).le, ← Real.exp_mul]
      congr 1
      have : Real.exp (-(1 - η) * rh 𝕜 (r μ) * p) * Real.exp (2 * rh 𝕜 (r μ)) =
          Real.exp (-((p - 2) / 2) * rh 𝕜 (r μ)) := by
        rw [← Real.exp_add]
        congr 1
        linear_combination (-rh 𝕜 (r μ)) * e1
      rw [← this]; ring
    _ < ⊤ := ((hS n _ ε0).mul_left _).tsum_ofReal_lt_top
theorem xiIntegrabilityOfKAK_holds (𝕜 : Type) [RCLike 𝕜] : XiIntegrabilityOfKAK 𝕜 := fun hK hB hV hS n => by
  unfold RamanujanSelberg.L2e
  let _ : MeasurableSpace (SLn 𝕜 n) := borel _
  have : BorelSpace (SLn 𝕜 n) := ⟨rfl⟩
  intro ν hν p hp
  exact XiIntegrability.memLp_aux hK hB hV hS n ν hp
end RamanujanSelberg.HarishChandraXiIntegrability
end
end
section
namespace RamanujanSelberg
theorem l2I : L2I := StandardModuleCoefficientBound.archimedeanAlmostSquareIntegrable_of_sub fun 𝕜 _ =>
  ⟨HarishChandraXiIntegrability.kakDecomposition_holds 𝕜, HarishChandraXiIntegrability.ser 𝕜, HarishChandraXiIntegrability.sph 𝕜, HarishChandraXiIntegrability.minorBoundOfSpherical_holds 𝕜, HarishChandraXiIntegrability.xiI 𝕜, HarishChandraXiIntegrability.cov 𝕜, HarishChandraXiIntegrability.lat 𝕜, HarishChandraXiIntegrability.volumeBoundOfCoveringAndLattice_holds 𝕜, HarishChandraXiIntegrability.xiIntegrabilityOfKAK_holds 𝕜⟩
end RamanujanSelberg
end
