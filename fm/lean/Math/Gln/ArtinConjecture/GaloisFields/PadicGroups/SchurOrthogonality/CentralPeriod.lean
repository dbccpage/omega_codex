import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.SeriesRegrouping
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.IntegralsModuloCentre
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.a5y_x3cont2
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem prod_zpow_eq_zpow_sum {ι : Type} {q : ℂ} (hq : q ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, q ^ f i = q ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq]

theorem sum_e (n : ℕ) : ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.val : ℤ)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((n : ℤ) - 1 - 2 * (i : ℤ))) n]
  have h : ∀ N : ℕ, ∑ i ∈ Finset.range N, (2 * (i : ℤ)) = N * (N - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul]
  ring

theorem wt (a : Fin n → ℤ) (c : ℤ) :
    (∏ i : Fin n, (x.q : ℂ) ^ (((n : ℤ) - 1 - 2 * (i.val : ℤ)) * (a i + c))) =
      ∏ i : Fin n, (x.q : ℂ) ^ (((n : ℤ) - 1 - 2 * (i.val : ℤ)) * a i) := by
  have hq : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by exact_mod_cast (q_pos (x := x)).ne')
  simp only [mul_add, zpow_add₀ hq, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum hq, ← Finset.sum_mul, sum_e, zero_mul, zpow_zero,
    mul_one]

theorem sum_sub (a : Fin n → ℤ) (c : ℤ) : ∑ i, (a i - c) = ∑ i, a i - n * c := by
  simp [Finset.sum_sub_distrib, mul_comm]

def sh (t : ℤ) (a : Fin n → ℤ) : Fin n → ℤ := fun i => a i - (∑ j, a j - t) / n

theorem sh_mem (hn : 0 < n) (t : ℤ) (a : Fin n → ℤ) : t ≤ ∑ i, sh t a i ∧ ∑ i, sh t a i < t + n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  simp only [sh]
  rw [sum_sub]
  have e1 := Int.emod_def (∑ j, a j - t) n
  have e2 := Int.emod_nonneg (∑ j, a j - t) hn'.ne'
  have e3 := Int.emod_lt_of_pos (∑ j, a j - t) hn'
  constructor <;> linarith

theorem hdiv (hn : 0 < n) {r t : ℤ} (q : ℤ) (h : t ≤ r ∧ r < t + n) : (r - n * q - t) / n = -q := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : r - n * q - t = (r - t) + (-q) * n := by ring
  rw [e, Int.add_mul_ediv_right _ _ hn', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem sh_sh (hn : 0 < n) {s t : ℤ} (a : Fin n → ℤ) (ha : s ≤ ∑ i, a i ∧ ∑ i, a i < s + n) : sh s (sh t a) = a := by
  funext i
  simp only [sh]
  rw [sum_sub, hdiv hn _ ha]
  ring

def wEq (hn : 0 < n) (s t : ℤ) :
    ({a : Fin n → ℤ | s ≤ ∑ i, a i ∧ ∑ i, a i < s + n} : Set (Fin n → ℤ)) ≃
      ({a : Fin n → ℤ | t ≤ ∑ i, a i ∧ ∑ i, a i < t + n} : Set (Fin n → ℤ)) where
  toFun a := ⟨sh t a.1, sh_mem hn t a.1⟩
  invFun b := ⟨sh s b.1, sh_mem hn s b.1⟩
  left_inv a := Subtype.ext (sh_sh hn a.1 a.2)
  right_inv b := Subtype.ext (sh_sh hn b.1 b.2)

open scoped Classical in
theorem centralPeriod_integral_eq_tsum (D : LocalCorrespondence.Ms x) (F : x.G n → ℂ) (P : x.G n → Prop) (t : ℤ)
    (hP : ∀ μ k, P (pt D μ k) ↔ (t ≤ ∑ i, μ i ∧ ∑ i, μ i < t + n)) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun g => if P g then F g else 0) =
      ∑' a : ({a : Fin n → ℤ | t ≤ ∑ i, a i ∧ ∑ i, a i < t + n} : Set (Fin n → ℤ)),
        (∏ i, (x.q : ℂ) ^ (((n : ℤ) - 1 - 2 * (i.val : ℤ)) * a.1 i)) *
          ∫ k, F (pt D a.1 k) ∂D.dk n := by
  rw [tsum_subtype ({a : Fin n → ℤ | t ≤ ∑ i, a i ∧ ∑ i, a i < t + n} : Set (Fin n → ℤ))
    (fun a => (∏ i, (x.q : ℂ) ^ (((n : ℤ) - 1 - 2 * (i.val : ℤ)) * a i)) *
      ∫ k, F (pt D a k) ∂D.dk n)]
  unfold LocalCorrespondence.iwasawaIntegral₂
  congr 1
  funext a
  simp only [ev_pt, hP]
  by_cases h : t ≤ ∑ i, a i ∧ ∑ i, a i < t + n
  · rw [Set.indicator_of_mem (show a ∈ {a : Fin n → ℤ | t ≤ ∑ i, a i ∧ ∑ i, a i < t + n} from h)]
    simp [h]
  · rw [Set.indicator_of_notMem (show a ∉ {a : Fin n → ℤ | t ≤ ∑ i, a i ∧ ∑ i, a i < t + n} from h)]
    simp [h]

theorem win (D : LocalCorrespondence.Ms x) (hn : 0 < n) (F : x.G n → ℂ)
    (hF : ∀ (c : ℤ) (μ : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n), F (pt D (fun i => μ i + c) k) = F (pt D μ k))
    (P P' : x.G n → Prop) (s s' : ℤ)
    (hP : ∀ μ k, P (pt D μ k) ↔ (s ≤ ∑ i, μ i ∧ ∑ i, μ i < s + n))
    (hP' : ∀ μ k, P' (pt D μ k) ↔ (s' ≤ ∑ i, μ i ∧ ∑ i, μ i < s' + n)) :
    (open scoped Classical in LocalCorrespondence.iwasawaIntegral₂ D (fun g => if P g then F g else 0)) =
      (open scoped Classical in LocalCorrespondence.iwasawaIntegral₂ D (fun g => if P' g then F g else 0)) := by
  rw [centralPeriod_integral_eq_tsum D F P s hP, centralPeriod_integral_eq_tsum D F P' s' hP', ← (wEq hn s s').tsum_eq]
  congr 1
  funext a
  have e : sh s' a.1 = fun i => a.1 i + (-((∑ j, a.1 j - s') / n)) := by
    funext i
    simp [sh, sub_eq_add_neg]
  simp only [wEq, Equiv.coe_fn_mk, e, wt, hF]

theorem zpow_mem_period_iff {e : ℤ} : ((x.q : ℝ) ^ (-(n : ℤ)) < (x.q : ℝ) ^ e ∧ (x.q : ℝ) ^ e ≤ 1) ↔ (-(n : ℤ) < e ∧ e ≤ 0) := by
  have hq := q_gt_one (x := x)
  rw [zpow_lt_zpow_iff_right₀ hq, show (1 : ℝ) = (x.q : ℝ) ^ (0 : ℤ) from (zpow_zero _).symm,
    zpow_le_zpow_iff_right₀ hq]

theorem norm_det_torus_mul_compact₂ (D : LocalCorrespondence.Ms x) (μ : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n) :
    ‖(pt D μ k).val.det‖ = (x.q : ℝ) ^ (-(∑ i, μ i)) := norm_det_pt D μ k

theorem norm_det_inv_eq_zpow_sum (D : LocalCorrespondence.Ms x) (μ : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n) :
    ‖((pt D μ k)⁻¹).val.det‖ = (x.q : ℝ) ^ (∑ i, μ i) := by
  rw [Matrix.coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, norm_det_torus_mul_compact₂, _root_.zpow_neg, inv_inv]

theorem shift₁ (D : LocalCorrespondence.Ms x) (hn : 0 < n) (F : x.G n → ℂ)
    (hF : ∀ (c : ℤ) (μ : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n), F (pt D (fun i => μ i + c) k) = F (pt D μ k)) (d : x.G n) :
    (open scoped Classical in LocalCorrespondence.iwasawaIntegral₂ D (fun g => if ArtinGaloisProofs.SupercuspidalFixedPlace.InCentralPeriodShell (d * g) then F g else 0)) =
      (open scoped Classical in LocalCorrespondence.iwasawaIntegral₂ D (fun g => if ArtinGaloisProofs.SupercuspidalFixedPlace.InCentralPeriodShell g then F g else 0)) := by
  obtain ⟨j, hj⟩ := norm_exp (x := x) (det_ne d)
  have hq : (x.q : ℝ) ≠ 0 := (q_pos (x := x)).ne'
  refine win D hn F hF _ _ (-j) 0 (fun μ k => ?_) (fun μ k => ?_)
  · simp only [ArtinGaloisProofs.SupercuspidalFixedPlace.InCentralPeriodShell, Units.val_mul, det_mul, norm_mul, hj, norm_det_torus_mul_compact₂, ← zpow_add₀ hq]
    rw [zpow_mem_period_iff]
    omega
  · simp only [ArtinGaloisProofs.SupercuspidalFixedPlace.InCentralPeriodShell, norm_det_torus_mul_compact₂]
    rw [zpow_mem_period_iff]
    omega

theorem shift₂ (D : LocalCorrespondence.Ms x) (hn : 0 < n) (F : x.G n → ℂ)
    (hF : ∀ (c : ℤ) (μ : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n), F (pt D (fun i => μ i + c) k) = F (pt D μ k)) (d : x.G n) :
    (open scoped Classical in LocalCorrespondence.iwasawaIntegral₂ D (fun g => if ArtinGaloisProofs.SupercuspidalFixedPlace.InCentralPeriodShell (g⁻¹ * d) then F g else 0)) =
      (open scoped Classical in LocalCorrespondence.iwasawaIntegral₂ D (fun g => if ArtinGaloisProofs.SupercuspidalFixedPlace.InCentralPeriodShell g⁻¹ then F g else 0)) := by
  obtain ⟨j, hj⟩ := norm_exp (x := x) (det_ne d)
  have hq : (x.q : ℝ) ≠ 0 := (q_pos (x := x)).ne'
  refine win D hn F hF _ _ (j + 1 - n) (1 - n) (fun μ k => ?_) (fun μ k => ?_)
  · simp only [ArtinGaloisProofs.SupercuspidalFixedPlace.InCentralPeriodShell, Units.val_mul, det_mul, norm_mul, hj, norm_det_inv_eq_zpow_sum, ← zpow_add₀ hq]
    rw [zpow_mem_period_iff]
    omega
  · simp only [ArtinGaloisProofs.SupercuspidalFixedPlace.InCentralPeriodShell, norm_det_inv_eq_zpow_sum]
    rw [zpow_mem_period_iff]
    omega

end ArtinGaloisProofs.SplitSchurOrthogonality
