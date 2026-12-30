import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.AdelicComponents
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ExtensionByZero
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem pow_le_q {q : ℝ} (hq : 1 < q) (D : ℕ) : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ D ≤ K * q ^ x := by
  have hq0 : 0 < q := by linarith
  have hγ : 0 < Real.log q := Real.log_pos hq
  set γ := Real.log q
  refine ⟨(D.factorial : ℝ) / γ ^ D * Real.exp γ, by positivity, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (γ * (1 + x)) (by positivity) D
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [Real.rpow_def_of_pos hq0]
  have hg : 0 < γ ^ D := by positivity
  calc (1 + x) ^ D = (γ ^ D * (1 + x) ^ D) / γ ^ D := by field_simp
    _ ≤ (Real.exp (γ * (1 + x)) * (D.factorial : ℝ)) / γ ^ D := by gcongr
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring
theorem norm_evalAtPlace_torusEntry_inv (μ : LocalCocharacter n v) (l : Fin n) (w : Ov v) : ‖evO w ((tU μ l)⁻¹).val‖ = residueCardAbove v ^ (μ w l) := by
  have n1 := norm_evalAt_uniformiserPower μ l w
  have m := congrArg (fun x => ‖evO w x‖) (tU μ l).inv_mul
  simp only [map_mul, norm_mul, map_one, norm_one, n1] at m
  have hz : residueCardAbove v ^ (-μ w l) * residueCardAbove v ^ (μ w l) = 1 := by rw [← zpow_add₀ (residueCardAbove_pos₂ v).ne']; simp
  calc ‖evO w ((tU μ l)⁻¹).val‖ = ‖evO w ((tU μ l)⁻¹).val‖ * (residueCardAbove v ^ (-μ w l) * residueCardAbove v ^ (μ w l)) := by rw [hz, mul_one]
    _ = (‖evO w ((tU μ l)⁻¹).val‖ * residueCardAbove v ^ (-μ w l)) * residueCardAbove v ^ (μ w l) := by ring
    _ = _ := by rw [m, one_mul]
theorem mu_bd {h u k : LocalSiegelLevi n v} {μ : LocalCocharacter n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v) (hu : UniT u) (e : h = u * tA μ * k) {r : ℝ}
    (hr : 0 ≤ r) (h1 : Bd r h.val) (h2 : Bd r (h⁻¹).val) (w : Ov v) (l : Fin n) :
    residueCardAbove v ^ (-μ w l) ≤ r ∧ residueCardAbove v ^ (μ w l) ≤ r := by
  have hg1 : u * tA μ = h * k⁻¹ := by rw [e]; group
  have hg2 : (tA μ)⁻¹ * u⁻¹ = k * h⁻¹ := by rw [e]; group
  have b1 : Bd r (u * tA μ).val := by
    rw [hg1, Units.val_mul]
    simpa using Bd.mul hr zero_le_one h1 (mem_KA'.1 (inv_mem hk)).1
  have b2 : Bd r ((tA μ)⁻¹ * u⁻¹).val := by
    rw [hg2, Units.val_mul]
    simpa using Bd.mul zero_le_one hr (mem_KA'.1 hk).1 h2
  have d1 : (u * tA μ).val l l = (tU μ l).val := by
    rw [Units.val_mul, cocharacterTorusElement_eq_diagonal, diagonalGL_val, mul_diagonal, hu l l le_rfl]; simp
  have d2 : ((tA μ)⁻¹ * u⁻¹).val l l = ((tU μ l)⁻¹).val := by
    rw [Units.val_mul, cocharacterTorusElement_eq_diagonal, ← diagonalGL_inv₃, diagonalGL_val, diagonal_mul, hu.inv l l le_rfl]; simp
  have n1 := norm_evalAt_uniformiserPower μ l w
  constructor
  · rw [← n1]
    have := b1 l l
    rw [d1] at this
    exact (norm_semilocalEval_le _ _).trans this
  · have := b2 l l
    rw [d2] at this
    exact le_trans (le_of_eq (norm_evalAtPlace_torusEntry_inv μ l w).symm) ((norm_semilocalEval_le w _).trans this)
theorem W_bd (B : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (C : ℝ) (c : ℤ) (D : ℕ), ∃ C', 0 ≤ C' ∧ ∀ (ψ : Psi v) (W : FnL n v),
    WhL ψ W → SemilocalWhittakerBound B C c D W → ∀ (h : LocalSiegelLevi n v) (r : ℝ), 1 ≤ r → Bd r h.val → Bd r (h⁻¹).val → ‖W h‖ ≤ C' * r ^ M := by
  have hq := one_lt_placeResidueCard v
  have hq0 := residueCardAbove_pos₂ v
  set q := residueCardAbove v
  set m : ℝ := (Fintype.card (Ov v) : ℝ) * n
  have hm : 0 ≤ m := by positivity
  set A : ℝ := (n : ℝ) + |B| + 1
  have hA : 0 ≤ A := by positivity
  refine ⟨A * m, by positivity, fun C c D => ?_⟩
  obtain ⟨K, hK0, hK⟩ := pow_le_q hq D
  refine ⟨|C| * K, by positivity, fun ψ W hW hB h r hr h1 h2 => ?_⟩
  obtain ⟨u, μ, k, hk, hu, e⟩ := iwasawa_levi h
  have hr0 : 0 < r := by linarith
  set L := Real.logb q r
  have hL : q ^ L = r := Real.rpow_logb hq0 hq.ne' hr0
  have hL0 : 0 ≤ L := Real.logb_nonneg hq hr
  have hμ : ∀ w l, |(μ w l : ℝ)| ≤ L := fun w l => by
    obtain ⟨a1, a2⟩ := mu_bd hk hu e hr0.le h1 h2 w l
    rw [← hL, ← Real.rpow_intCast, Real.rpow_le_rpow_left_iff hq] at a1 a2
    push_cast at a1
    exact abs_le.2 ⟨by linarith, a2⟩
  set Sw : Ov v → ℝ := fun w => ∑ i, |(μ w i : ℝ)|
  have hSw : ∀ w, 0 ≤ Sw w := fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set S : ℝ := ∑ w, Sw w
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => hSw w
  have hSL : S ≤ m * L := by
    calc S ≤ ∑ w : Ov v, ∑ i : Fin n, L := Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ => hμ w i
      _ = m * L := by simp [m, Finset.sum_const, Finset.card_univ]; ring
  have hδ : ∀ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (B * Sw w) ≤ q ^ (((n : ℝ) + |B|) * Sw w) := fun w => by
    rw [qv_placeOver_eq_qE, δnh, qv_placeOver_eq_qE, ← Real.rpow_sum_of_pos hq0, ← Real.rpow_add hq0]
    refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
    have t1 : ∑ i : Fin n, -(((n : ℝ) - 1) / 2 - i) * (μ w i : ℝ) ≤ n * Sw w := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      have hi0 : (0 : ℝ) ≤ (i : ℕ) := by positivity
      have hc : |-(((n : ℝ) - 1) / 2 - (i : ℕ))| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
      calc -(((n : ℝ) - 1) / 2 - (i : ℕ)) * (μ w i : ℝ) ≤ |-(((n : ℝ) - 1) / 2 - (i : ℕ)) * (μ w i : ℝ)| := le_abs_self _
        _ = |-(((n : ℝ) - 1) / 2 - (i : ℕ))| * |(μ w i : ℝ)| := abs_mul _ _
        _ ≤ n * |(μ w i : ℝ)| := by gcongr
    have t2 : B * Sw w ≤ |B| * Sw w := mul_le_mul_of_nonneg_right (le_abs_self _) (hSw w)
    linarith
  have hP : (∏ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (B * Sw w)) ≤ q ^ (((n : ℝ) + |B|) * S) := by
    have e2 : q ^ (((n : ℝ) + |B|) * S) = ∏ w : Ov v, q ^ (((n : ℝ) + |B|) * Sw w) := by
      rw [← Real.rpow_sum_of_pos hq0, Finset.mul_sum]
    rw [e2]
    refine Finset.prod_le_prod₀ (fun w _ => ?_) fun w _ => hδ w
    exact mul_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (residueCard_pos₃ _) _).le) (Real.rpow_pos_of_pos (residueCard_pos₃ _) _).le
  have hP0 : 0 ≤ ∏ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (B * Sw w) := Finset.prod_nonneg fun w _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (residueCard_pos₃ _) _).le) (Real.rpow_pos_of_pos (residueCard_pos₃ _) _).le
  have hD0 : 0 ≤ (1 + S) ^ D := by positivity
  have e1 : ‖W h‖ = ‖W (tA μ * k)‖ := by
    rw [e, mul_assoc, hW u hu, norm_mul, norm_semilocalAddChar, one_mul]
  rw [e1]
  calc ‖W (tA μ * k)‖ ≤ C * (∏ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (B * Sw w)) * (1 + S) ^ D := (hB μ k hk).2
    _ ≤ |C| * (∏ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (B * Sw w)) * (1 + S) ^ D := by
        gcongr; exact le_abs_self _
    _ ≤ |C| * q ^ (((n : ℝ) + |B|) * S) * (K * q ^ S) := by
        gcongr; exact hK S hS0
    _ = |C| * K * q ^ (A * S) := by
        rw [mul_mul_mul_comm, ← Real.rpow_add hq0]
        simp only [A]; ring_nf
    _ ≤ |C| * K * r ^ (A * m) := by
        rw [← hL, ← Real.rpow_mul hq0.le]
        have h3 : A * S ≤ L * (A * m) := by nlinarith [mul_le_mul_of_nonneg_left hSL hA]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le h3) (by positivity)
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem enorm_le_of {x : ℂ} {r : ℝ} (h : ‖x‖ ≤ r) : ‖x‖ₑ ≤ ENNReal.ofReal r := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h
def Sh (n : ℕ) (v : V E) (k : ℕ) : Set (Skew n (SemilocalCompletion v)) := {b | Bd (residueCardAbove v ^ (2 * k)) b.1}
def dv (n : ℕ) (v : V E) : ℕ := Fintype.card (Ov v) * n * n
theorem Sh_closed (k : ℕ) : IsClosed (Sh n v k) := by
  simp only [Sh, Bd, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le (continuous_subtype_val.matrix_elem i j).norm continuous_const
theorem Sh_meas (k : ℕ) : MeasurableSet (Sh n v k) := (Sh_closed k).measurableSet
theorem Sh_vol (h : IsUnramifiedAdditiveDatum ψ) (k : ℕ) : volU n v (Sh n v k) ≤ ENNReal.ofReal (residueCardAbove v ^ (k * dv n v)) := by
  have hq0 := residueCardAbove_pos₂ v
  set μ : LocalCocharacter n v := fun _ _ => -(k : ℤ) with hμ
  have hab : abA (tA μ) = residueCardAbove v ^ (Fintype.card (Ov v) * (n * k)) := by
    rw [absDet_torus_eq_prod_zpow]
    have e : ∀ w : Ov v, qv w.1 ^ (-∑ i, μ w i) = residueCardAbove v ^ (n * k) := fun w => by
      rw [qv_placeOver_eq_qE]
      have : -∑ i, μ w i = ((n * k : ℕ) : ℤ) := by simp [hμ]
      rw [this, zpow_natCast]
    simp only [e, Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, mul_comm]
  have hsub : Sh n v k ⊆ {b | ∀ i j, ‖(skC ((tA μ)⁻¹).val b).1 i j‖ ≤ 1} := fun b hb i j => by
    refine semilocalCompletion_norm_le_iff.2 fun w => ?_
    have e : (skC ((tA μ)⁻¹).val b).1 i j = ((tU μ i)⁻¹).val * b.1 i j * star ((tU μ j)⁻¹).val := by
      show (((tA μ)⁻¹).val * b.1 * ((tA μ)⁻¹).valᴴ) i j = _
      have D : ((tA μ)⁻¹).val = diagonal fun i => ((tU μ i)⁻¹).val := by rw [cocharacterTorusElement_eq_diagonal, ← diagonalGL_inv₃, diagonalGL_val]; rfl
      rw [D, diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
    rw [e, map_mul, map_mul, norm_mul, norm_mul, norm_semilocalEval_star, norm_evalAtPlace_torusEntry_inv, norm_evalAtPlace_torusEntry_inv]
    have h1 : ‖evO w (b.1 i j)‖ ≤ residueCardAbove v ^ (2 * k) := (norm_semilocalEval_le _ _).trans (hb i j)
    have h2 : residueCardAbove v ^ (μ w i) * residueCardAbove v ^ (2 * k) * residueCardAbove v ^ (μ (cO w) j) = 1 := by
      simp only [hμ]
      rw [_root_.zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [← h2]
    gcongr
  refine (measure_mono hsub).trans ?_
  rw [skewVolume_torus_conj_unitBall h μ, hab, dv, ← pow_mul]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  congr 1
  ring
theorem exists_big {k : ℕ} {b : Skew n (SemilocalCompletion v)} (hb : b ∉ Sh n v k) : ∃ i j, residueCardAbove v ^ (2 * k + 1) ≤ ‖b.1 i j‖ := by
  simp only [Sh, Bd, Set.mem_ofPred_eq, not_forall, not_le] at hb
  obtain ⟨i, j, h⟩ := hb
  refine ⟨i, j, ?_⟩
  have : ∃ w, residueCardAbove v ^ (2 * k) < ‖evO w (b.1 i j)‖ := by
    by_contra hc
    push Not at hc
    exact absurd (semilocalCompletion_norm_le_iff.2 hc) (not_le.2 h)
  obtain ⟨w, hw⟩ := this
  have hx : evO w (b.1 i j) ≠ 0 := fun e => by
    rw [e, norm_zero] at hw
    exact absurd hw (not_lt.2 (by have := residueCardAbove_pos₂ v; positivity))
  obtain ⟨m, hm⟩ := exists_norm_zpow hx
  rw [qv_placeOver_eq_qE] at hm
  rw [hm, ← zpow_natCast] at hw
  have hlt := (zpow_lt_zpow_iff_right₀ (one_lt_placeResidueCard v)).1 hw
  refine le_trans ?_ (norm_semilocalEval_le w _)
  rw [hm, ← zpow_natCast]
  exact zpow_le_zpow_right₀ (one_lt_placeResidueCard v).le (by push_cast at hlt ⊢; omega)
theorem exists_Sh (b : Skew n (SemilocalCompletion v)) : ∃ k, b ∈ Sh n v k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖b.1 i j‖) (one_lt_placeResidueCard v)
  refine ⟨k, fun i j => ?_⟩
  have h1 : ‖b.1 i j‖ ≤ ∑ i, ∑ j, ‖b.1 i j‖ :=
    (Finset.single_le_sum (f := fun j => ‖b.1 i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖b.1 i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  exact h1.trans (hk.le.trans (pow_le_pow_right₀ (one_lt_placeResidueCard v).le (by omega)))
def InverseSquareGeometricSum (v : V E) : ℝ := ∑' k : ℕ, ((residueCardAbove v)⁻¹ ^ 2) ^ k
theorem summable_qE_inv_sq_pow : Summable fun k : ℕ => ((residueCardAbove v)⁻¹ ^ 2) ^ k := by
  have h1 := one_lt_placeResidueCard v
  have h0 := residueCardAbove_pos₂ v
  refine summable_geometric_of_lt_one (by positivity) ?_
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h1) (by norm_num)
theorem zero_le_Gq : 0 ≤ InverseSquareGeometricSum v := tsum_nonneg fun k => by have := residueCardAbove_pos₂ v; positivity
theorem shell_term (k : ℕ) : ((residueCardAbove v ^ (2 * k + 1))⁻¹) ^ (dv n v + 1) * residueCardAbove v ^ ((k + 1) * dv n v) ≤ ((residueCardAbove v)⁻¹ ^ 2) ^ k := by
  have h1 := one_lt_placeResidueCard v
  have h0 := residueCardAbove_pos₂ v
  set d := dv n v
  have e : ((residueCardAbove v)⁻¹ ^ 2) ^ k = (residueCardAbove v ^ (2 * k))⁻¹ := by rw [inv_pow, inv_pow, ← pow_mul]
  rw [e, inv_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ h1.le (by nlinarith)
theorem shell_tail (h : IsUnramifiedAdditiveDatum ψ) {F : Skew n (SemilocalCompletion v) → ℂ} {A Y : ℝ} (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (hF : ∀ k b, b ∉ Sh n v k → ‖F b‖ ≤ A * Y * ((residueCardAbove v ^ (2 * k + 1))⁻¹) ^ (dv n v + 1)) :
    ∫⁻ b in (Sh n v 0)ᶜ, ‖F b‖ₑ ∂volU n v ≤ ENNReal.ofReal (A * Y * InverseSquareGeometricSum v) := by
  classical
  have h0 := residueCardAbove_pos₂ v
  set c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (A * Y * ((residueCardAbove v ^ (2 * k + 1))⁻¹) ^ (dv n v + 1))
  have hpt : ∀ b ∈ (Sh n v 0)ᶜ, ‖F b‖ₑ ≤ ∑' k, (Sh n v (k + 1)).indicator (fun _ => c k) b := fun b hb => by
    have hex : ∃ k, b ∈ Sh n v (k + 1) := by
      obtain ⟨k, hk⟩ := exists_Sh b
      refine ⟨k, fun i j => (hk i j).trans (pow_le_pow_right₀ (one_lt_placeResidueCard v).le (by omega))⟩
    set k := Nat.find hex
    have hk := Nat.find_spec hex
    have hnk : b ∉ Sh n v k := by
      rcases Nat.eq_zero_or_pos k with e | e
      · rw [e]; exact hb
      · have := Nat.find_min hex (m := k - 1) (by omega)
        rwa [Nat.sub_add_cancel e] at this
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [Set.indicator_of_mem hk]
    exact enorm_le_of (hF k b hnk)
  calc ∫⁻ b in (Sh n v 0)ᶜ, ‖F b‖ₑ ∂volU n v
      ≤ ∫⁻ b in (Sh n v 0)ᶜ, ∑' k, (Sh n v (k + 1)).indicator (fun _ => c k) b ∂volU n v :=
        setLIntegral_mono' (Sh_meas 0).compl hpt
    _ ≤ ∫⁻ b, ∑' k, (Sh n v (k + 1)).indicator (fun _ => c k) b ∂volU n v := setLIntegral_le_lintegral _ _
    _ = ∑' k, c k * volU n v (Sh n v (k + 1)) := by
        rw [lintegral_tsum fun k => (measurable_const.indicator (Sh_meas _)).aemeasurable]
        exact tsum_congr fun k => lintegral_indicator_const (Sh_meas _) _
    _ ≤ ∑' k, ENNReal.ofReal (A * Y * ((residueCardAbove v)⁻¹ ^ 2) ^ k) := ENNReal.tsum_le_tsum fun k => by
        refine (mul_le_mul_right (Sh_vol h (k + 1)) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := shell_term (n := n) (v := v) k
        calc _ = A * Y * (((residueCardAbove v ^ (2 * k + 1))⁻¹) ^ (dv n v + 1) * residueCardAbove v ^ ((k + 1) * dv n v)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    _ = ENNReal.ofReal (A * Y * InverseSquareGeometricSum v) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (summable_qE_inv_sq_pow.mul_left _), tsum_mul_left, InverseSquareGeometricSum]
theorem shell_int (h : IsUnramifiedAdditiveDatum ψ) {F : Skew n (SemilocalCompletion v) → ℂ} {A A0 Y : ℝ} (hm : AEStronglyMeasurable F (volU n v)) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (hF0 : ∀ b, ‖F b‖ ≤ A0)
    (hF : ∀ k b, b ∉ Sh n v k → ‖F b‖ ≤ A * Y * ((residueCardAbove v ^ (2 * k + 1))⁻¹) ^ (dv n v + 1)) :
    Integrable F (volU n v) := by
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, ← lintegral_add_compl _ (Sh_meas (n := n) (v := v) 0)]
  refine ENNReal.add_lt_top.2 ⟨?_, (shell_tail h hA hY hF).trans_lt ENNReal.ofReal_lt_top⟩
  calc ∫⁻ b in Sh n v 0, ‖F b‖ₑ ∂volU n v ≤ ∫⁻ b in Sh n v 0, ENNReal.ofReal A0 ∂volU n v :=
        lintegral_mono fun b => enorm_le_of (hF0 b)
    _ = ENNReal.ofReal A0 * volU n v (Sh n v 0) := by rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((Sh_vol h 0).trans_lt ENNReal.ofReal_lt_top)
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem pt_bd (h : IsUnramifiedAdditiveDatum ψ) {M C' : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C') {s : ℂ} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec ⊤ s f)
    (hK : ∀ k ∈ EvenUnitaryIntegralPoints n v, ∀ (g : LocalSiegelLevi n v) (r : ℝ), 1 ≤ r → Bd r g.val → Bd r (g⁻¹).val → ‖f k g‖ ≤ C' * r ^ M)
    (b : Skew n (SemilocalCompletion v)) (y : LocalSiegelLevi n v) {ry : ℝ} (h1 : 1 ≤ ry) (h2 : Bd ry y.val) (h3 : Bd ry (y⁻¹).val) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧ Bd D⁻¹ b.1 ∧
      ‖f ((w0 n _)⁻¹ * nH b) y‖ ≤ C' * ry ^ M * D ^ (s.re + n / 2 - M) := by
  obtain ⟨a, β, k, hk, e⟩ := iwasawa_evenUnitary h ((w0 n (SemilocalCompletion v))⁻¹ * nH b)
  obtain ⟨ha, hD, hI, hb⟩ := iwasawa_component_bounds hk e
  have hp := absDet_pos₃ a
  refine ⟨abA a, hp, hD, hb, ?_⟩
  have hr0 : 0 < ry := by linarith
  have hDi : 1 ≤ (abA a)⁻¹ := (one_le_inv₀ hp).2 hD
  have hb1 : ‖f k (y * a)‖ ≤ C' * (ry * (abA a)⁻¹) ^ M := by
    refine hK k hk _ _ (one_le_mul_of_one_le_of_one_le h1 hDi) ?_ ?_
    · rw [Units.val_mul]
      refine (Bd.mul hr0.le zero_le_one h2 ha).mono ?_
      rw [mul_one]
      exact le_mul_of_one_le_right hr0.le hDi
    · rw [_root_.mul_inv_rev, Units.val_mul]
      refine (Bd.mul (by positivity) hr0.le hI h3).mono (le_of_eq (mul_comm _ _))
  rw [e, hf.2.1, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  have hre : (s + (n : ℂ) / 2).re = s.re + n / 2 := by simp
  rw [hre]
  have e2 : rt a (f k) y = f k (y * a) := rfl
  rw [Real.mul_rpow hr0.le (by positivity), Real.inv_rpow hp.le] at hb1
  rw [e2, Real.rpow_sub hp]
  calc _ ≤ abA a ^ (s.re + n / 2) * (C' * (ry ^ M * (abA a ^ M)⁻¹)) :=
        mul_le_mul_of_nonneg_left hb1 (Real.rpow_pos_of_pos hp _).le
    _ = _ := by rw [div_eq_mul_inv]; ring
theorem est (h : IsUnramifiedAdditiveDatum ψ) {M C' : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C') {s : ℂ} {f : LocalEvenUnitary n v → FnL n v}
    (hs : M + dv n v + 1 < s.re) (hf : IsSec ⊤ s f)
    (hK : ∀ k ∈ EvenUnitaryIntegralPoints n v, ∀ (g : LocalSiegelLevi n v) (r : ℝ), 1 ≤ r → Bd r g.val → Bd r (g⁻¹).val → ‖f k g‖ ≤ C' * r ^ M)
    (y : LocalSiegelLevi n v) {ry : ℝ} (h1 : 1 ≤ ry) (h2 : Bd ry y.val) (h3 : Bd ry (y⁻¹).val) :
    (∀ b, ‖f ((w0 n _)⁻¹ * nH b) y‖ ≤ C' * ry ^ M) ∧ ∀ k b, b ∉ Sh n v k → ‖f ((w0 n _)⁻¹ * nH b) y‖ ≤
      C' * ry ^ M * residueCardAbove v ^ (-(s.re - (M + dv n v + 1))) * ((residueCardAbove v ^ (2 * k + 1))⁻¹) ^ (dv n v + 1) := by
  have hq := one_lt_placeResidueCard v
  have hq0 := residueCardAbove_pos₂ v
  have hr0 : 0 < ry := by linarith
  have hA : 0 ≤ C' * ry ^ M := mul_nonneg hC (Real.rpow_pos_of_pos hr0 _).le
  set ς := s.re - (M + dv n v + 1) with hς
  have hς0 : 0 < ς := by linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  constructor
  · intro b
    obtain ⟨D, d0, d1, hb, hB⟩ := pt_bd h hM hC hf hK b y h1 h2 h3
    refine hB.trans (mul_le_of_le_one_right hA (Real.rpow_le_one d0.le d1 ?_))
    have : (0 : ℝ) ≤ dv n v := by positivity
    linarith
  · intro k b hbk
    obtain ⟨D, d0, d1, hb, hB⟩ := pt_bd h hM hC hf hK b y h1 h2 h3
    obtain ⟨i, j, hij⟩ := exists_big hbk
    have hqk : 0 < residueCardAbove v ^ (2 * k + 1) := by positivity
    have hDt : D ≤ (residueCardAbove v ^ (2 * k + 1))⁻¹ := (le_inv_comm₀ hqk d0).1 (hij.trans (hb i j))
    have htq : (residueCardAbove v ^ (2 * k + 1))⁻¹ ≤ (residueCardAbove v)⁻¹ :=
      inv_anti₀ hq0 (le_self_pow₀ hq.le (by omega))
    have e1 : D ^ (s.re + n / 2 - M) ≤ D ^ ς * D ^ (dv n v + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add d0]
      refine Real.rpow_le_rpow_of_exponent_ge d0 d1 ?_
      push_cast
      linarith
    have e2 : D ^ ς ≤ residueCardAbove v ^ (-ς) := by
      rw [Real.rpow_neg hq0.le, ← Real.inv_rpow hq0.le]
      exact Real.rpow_le_rpow d0.le (hDt.trans htq) hς0.le
    have e3 : D ^ (dv n v + 1) ≤ ((residueCardAbove v ^ (2 * k + 1))⁻¹) ^ (dv n v + 1) := pow_le_pow_left₀ d0.le hDt _
    refine hB.trans ?_
    rw [mul_assoc (C' * ry ^ M)]
    refine mul_le_mul_of_nonneg_left (e1.trans ?_) hA
    exact mul_le_mul e2 e3 (by positivity) (by positivity)
theorem exists_bound_entries_and_inv (y : LocalSiegelLevi n v) : ∃ r : ℝ, 1 ≤ r ∧ Bd r y.val ∧ Bd r (y⁻¹).val := by
  set S : LocalSiegelLevi n v → ℝ := fun g => ∑ i, ∑ j, ‖g.val i j‖
  have hS0 : ∀ g, 0 ≤ S g := fun g => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS : ∀ (g : LocalSiegelLevi n v) i j, ‖g.val i j‖ ≤ S g := fun g i j =>
    (Finset.single_le_sum (f := fun j => ‖g.val i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖g.val i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  refine ⟨1 + S y + S y⁻¹, by linarith [hS0 y, hS0 y⁻¹], fun i j => ?_, fun i j => ?_⟩
  · linarith [hS y i j, hS0 y⁻¹]
  · linarith [hS y⁻¹ i j, hS0 y]
theorem sec_meas {s : ℂ} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec ⊤ s f) (x : LocalEvenUnitary n v) (a : LocalSiegelLevi n v) :
    AEStronglyMeasurable (fun b => f ((w0 n _)⁻¹ * nH b * x) a) (volU n v) := by
  have h1 : IsLocallyConstant f := hf.2.2.isLocallyConstant
  have h2 : Continuous fun b : Skew n (SemilocalCompletion v) => (w0 n (SemilocalCompletion v))⁻¹ * nH b * x :=
    (continuous_const.mul continuous_siegelUnipotent₃).mul continuous_const
  exact (((h1.comp fun W => W a).comp_continuous h2).continuous).aestronglyMeasurable
theorem arg_s {s : ℂ} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec ⊤ s f) (c : LocalSiegelLevi n v) (x) (b) (a) :
    f ((w0 n _)⁻¹ * nH b * (mH c * x)) a =
      ((abA c : ℂ)⁻¹ ^ (s + (n : ℂ) / 2)) * f ((w0 n _)⁻¹ * nH (skewCongruenceAction c⁻¹ b) * x) (a * stU c) := by
  have e : (w0 n (SemilocalCompletion v))⁻¹ * nH b * (mH c * x) = mH (stU c) * nH 0 * ((w0 n _)⁻¹ * nH (skewCongruenceAction c⁻¹ b) * x) := by
    rw [siegelUnipotent_zero₄, mul_one, w0_inv, ← mul_assoc, mul_assoc (w0 n _), evenUnipotent_mul_evenLevi, ← mul_assoc, antidiagWeyl_mul_siegelLevi]
    simp only [mul_assoc]
    rfl
  rw [e, hf.2.1, Pi.smul_apply, smul_eq_mul, absDet_outerInvolution, Complex.ofReal_inv]; rfl
theorem int_s (h : IsUnramifiedAdditiveDatum ψ) {s : ℂ} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec ⊤ s f) (c : LocalSiegelLevi n v) (x a) :
    Integrable (fun b => f ((w0 n _)⁻¹ * nH b * (mH c * x)) a) (volU n v) ↔
      Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) (a * stU c)) (volU n v) := by
  obtain ⟨u, hu⟩ := skew_unit h
  rw [show (fun b => f ((w0 n _)⁻¹ * nH b * (mH c * x)) a) = fun b =>
    ((abA c : ℂ)⁻¹ ^ (s + (n : ℂ) / 2)) * f ((w0 n _)⁻¹ * nH (skewCongruenceAction c⁻¹ b) * x) (a * stU c) from
    funext fun b => arg_s hf c x b a, integrable_const_mul_iff (isUnit_iff_ne_zero.2
    (Complex.cpow_ne_zero_iff.2 (.inl (inv_ne_zero (by exact_mod_cast (absDet_pos₃ c).ne'))))),
    integrable_skewCongruenceAction_iff u hu c⁻¹ (F := fun b => f ((w0 n _)⁻¹ * nH b * x) (a * stU c))]
theorem int_n (f : LocalEvenUnitary n v → FnL n v) (β : Skew n (SemilocalCompletion v)) (x a) :
    Integrable (fun b => f ((w0 n _)⁻¹ * nH b * (nH β * x)) a) (volU n v) ↔
      Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) a) (volU n v) := by
  have e : ∀ b, f ((w0 n _)⁻¹ * nH b * (nH β * x)) a = f ((w0 n _)⁻¹ * nH (b + β) * x) a := fun b => by
    rw [nH_add]; simp only [mul_assoc]
  simp only [e]
  exact ⟨fun h => by simpa using h.comp_add_right (-β), fun h => h.comp_add_right β⟩
theorem isSection_top_rightTranslate {s : ℂ} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec ⊤ s f) (k : LocalEvenUnitary n v) : IsSec ⊤ s (rt k f) := by
  refine ⟨fun _ => trivial, fun a b x => ?_, ?_⟩
  · show f (mH a * nH b * x * k) = _
    rw [mul_assoc, hf.2.1]; rfl
  · exact hf.2.2.rt k
variable (n v) in
theorem conv_M (B : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (C : ℝ) (c : ℤ) (D : ℕ), ∃ C', 0 ≤ C' ∧ ∀ (ψ : Psi v) (f : LocalEvenUnitary n v → FnL n v),
    (∀ k ∈ EvenUnitaryIntegralPoints n v, WhL ψ (f k) ∧ SemilocalWhittakerBound B C c D (f k)) →
    ∀ k ∈ EvenUnitaryIntegralPoints n v, ∀ (g : LocalSiegelLevi n v) (r : ℝ), 1 ≤ r → Bd r g.val → Bd r (g⁻¹).val → ‖f k g‖ ≤ C' * r ^ M := by
  obtain ⟨M, hM, H⟩ := W_bd (n := n) (v := v) B
  refine ⟨M, hM, fun C c D => ?_⟩
  obtain ⟨C', hC, H'⟩ := H C c D
  exact ⟨C', hC, fun ψ f hf k hk => H' ψ (f k) (hf k hk).1 (hf k hk).2⟩
theorem conv_core (h : IsUnramifiedAdditiveDatum ψ) (B : ℝ) : ∃ X : ℝ, ∀ (s : ℂ) (f : LocalEvenUnitary n v → FnL n v) (C : ℝ) (c : ℤ) (D : ℕ), X < s.re →
    IsSec ⊤ s f → (∀ k ∈ EvenUnitaryIntegralPoints n v, WhL ψ (f k) ∧ SemilocalWhittakerBound B C c D (f k)) → ∀ x a,
      Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) a) (volU n v) := by
  obtain ⟨M, hM, H⟩ := conv_M n v B
  refine ⟨M + dv n v + 1, fun s f C c D hs hf hK x a => ?_⟩
  obtain ⟨C', hC, H'⟩ := H C c D
  obtain ⟨c', β, k, hk, rfl⟩ := iwasawa_evenUnitary h x
  rw [mul_assoc, int_s h hf, int_n]
  obtain ⟨r, r1, r2, r3⟩ := exists_bound_entries_and_inv (a * stU c')
  have hf' := isSection_top_rightTranslate hf k
  have hK' : ∀ k' ∈ EvenUnitaryIntegralPoints n v, WhL ψ (rt k f k') ∧ SemilocalWhittakerBound B C c D (rt k f k') := fun k' hk' => hK _ (mul_mem hk' hk)
  obtain ⟨e1, e2⟩ := est h hM hC hs hf' (H' ψ _ hK') (a * stU c') r1 r2 r3
  have hr0 : 0 < r := by linarith
  have := shell_int h (sec_meas hf' 1 (a * stU c')) (mul_nonneg hC (Real.rpow_pos_of_pos hr0 _).le)
    (Real.rpow_pos_of_pos (residueCardAbove_pos₂ v) _).le (F := fun b => rt k f ((w0 n _)⁻¹ * nH b * 1) (a * stU c'))
    (A0 := C' * r ^ M) (fun b => by simpa using e1 b) (fun k b hb => by simpa using e2 k b hb)
  simpa [rt] using this
theorem conv_dom (h : IsUnramifiedAdditiveDatum ψ) (B : ℝ) : ∃ X : ℝ, ∀ (C : ℝ) (c : ℤ) (D : ℕ), ∃ C', 0 ≤ C' ∧ ∀ (s : ℂ) (f : LocalEvenUnitary n v → FnL n v),
    X < s.re → IsSec ⊤ s f → (∀ k ∈ EvenUnitaryIntegralPoints n v, WhL ψ (f k) ∧ SemilocalWhittakerBound B C c D (f k)) →
      ∫⁻ b in {b : Skew n (SemilocalCompletion v) | ¬ ∀ i j, ‖b.1 i j‖ ≤ 1}, ‖f ((w0 n _)⁻¹ * nH b) 1‖ₑ ∂volU n v ≤
        ENNReal.ofReal (C' * residueCardAbove v ^ (-(s.re - X))) := by
  obtain ⟨M, hM, H⟩ := conv_M n v B
  refine ⟨M + dv n v + 1, fun C c D => ?_⟩
  obtain ⟨C', hC, H'⟩ := H C c D
  refine ⟨C' * InverseSquareGeometricSum v, mul_nonneg hC zero_le_Gq, fun s f hs hf hK => ?_⟩
  have b1 : Bd 1 (1 : LocalSiegelLevi n v).val := Bd_one
  have b2 : Bd 1 ((1 : LocalSiegelLevi n v)⁻¹).val := by simpa using (Bd_one : Bd 1 (1 : Matrix (Fin n) (Fin n) (SemilocalCompletion v)))
  obtain ⟨e1, e2⟩ := est h hM hC hs hf (H' ψ _ hK) 1 le_rfl b1 b2
  have e3 : {b : Skew n (SemilocalCompletion v) | ¬ ∀ i j, ‖b.1 i j‖ ≤ 1} = (Sh n v 0)ᶜ := by
    ext b; simp [Sh, Bd]
  rw [e3]
  refine (shell_tail h (A := C' * 1 ^ M) (Y := residueCardAbove v ^ (-(s.re - (M + dv n v + 1)))) (by simpa using hC)
    (Real.rpow_pos_of_pos (residueCardAbove_pos₂ v) _).le e2).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp only [Real.one_rpow, mul_one]; ring
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem whittakerBound_mono {B C C' : ℝ} {c c' : ℤ} {D D' : ℕ} {W : FnL n v} (h : SemilocalWhittakerBound B C c D W) (hC : C ≤ C') (hC' : 0 ≤ C')
    (hc : c ≤ c') (hD : D ≤ D') : SemilocalWhittakerBound B C' c' D' W := fun μ k hk => by
  obtain ⟨h1, h2⟩ := h μ k hk
  refine ⟨fun e w i j hij => by linarith [h1 e w i j hij], h2.trans ?_⟩
  set P := ∏ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (B * ∑ i, |(μ w i : ℝ)|)
  have hP : 0 ≤ P := Finset.prod_nonneg fun w _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (residueCard_pos₃ _) _).le) (Real.rpow_pos_of_pos (residueCard_pos₃ _) _).le
  have hS : (1 : ℝ) ≤ 1 + ∑ w : Ov v, ∑ i, |(μ w i : ℝ)| := le_add_of_nonneg_right
    (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
  have h3 := pow_le_pow_right₀ hS hD
  have h4 : 0 ≤ (1 + ∑ w : Ov v, ∑ i, |(μ w i : ℝ)|) ^ D := by positivity
  calc C * P * _ ≤ C' * P * (1 + ∑ w : Ov v, ∑ i, |(μ w i : ℝ)|) ^ D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hP) h4
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC' hP)
theorem flat_unif {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {du : Bool} (hA : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) {f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hf : FlatSec 𝔉 Λ du f) (B : ℝ) : ∃ (C : ℝ) (c : ℤ) (D : ℕ), ∀ z : ZZ 𝔉, (∀ j, |(z j).re| ≤ B) →
      ∀ k ∈ EvenUnitaryIntegralPoints n v, SemilocalWhittakerBound B C c D (f z k) := by
  classical
  set U : Set (LocalEvenUnitary n v) := {h | ∀ z, rt h (f z) = f z}
  have hU : IsOpen U := hf.2.2
  have h1 : (1 : LocalEvenUnitary n v) ∈ U := fun z => funext fun x => by simp [rt]
  have hnh : ∀ k ∈ (EvenUnitaryIntegralPoints n v : Set (LocalEvenUnitary n v)), (fun y => k⁻¹ * y) ⁻¹' U ∈ 𝓝 k := fun k _ =>
    ((continuous_const.mul continuous_id).isOpen_preimage _ hU).mem_nhds (by simpa using h1)
  obtain ⟨t, ht, hcov⟩ := isCompact_evenIntegralSubgroup.elim_nhds_subcover _ hnh
  have hb : ∀ k : LocalEvenUnitary n v, ∃ (C : ℝ) (c : ℤ) (D : ℕ), k ∈ EvenUnitaryIntegralPoints n v → ∀ z : ZZ 𝔉, (∀ j, |(z j).re| ≤ B) → SemilocalWhittakerBound B C c D (f z k) := fun k => by
    by_cases hk : k ∈ EvenUnitaryIntegralPoints n v
    · obtain ⟨C, c, D, h⟩ := hA.bd _ (hf.2.1 k hk) B
      exact ⟨C, c, D, fun _ z hz => h z hz⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose C c D hCD using hb
  refine ⟨∑ k ∈ t, |C k|, ∑ k ∈ t, |c k|, ∑ k ∈ t, D k, fun z hz k' hk' => ?_⟩
  obtain ⟨k, hkt, hkU⟩ := Set.mem_iUnion₂.1 (hcov hk')
  have e : f z k' = f z k := by
    have := congrFun (hkU z) k
    simpa [rt] using this
  rw [e]
  refine whittakerBound_mono (hCD k (ht k hkt) z hz) ((le_abs_self _).trans ?_) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ((le_abs_self _).trans ?_) (Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) hkt)
  · exact Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) hkt
  · exact Finset.single_le_sum (f := fun k => |c k|) (fun _ _ => abs_nonneg _) hkt
theorem boolSignComplex_mul_re (du : Bool) (s : ℂ) : (boolSignComplex du * s).re = dualSignReal du * s.re := by
  cases du <;> simp [boolSignComplex, dualSignReal]
theorem stConv : StConv := by
  intro E _ _ _ n v ψ 𝔉 Λ hok hiwa hapi du f hf B
  obtain ⟨X, hX⟩ := conv_core (n := n) hok B
  obtain ⟨C, c, D, hCD⟩ := flat_unif (hapi du).1 hf B
  refine ⟨X, fun z₀ hz s hs x a => ?_⟩
  obtain ⟨l1, l2⟩ := (hapi du).2.line f hf z₀ s
  set s' := boolSignComplex du * s
  set f₁ : LocalEvenUnitary n v → FnL n v := fun x => ((LocalSiegelHeight x : ℝ) : ℂ) ^ s' • f z₀ x
  have hf₁ : IsSec ⊤ s' f₁ := ⟨fun _ => trivial, l1.2.1, l1.2.2⟩
  have hk₁ : ∀ k ∈ EvenUnitaryIntegralPoints n v, f₁ k = f z₀ k := fun k hk => by
    have e : LocalSiegelHeight k = 1 := by
      have := Ht_eq (1 : LocalSiegelLevi n v) 0 hk
      simpa [abA] using this
    simp [f₁, e]
  have hyp : ∀ k ∈ EvenUnitaryIntegralPoints n v, WhL ψ (f₁ k) ∧ SemilocalWhittakerBound B C c D (f₁ k) := fun k hk => by
    rw [hk₁ k hk]
    exact ⟨((hapi du).1.good z₀).wh _ ((hapi du).1.mem _ (hf.2.1 k hk) z₀), hCD z₀ hz k hk⟩
  have hs' : X < s'.re := by rw [boolSignComplex_mul_re]; exact hs
  have I := (hX s' f₁ C c D hs' hf₁ hyp x a).const_mul (((abA a : ℝ) : ℂ) ^ s')
  refine I.congr (Eventually.of_forall fun b => ?_)
  obtain ⟨a', b', k, hk, e⟩ := iwasawa_evenUnitary hok ((w0 n (SemilocalCompletion v))⁻¹ * nH b * x)
  show ((abA a : ℝ) : ℂ) ^ s' * f₁ ((w0 n (SemilocalCompletion v))⁻¹ * nH b * x) a = f (fun j => z₀ j + s) ((w0 n (SemilocalCompletion v))⁻¹ * nH b * x) a
  rw [e, l2 a' b' k hk a]
  simp only [f₁, Pi.smul_apply, smul_eq_mul, Ht_eq a' b' hk, absDet_mul₂]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (absDet_pos₃ a).le (absDet_pos₃ a').le]
  ring
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem ht_pos (h : IsUnramifiedAdditiveDatum ψ) (x : LocalEvenUnitary n v) : 0 < LocalSiegelHeight x := by
  obtain ⟨a, b, k, hk, rfl⟩ := iwasawa_evenUnitary h x
  rw [Ht_eq a b hk]; exact absDet_pos₃ a
theorem ht_mul (h : IsUnramifiedAdditiveDatum ψ) (c : LocalSiegelLevi n v) (β) (x : LocalEvenUnitary n v) : LocalSiegelHeight (mH c * nH β * x) = abA c * LocalSiegelHeight x := by
  obtain ⟨a, b, k, hk, rfl⟩ := iwasawa_evenUnitary h x
  rw [show mH c * nH β * (mH a * nH b * k) = mH (c * a) * nH (skC (a⁻¹).val β + b) * k by
    rw [← evenLevi_mul_evenUnipotent_mul]; group, Ht_eq _ _ hk, Ht_eq _ _ hk, absDet_mul₂]
theorem ht_K (h : IsUnramifiedAdditiveDatum ψ) (x : LocalEvenUnitary n v) {k} (hk : k ∈ EvenUnitaryIntegralPoints n v) : LocalSiegelHeight (x * k) = LocalSiegelHeight x := by
  obtain ⟨a, b, k', hk', rfl⟩ := iwasawa_evenUnitary h x
  rw [mul_assoc, Ht_eq _ _ (mul_mem hk' hk), Ht_eq _ _ hk']
theorem ht_one_K {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) : LocalSiegelHeight k = 1 := by
  have := Ht_eq (1 : LocalSiegelLevi n v) 0 hk
  simpa [abA] using this
def tw (t : ℂ) (f : LocalEvenUnitary n v → FnL n v) : LocalEvenUnitary n v → FnL n v := fun x a => (LocalSiegelHeight x : ℂ) ^ t * f x a
theorem tw_sec (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) (t : ℂ) : IsSec ⊤ t (tw t f) := by
  refine ⟨fun _ => Submodule.mem_top, fun c β x => funext fun a => ?_, ?_⟩
  · simp only [tw, Pi.smul_apply, smul_eq_mul, rt, sec_val hf.1, ht_mul h]
    have p1 := (absDet_pos₃ c).le
    have p2 := (ht_pos h x).le
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg p1 p2,
      Complex.cpow_add _ _ (by exact_mod_cast (absDet_pos₃ c).ne')]
    ring
  · refine iff_stab.2 (Subgroup.isOpen_mono (H₁ := stab f ⊓ EvenUnitaryIntegralPoints n v) (H₂ := stab (tw t f)) (fun k hk => ?_) (hf.1.2.2.inter isOpen_evenIntegralSubgroup))
    refine funext fun x => funext fun a => ?_
    simp only [rt, tw, ht_K h x hk.2, sph_right h hf x hk.2]
theorem tw_K {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) (t : ℂ) {k} (hk : k ∈ EvenUnitaryIntegralPoints n v) :
    tw t f k = W := funext fun a => by simp [tw, ht_one_K hk, hf.2 k hk]
theorem sph_shift (h : IsUnramifiedAdditiveDatum ψ) {W W' : FnL n v} {f f' : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) (hf' : IsSph W' f')
    {t : ℂ} (e : ∀ a, W' a = (abA a : ℂ) ^ t * W a) (x a) :
    f' x a = (abA a : ℂ) ^ t * ((LocalSiegelHeight x : ℂ) ^ t * f x a) := by
  obtain ⟨c, β, k, hk, rfl⟩ := iwasawa_evenUnitary h x
  simp only [sph_val hf' c β hk, sph_val hf c β hk, Pi.smul_apply, smul_eq_mul, rt, e, Ht_eq c β hk, absDet_mul₂]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (absDet_pos₃ a).le (absDet_pos₃ c).le]
  ring
theorem tw_int (h : IsUnramifiedAdditiveDatum ψ) (B : ℝ) : ∃ X : ℝ, ∀ (W : FnL n v) (f : LocalEvenUnitary n v → FnL n v) (C : ℝ) (c : ℤ) (D : ℕ),
    IsSph W f → WhL ψ W → SemilocalWhittakerBound B C c D W → ∀ t : ℂ, X < t.re → ∀ x a,
      Integrable (fun b => (LocalSiegelHeight ((w0 n _)⁻¹ * nH b * x) : ℂ) ^ t * f ((w0 n _)⁻¹ * nH b * x) a) (volU n v) := by
  obtain ⟨X, hX⟩ := Rat.conv_core h B (n := n)
  exact ⟨X, fun W f C c D hf hw hb t ht x a => hX t (tw t f) C c D ht (tw_sec h hf t)
    (fun k hk => by rw [tw_K hf t hk]; exact ⟨hw, hb⟩) x a⟩
end UnitaryLift.SphericalIntertwiner
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem ht_w0 (h : IsUnramifiedAdditiveDatum ψ) (b : Skew n (SemilocalCompletion v)) : LocalSiegelHeight ((w0 n _)⁻¹ * nH b * 1) ≤ 1 ∧
    (LocalSiegelHeight ((w0 n _)⁻¹ * nH b * 1) = 1 → ∀ i j, ‖b.1 i j‖ ≤ 1) := by
  rw [mul_one]
  obtain ⟨a, β, k, hk, e⟩ := iwasawa_evenUnitary h ((w0 n (SemilocalCompletion v))⁻¹ * nH b)
  obtain ⟨-, h2, -, h4⟩ := Rat.iwasawa_component_bounds hk e
  rw [e, Ht_eq _ _ hk]
  exact ⟨h2, fun h1 i j => by simpa [h1] using h4 i j⟩
theorem mem_K_w0 {b : Skew n (SemilocalCompletion v)} (hb : ∀ i j, ‖b.1 i j‖ ≤ 1) : (w0 n _)⁻¹ * nH b * 1 ∈ EvenUnitaryIntegralPoints n v := by
  rw [mul_one]; exact mul_mem (inv_mem antidiagWeyl_mem_evenUnitaryIntegralPoints) (evenUnipotent_mem_evenIntegralSubgroup_iff.2 hb)
def HeightTwistedIntegral (f : LocalEvenUnitary n v → FnL n v) (a : LocalSiegelLevi n v) (t : ℂ) : ℂ :=
  ∫ b, (LocalSiegelHeight ((w0 n _)⁻¹ * nH b * 1) : ℂ) ^ t * f ((w0 n _)⁻¹ * nH b * 1) a ∂volU n v
theorem bound_le (h : IsUnramifiedAdditiveDatum ψ) (b : Skew n (SemilocalCompletion v)) {σ : ℝ} {t : ℂ} (ht : σ ≤ t.re) (y : ℂ) :
    ‖(LocalSiegelHeight ((w0 n _)⁻¹ * nH b * 1) : ℂ) ^ t * y‖ ≤ ‖(LocalSiegelHeight ((w0 n _)⁻¹ * nH b * 1) : ℂ) ^ (σ : ℂ) * y‖ := by
  have p := ht_pos h ((w0 n (SemilocalCompletion v))⁻¹ * nH b * 1)
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos p, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge p (ht_w0 h b).1 ht) (norm_nonneg _)
theorem continuousAt_heightTwistedIntegral (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} {X : ℝ}
    (hI : ∀ t : ℂ, X < t.re → ∀ a, Integrable (fun b => (LocalSiegelHeight ((w0 n _)⁻¹ * nH b * 1) : ℂ) ^ t *
      f ((w0 n _)⁻¹ * nH b * 1) a) (volU n v)) (a : LocalSiegelLevi n v) {t₁ : ℂ} (ht : X < t₁.re) : ContinuousAt (HeightTwistedIntegral f a) t₁ := by
  set σ : ℝ := (X + t₁.re) / 2
  have hσ : X < σ := by simp only [σ]; linarith
  have hn : ∀ᶠ t in 𝓝 t₁, σ < t.re := (Complex.continuous_re.continuousAt (x := t₁)).eventually
    (lt_mem_nhds (by simp only [σ]; linarith))
  refine continuousAt_of_dominated (hn.mono fun t ht => (hI t (hσ.trans ht) a).aestronglyMeasurable)
    (hn.mono fun t ht => .of_forall fun b => bound_le h b ht.le _) (hI σ (by simpa using hσ) a).norm
    (.of_forall fun b => ?_)
  refine (Continuous.const_cpow continuous_id (.inl ?_)).continuousAt.mul continuousAt_const
  exact_mod_cast (ht_pos h _).ne'
theorem tendsto_II_atTop (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) {X : ℝ}
    (hI : ∀ t : ℂ, X < t.re → ∀ a, Integrable (fun b => (LocalSiegelHeight ((w0 n _)⁻¹ * nH b * 1) : ℂ) ^ t *
      f ((w0 n _)⁻¹ * nH b * 1) a) (volU n v)) (a : LocalSiegelLevi n v) :
    Tendsto (fun σ : ℝ => HeightTwistedIntegral f a σ) atTop (𝓝 (W a)) := by
  classical
  have e : W a = ∫ b, Set.indicator {b : Skew n (SemilocalCompletion v) | ∀ i j, ‖b.1 i j‖ ≤ 1} (fun _ => W a) b ∂volU n v := by
    rw [integral_indicator_const _ (skew_ball_open one_pos).measurableSet, measureReal_def, matrixVolume_isAddHaarMeasure_and_integral_eq_one.2]; simp
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence _
    ((eventually_gt_atTop X).mono fun σ hσ => (hI σ (by simpa using hσ) a).aestronglyMeasurable)
    ((eventually_ge_atTop (X + 1)).mono fun σ hσ =>
      .of_forall fun b => bound_le h b (t := (σ : ℂ)) (σ := X + 1) (by simpa using hσ) _)
    (hI ((X + 1 : ℝ) : ℂ) (by simp) a).norm (.of_forall fun b => ?_)
  have p := ht_pos h ((w0 n (SemilocalCompletion v))⁻¹ * nH b * 1)
  by_cases hb : ∀ i j, ‖b.1 i j‖ ≤ 1
  · have k := mem_K_w0 hb
    simp only [ht_one_K k, hf.2 _ k, Set.indicator_of_mem (show b ∈ {b : Skew n (SemilocalCompletion v) | ∀ i j, ‖b.1 i j‖ ≤ 1} from hb),
      Complex.ofReal_one, Complex.one_cpow, one_mul]
    exact tendsto_const_nhds
  · have l1 : LocalSiegelHeight ((w0 n (SemilocalCompletion v))⁻¹ * nH b * 1) < 1 :=
      lt_of_le_of_ne (ht_w0 h b).1 fun e => hb ((ht_w0 h b).2 e)
    rw [Set.indicator_of_notMem (show b ∉ {b : Skew n (SemilocalCompletion v) | ∀ i j, ‖b.1 i j‖ ≤ 1} from hb)]
    have t0 := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) l1)
    rw [Complex.ofReal_zero] at t0
    have t1 := t0.mul_const (f ((w0 n (SemilocalCompletion v))⁻¹ * nH b * 1) a)
    rw [zero_mul] at t1
    refine t1.congr fun σ => ?_
    simp only [Function.comp_apply, Complex.ofReal_cpow p.le]
end UnitaryLift.SphericalIntertwiner
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {du : Bool}
theorem longWeyl_inv_mul_siegelLevi (a : LocalSiegelLevi n v) : (w0 n (SemilocalCompletion v))⁻¹ * mH a = mH (stU a) * (w0 n (SemilocalCompletion v))⁻¹ := by
  rw [w0_inv, antidiagWeyl_mul_siegelLevi]
theorem cpow_inv_mul {r : ℝ} (hr : 0 < r) :
    ((r⁻¹ : ℝ) : ℂ) ^ ((0 : ℂ) + n / 2) * ((((r⁻¹) ^ n)⁻¹ : ℝ) : ℂ) = (r : ℂ) ^ ((0 : ℂ) + n / 2) := by
  have e : ((0 : ℂ) + n / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_cpow (inv_nonneg.2 hr.le), ← Complex.ofReal_cpow hr.le, ← Complex.ofReal_mul]
  congr 1
  rw [Real.inv_rpow hr.le, inv_pow, inv_inv, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  congr 1; ring
theorem eqv_Mint (u : (SemilocalCompletion v)ˣ) (hu : star (u : SemilocalCompletion v) = -u) {φ : LocalEvenUnitary n v → FnL n v} (hφ : Eqv φ) :
    Eqv fun x a => SiegelIntertwiningIntegral φ x a := fun a b x => by
  funext a'
  show SiegelIntertwiningIntegral φ (mH a * nH b * x) a' = ((abA a : ℂ) ^ ((0 : ℂ) + n / 2)) * SiegelIntertwiningIntegral φ x (a' * a)
  unfold UnitaryLift.SiegelIntertwiningIntegral
  have e : ∀ bb : Skew n (SemilocalCompletion v), (w0 n (SemilocalCompletion v))⁻¹ * nH bb * (mH a * nH b * x) =
      mH (stU a) * nH 0 * ((w0 n (SemilocalCompletion v))⁻¹ * nH (skewCongruenceAction a⁻¹ bb + b) * x) := fun bb => by
    rw [siegelUnipotent_zero₄, mul_one, nH_add, skewCongruenceAction_eq_skewCongruence]
    calc (w0 n (SemilocalCompletion v))⁻¹ * nH bb * (mH a * nH b * x) = (w0 n (SemilocalCompletion v))⁻¹ * (nH bb * mH a) * nH b * x := by group
      _ = _ := by rw [evenUnipotent_mul_evenLevi, ← mul_assoc, longWeyl_inv_mul_siegelLevi]; group
  have e2 : ∀ bb : Skew n (SemilocalCompletion v), φ ((w0 n (SemilocalCompletion v))⁻¹ * nH bb * (mH a * nH b * x)) (dSign n (SemilocalCompletion v) * stU a') =
      (abA (stU a) : ℂ) ^ ((0 : ℂ) + n / 2) *
        φ ((w0 n (SemilocalCompletion v))⁻¹ * nH (skewCongruenceAction a⁻¹ bb + b) * x) (dSign n (SemilocalCompletion v) * stU (a' * a)) := fun bb => by
    rw [e bb, hφ]
    simp only [Pi.smul_apply, smul_eq_mul, rt]
    rw [outerInvolution_mul, mul_assoc (dSign n (SemilocalCompletion v)), mul_assoc]
  simp_rw [e2]
  rw [integral_const_mul, integral_skewCongruenceAction u hu a⁻¹ (fun y => φ ((w0 n (SemilocalCompletion v))⁻¹ * nH (y + b) * x) (dSign n (SemilocalCompletion v) * stU (a' * a))),
    integral_add_right_eq_self (fun y => φ ((w0 n (SemilocalCompletion v))⁻¹ * nH y * x) (dSign n (SemilocalCompletion v) * stU (a' * a))),
    absDet_outerInvolution, absDet_inv₂, ← mul_assoc, cpow_inv_mul (absDet_pos₃ a)]
theorem conj_stab {φ : LocalEvenUnitary n v → FnL n v} (k h : LocalEvenUnitary n v) : rt h (rt k φ) = rt k φ ↔ rt (k⁻¹ * h * k) φ = φ := by
  constructor
  · intro e; funext y
    have := congrFun e (y * k⁻¹)
    simp only [rt] at this ⊢
    rw [show y * (k⁻¹ * h * k) = y * k⁻¹ * h * k by group, this]; group
  · intro e; funext x
    have := congrFun e (x * k)
    show φ (x * h * k) = φ (x * k)
    have e2 : x * k * (k⁻¹ * h * k) = x * h * k := by group
    change φ (x * k * (k⁻¹ * h * k)) = φ (x * k) at this
    rw [e2] at this; exact this
theorem rt_mem_VJ_of_mem_KH {m : ℕ} {f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hf : f ∈ FlatSectionsOfLevel 𝔉 Λ du m) {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) :
    (fun z => rt k (f z)) ∈ FlatSectionsOfLevel 𝔉 Λ du m := by
  have hc : Continuous fun h : LocalEvenUnitary n v => k⁻¹ * h * k := by fun_prop
  refine ⟨⟨fun z => ⟨fun _ => Submodule.mem_top, fun a b x => ?_, ?_⟩, fun k' hk' => hf.1.2.1 _ (mul_mem hk' hk), ?_⟩,
    fun z j hj => ?_⟩
  · simp only [rt]; rw [mul_assoc, (hf.1.1 z).2.1]
  · have h := (hf.1.1 z).2.2
    rw [iff_stab] at h ⊢
    have e : (stab (rt k (f z)) : Set (LocalEvenUnitary n v)) = (fun h => k⁻¹ * h * k) ⁻¹' (stab (f z) : Set (LocalEvenUnitary n v)) :=
      Set.ext fun h => (conj_stab k h)
    rw [e]; exact h.preimage hc
  · have h := hf.1.2.2
    have e : {h : LocalEvenUnitary n v | ∀ z, rt h (rt k (f z)) = rt k (f z)} = (fun h => k⁻¹ * h * k) ⁻¹' {h | ∀ z, rt h (f z) = f z} :=
      Set.ext fun h => forall_congr' fun z => conj_stab k h
    rw [e]; exact h.preimage hc
  · exact (conj_stab k j).2 (hf.2 z _ (inv_conj_mem_JH hk hj))
def dualWhittakerLinearMap : FnL n v →ₗ[ℂ] FnL n v := LinearMap.funLeft ℂ ℂ fun a => dSign n (SemilocalCompletion v) * stU a
theorem rat_one (hψ : IsUnramifiedAdditiveDatum ψ) (hI : IwasawaProperties n v) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (du : Bool) {f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hf : FlatSec 𝔉 Λ du f) : ∃ D m, ∃ (ρ : Fin m → ZZ 𝔉 → ℂ), ∃ f', IsIntertwiningExpansion₂ 𝔉 Λ du f D ρ f' := by
  obtain ⟨u, hu⟩ := skew_unit hψ
  obtain ⟨m0, hm0⟩ := exists_evenUnitaryCongruenceSubgroup_subset hf.2.2 (by simp [rt])
  set N := m0 + 1
  have hN : N ≠ 0 := by omega
  have hfV : f ∈ FlatSectionsOfLevel 𝔉 Λ du (2 * N) := ⟨hf, fun z j hj => hm0 (antitone_JH (by omega) hj) z⟩
  obtain ⟨D, hDl, hDn, hY⟩ := rat_core hψ hI hA du hN
  set S : Set (ZZ 𝔉) := {z | ∀ f' ∈ FlatSectionsOfLevel 𝔉 Λ du (2 * N), ∀ g,
    Integrable (fun bb => f' z ((w0 n _)⁻¹ * nH bb) g) (volU n v)}
  let G : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v := fun z x => D z • fun a => SiegelIntertwiningIntegral (f z) x a
  have hGe : ∀ z, Eqv (G z) := fun z a b x => by
    have h := eqv_Mint u hu (hf.1 z).2.1 a b x
    simp only at h
    simp only [G]
    rw [h, rightTranslate_smul, smul_comm]
  have hGf : ∀ z, ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N), rt j (G z) = G z := fun z j hj => by
    funext x
    simp only [G, rt]
    congr 1
    funext a
    simp only [SiegelIntertwiningIntegral]
    congr 1; funext bb
    rw [← mul_assoc]
    exact congrFun (congrFun (hfV.2 z j hj) _) _
  have hGk : ∀ k ∈ EvenUnitaryIntegralPoints n v, ∃ Y ∈ coefficientCombinations (laurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v)) (flatWhittakerFamilies 𝔉 Λ (!du) : Set (ZZ 𝔉 → FnL n v)),
      ∀ z ∈ S, G z k = Y z := fun k hk => by
    obtain ⟨Y, hY1, hY2⟩ := hY _ (rt_mem_VJ_of_mem_KH hfV hk)
    refine ⟨fun z => dualWhittakerLinearMap (Y z), map_mem_coefficientCombinations dualWhittakerLinearMap (fun F hF => (hA du).1.dual F hF) hY1, fun z hz => ?_⟩
    show G z k = dualWhittakerLinearMap (Y z)
    rw [← hY2 z hz]
    rfl
  obtain ⟨G', hG', hGG'⟩ := stAsm E n v ψ 𝔉 Λ hψ hI hA (!du) (2 * N) (laurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v)) S G hGe hGf hGk
  obtain ⟨m, ρ, F, hρ, hF, hGsum⟩ := exists_fin_sum_of_mem_coefficientCombinations hG'
  refine ⟨D, m, ρ, F, hDl, hDn, fun l => ⟨hρ l, (hF l).1⟩, fun B => ?_⟩
  haveI := finiteDimensional_VJ (hA du).2 (2 * N)
  let b := Module.finBasis ℂ (FlatSectionsOfLevel 𝔉 Λ du (2 * N))
  have hX := fun i => stConv E n v ψ 𝔉 Λ hψ hI hA du _ (b i).2.1 B
  choose X hX using hX
  obtain ⟨Xf, hXf⟩ := stConv E n v ψ 𝔉 Λ hψ hI hA du f hf B
  refine ⟨|Xf| + ∑ i, |X i|, fun z₀ hz₀ s hs x a => ?_⟩
  have hsf : Xf < dualSignReal du * s.re := lt_of_le_of_lt ((le_abs_self _).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => abs_nonneg _))) hs
  have hsi : ∀ i, X i < dualSignReal du * s.re := fun i => lt_of_le_of_lt ((le_abs_self _).trans
    ((Finset.single_le_sum (fun j _ => abs_nonneg (X j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (abs_nonneg _)))) hs
  have hzS : (fun j => z₀ j + s) ∈ S := fun f' hf' g => by
    have e := congrArg Subtype.val (b.sum_repr ⟨f', hf'⟩)
    rw [Submodule.coe_sum] at e
    simp only [Submodule.coe_smul] at e
    have e2 : (fun bb => f' (fun j => z₀ j + s) ((w0 n _)⁻¹ * nH bb) g) =
        fun bb => ∑ i, (b.repr ⟨f', hf'⟩ i) * (b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (fun j => z₀ j + s)
          ((w0 n _)⁻¹ * nH bb * 1) g := funext fun bb => by
      conv_lhs => rw [← e]
      simp [Finset.sum_apply]
    rw [e2]
    exact integrable_finsetSum _ fun i _ => ((hX i) z₀ hz₀ s (hsi i) 1 g).const_mul _
  refine ⟨hXf z₀ hz₀ s hsf x a, ?_⟩
  have h1 := congrFun (congrFun (hGG' _ hzS) x) a
  rw [hGsum] at h1
  simpa [G, Finset.sum_apply] using h1
end UnitaryLift.Rat
theorem UnitaryLift.tRat : IwasawaPropertiesAll → IntertwiningRationalityAll := fun hI E _ _ _ n v ψ hn hok 𝔉 _ Λ hA du f hf =>
  UnitaryLift.Rat.rat_one hok (hI E n v ψ hn hok) hA du hf
end
end
