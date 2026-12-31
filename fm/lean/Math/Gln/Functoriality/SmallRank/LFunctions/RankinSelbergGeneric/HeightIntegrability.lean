import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HeightIntegrability
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.HeightIntegrability
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory RankinSelbergTheory.ArchimedeanIwasawa
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem exists_height_inv_le_of_mem_Kc : ∃ D : ℝ, 1 ≤ D ∧ ∀ k ∈ ArchimedeanMaximalCompact₂ K m, ht k⁻¹ ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_archimedeanMaximalCompact (K := K) (n := m)).bddAbove_image (f := fun k => ht k⁻¹)
    ((ArchimedeanWhittakerTheory.Ker.ht_cont.comp continuous_inv).continuousOn)
  refine ⟨max D 1, le_max_right _ _, fun k hk => (hD ⟨k, hk, rfl⟩).trans (le_max_left _ _)⟩
def pw (R : ℕ) (g : ArchimedeanGL₃ K m) : ℝ≥0∞ := ENNReal.ofReal (ht g ^ R)⁻¹
theorem measurable_pw (R : ℕ) : Measurable (pw R : ArchimedeanGL₃ K m → ℝ≥0∞) :=
  ((ArchimedeanWhittakerTheory.Ker.ht_cont.pow R).inv₀ fun x => (pow_pos (ArchimedeanWhittakerTheory.Ker.ht_pos x) _).ne').measurable.ennreal_ofReal
theorem pw_mul_pw_le_pw_mul (R : ℕ) (a b : ArchimedeanGL₃ K m) : pw R a * pw R b ≤ pw R (a * b) := by
  rw [pw, pw, ← ENNReal.ofReal_mul (by have := ArchimedeanWhittakerTheory.Ker.ht_pos a; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a0 := ArchimedeanWhittakerTheory.Ker.ht_pos a; have b0 := ArchimedeanWhittakerTheory.Ker.ht_pos b; have c0 := ArchimedeanWhittakerTheory.Ker.ht_pos (a * b)
  rw [← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ c0.le (ArchimedeanWhittakerTheory.Ker.ht_mul a b) R)
theorem lint_lt {ν : Measure (ArchimedeanGL₃ K m)} (hν : IsSec ν) : ∃ R : ℕ, ∀ (F : ArchimedeanGL₃ K m → ℝ≥0∞) (C : ℝ),
    (∀ u, IsArchimedeanUnitriangular u → ∀ g, F (u * g) = F g) →
    (∀ a, IsDiagonalElement₃ a → IsDiagonalElement₃ a⁻¹ → ∀ k ∈ ArchimedeanMaximalCompact₂ K m, F (a * k⁻¹) ≤ ENNReal.ofReal (C * (ht a ^ R)⁻¹)) → ∫⁻ x, F x ∂ν < ∞ := by
  obtain ⟨sf, μ, l, hμ, hl, hint⟩ := hν
  obtain ⟨R, hR⟩ := ArchimedeanWhittakerTheory.Ker.htInt K m μ hμ
  refine ⟨R, fun F C hN hB => ?_⟩
  have : MeasurableMul (ArchUnipotent K m) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  have := L1.archimedeanUnipotent_haar_isMulRightInvariant l
  set P : ArchimedeanGL₃ K m → ℝ≥0∞ := fun x => ∫⁻ u, pw R (u.1 * x) ∂l with hP
  have mpw := measurable_pw (K := K) (m := m) R
  have fin : ∫⁻ x, P x ∂ν < ∞ := by
    rw [hP, ← hint _ mpw]
    have := hR.lintegral_lt_top
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hR.2
  set c : ℝ≥0∞ := ∫⁻ u, pw R u.1 ∂l with hc
  have mc : Measurable fun u : ArchUnipotent K m => pw R u.1 := mpw.comp continuous_subtype_val.measurable
  have c0 : 0 < c := by
    rw [hc, lintegral_pos_iff_support mc]
    have : Function.support (fun u : ArchUnipotent K m => pw R u.1) = univ := by
      refine Set.eq_univ_of_forall fun u => ?_
      simp only [Function.mem_support, pw, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have := ArchimedeanWhittakerTheory.Ker.ht_pos u.1; positivity
    rw [this]
    exact isOpen_univ.measure_pos l univ_nonempty
  obtain ⟨D, D1, hD⟩ := exists_height_inv_le_of_mem_Kc (K := K) (m := m)
  set c' := min c 1 with hc'
  have c'0 : c' ≠ 0 := (lt_min c0 one_pos).ne'
  have c't : c' ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  set Q : ℝ≥0∞ := ENNReal.ofReal (C * D ^ R) / c' with hQ
  have Qt : Q ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top c'0
  have pt : ∀ x, F x ≤ Q * P x := fun x => by
    obtain ⟨k, hk, u, a, hu, ha, ha', e⟩ := exists_mul_compact_eq_unipotent_mul_diagonal x
    have ex : x = u * (a * k⁻¹) := by rw [← mul_assoc, ← e, mul_inv_cancel_right]
    have ru : ∀ y, P (u * y) = P y := fun y => by
      have hun : u ∈ ArchUnipotent K m := L1.mem_archimedeanUnipotent_iff.2 hu
      have := lintegral_mul_right_eq_self (μ := l) (fun v : ArchUnipotent K m => pw R (v.1 * y)) (⟨u, hun⟩ : ArchUnipotent K m)
      simpa [hP, mul_assoc] using this
    rw [ex, hN u hu, ru]
    have l1 : c * pw R (a * k⁻¹) ≤ P (a * k⁻¹) := by
      rw [hc, ← lintegral_mul_const' _ _ (by simp [pw])]
      exact lintegral_mono fun v => pw_mul_pw_le_pw_mul R _ _
    have l2 : ENNReal.ofReal (D ^ R)⁻¹ * pw R a ≤ pw R (a * k⁻¹) := by
      have a0 := ArchimedeanWhittakerTheory.Ker.ht_pos a; have b0 := ArchimedeanWhittakerTheory.Ker.ht_pos (a * k⁻¹)
      have d0 : 0 < D := one_pos.trans_le D1
      rw [pw, pw, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_inv, ← mul_pow]
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ b0.le ?_ R)
      rw [mul_comm]
      exact (ArchimedeanWhittakerTheory.Ker.ht_mul a k⁻¹).trans (mul_le_mul_of_nonneg_left (hD k hk) a0.le)
    have d0 : 0 < D ^ R := pow_pos (one_pos.trans_le D1) R
    have hE : ENNReal.ofReal (D ^ R) * ENNReal.ofReal (D ^ R)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul d0.le, mul_inv_cancel₀ d0.ne', ENNReal.ofReal_one]
    have hQ' : Q * c' = ENNReal.ofReal C * ENNReal.ofReal (D ^ R) := by
      rw [hQ, ENNReal.div_mul_cancel c'0 c't, ENNReal.ofReal_mul' d0.le]
    calc F (a * k⁻¹) ≤ ENNReal.ofReal (C * (ht a ^ R)⁻¹) := hB a ha ha' k hk
      _ = ENNReal.ofReal C * pw R a := ENNReal.ofReal_mul' (by have := ArchimedeanWhittakerTheory.Ker.ht_pos a; positivity)
      _ = (ENNReal.ofReal C * ENNReal.ofReal (D ^ R)) * (ENNReal.ofReal (D ^ R)⁻¹ * pw R a) := by
        rw [mul_assoc, ← mul_assoc (ENNReal.ofReal (D ^ R)), hE, one_mul]
      _ = Q * (c' * (ENNReal.ofReal (D ^ R)⁻¹ * pw R a)) := by rw [← hQ', mul_assoc]
      _ ≤ Q * (c * pw R (a * k⁻¹)) := by gcongr; exact min_le_left _ _
      _ ≤ Q * P (a * k⁻¹) := by gcongr
  calc ∫⁻ x, F x ∂ν ≤ ∫⁻ x, Q * P x ∂ν := lintegral_mono pt
    _ = Q * ∫⁻ x, P x ∂ν := lintegral_const_mul' _ _ Qt
    _ < ∞ := ENNReal.mul_lt_top Qt.lt_top fin
end RankinSelbergTheory.HeightIntegrability
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.HeightIntegrability
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory RankinSelbergTheory.ArchimedeanIwasawa
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def ab (x : ArchimedeanCompletionProduct K) : ℝ := (∏ w, |x.1 w|) * ∏ w, ‖x.2 w‖ ^ 2
variable (K) in
def Dg' : ℕ := Fintype.card (RP K) + 2 * Fintype.card (CP K)
theorem le1 (x : ArchimedeanCompletionProduct K) (w) : |x.1 w| ≤ ‖x‖ := (norm_le_pi_norm x.1 w).trans (norm_fst_le x)
theorem le2 (x : ArchimedeanCompletionProduct K) (w) : ‖x.2 w‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 w).trans (norm_snd_le x)
theorem ab_nonneg (x : ArchimedeanCompletionProduct K) : 0 ≤ ab x := mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
theorem ab_mul_ne {x y : ArchimedeanCompletionProduct K} (h : x * y = 1) : 0 < ab x := by
  refine mul_pos (Finset.prod_pos fun w _ => abs_pos.2 fun e => ?_) (Finset.prod_pos fun w _ => ?_)
  · have := congrArg (fun z : ArchimedeanCompletionProduct K => z.1 w) h
    simp [e] at this
  · have : x.2 w ≠ 0 := fun e => by
      have := congrArg (fun z : ArchimedeanCompletionProduct K => z.2 w) h
      simp [e] at this
    positivity
theorem prod_le1 {ι : Type} (s : Finset ι) (f : ι → ℝ) {t : ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ t) : ∏ i ∈ s, f i ≤ t ^ s.card :=
  (Finset.prod_le_prod₀ h0 h).trans (by simp)
theorem ab_le {x : ArchimedeanCompletionProduct K} {t : ℝ} (t1 : 1 ≤ t) (h : ‖x‖ ≤ t) : ab x ≤ t ^ Dg' K := by
  have t0 : 0 ≤ t := zero_le_one.trans t1
  have a1 := prod_le1 Finset.univ (fun w => |x.1 w|) (fun _ _ => abs_nonneg _) fun w _ => (le1 x w).trans h
  have a2 := prod_le1 Finset.univ (fun w => ‖x.2 w‖ ^ 2) (t := t ^ 2) (fun _ _ => by positivity)
    fun w _ => pow_le_pow_left₀ (norm_nonneg _) ((le2 x w).trans h) 2
  rw [Finset.card_univ] at a1 a2
  calc ab x ≤ t ^ Fintype.card (RP K) * (t ^ 2) ^ Fintype.card (CP K) :=
        mul_le_mul a1 a2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = t ^ Dg' K := by rw [Dg', pow_add, pow_mul]
theorem inv_ab {x y : ArchimedeanCompletionProduct K} {t : ℝ} (t1 : 1 ≤ t) (h : ‖x‖ ≤ t) (e : x * y = 1) : ‖y‖ * ab x ≤ t ^ Dg' K := by
  have t0 : 0 ≤ t := zero_le_one.trans t1
  have A0 := ab_mul_ne e
  rw [← le_div_iff₀ A0]
  have Q0 : 0 ≤ t ^ Dg' K / ab x := by positivity
  have a1 := prod_le1 Finset.univ (fun w => |x.1 w|) (fun _ _ => abs_nonneg _) fun w _ => (le1 x w).trans h
  have a2 := prod_le1 Finset.univ (fun w => ‖x.2 w‖ ^ 2) (t := t ^ 2) (fun _ _ => by positivity)
    fun w _ => pow_le_pow_left₀ (norm_nonneg _) ((le2 x w).trans h) 2
  rw [Finset.card_univ] at a1 a2
  refine (Prod.norm_def _).le.trans (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg Q0).2 fun w => ?_
    rw [le_div_iff₀ A0]
    have e1 : x.1 w * y.1 w = 1 := congrArg (fun z : ArchimedeanCompletionProduct K => z.1 w) e
    have b1 := prod_le1 (Finset.univ.erase w) (fun w => |x.1 w|) (fun _ _ => abs_nonneg _) fun w _ => (le1 x w).trans h
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at b1
    have c : 0 < Fintype.card (RP K) := Fintype.card_pos_iff.2 ⟨w⟩
    have e2 : ‖y.1 w‖ * ab x = (∏ v ∈ Finset.univ.erase w, |x.1 v|) * ∏ v, ‖x.2 v‖ ^ 2 := by
      rw [ab, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w), ← mul_assoc, ← mul_assoc]
      have : ‖y.1 w‖ * |x.1 w| = 1 := by rw [Real.norm_eq_abs, ← abs_mul, mul_comm, e1, abs_one]
      rw [this, one_mul]
    rw [e2]
    calc _ ≤ t ^ (Fintype.card (RP K) - 1) * (t ^ 2) ^ Fintype.card (CP K) :=
          mul_le_mul b1 a2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      _ = t ^ (Fintype.card (RP K) - 1 + 2 * Fintype.card (CP K)) := by rw [pow_add, pow_mul]
      _ ≤ t ^ Dg' K := pow_le_pow_right₀ t1 (by simp only [Dg']; omega)
  · refine (pi_norm_le_iff_of_nonneg Q0).2 fun w => ?_
    rw [le_div_iff₀ A0]
    have e1 : x.2 w * y.2 w = 1 := congrArg (fun z : ArchimedeanCompletionProduct K => z.2 w) e
    have b1 := prod_le1 (Finset.univ.erase w) (fun w => ‖x.2 w‖ ^ 2) (t := t ^ 2) (fun _ _ => by positivity)
      fun w _ => pow_le_pow_left₀ (norm_nonneg _) ((le2 x w).trans h) 2
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at b1
    have c : 0 < Fintype.card (CP K) := Fintype.card_pos_iff.2 ⟨w⟩
    have e2 : ‖y.2 w‖ * ab x = (∏ v, |x.1 v|) * (‖x.2 w‖ * ∏ v ∈ Finset.univ.erase w, ‖x.2 v‖ ^ 2) := by
      rw [ab, ← Finset.mul_prod_erase _ (fun v => ‖x.2 v‖ ^ 2) (Finset.mem_univ w)]
      have : ‖y.2 w‖ * ‖x.2 w‖ = 1 := by rw [← norm_mul, mul_comm, e1, norm_one]
      calc _ = (∏ v, |x.1 v|) * ((‖y.2 w‖ * ‖x.2 w‖) * ‖x.2 w‖ * ∏ v ∈ Finset.univ.erase w, ‖x.2 v‖ ^ 2) := by ring
        _ = _ := by rw [this, one_mul]
    rw [e2]
    have b2 : ‖x.2 w‖ * ∏ v ∈ Finset.univ.erase w, ‖x.2 v‖ ^ 2 ≤ t * (t ^ 2) ^ (Fintype.card (CP K) - 1) :=
      mul_le_mul ((le2 x w).trans h) b1 (Finset.prod_nonneg fun _ _ => by positivity) t0
    calc _ ≤ t ^ Fintype.card (RP K) * (t * (t ^ 2) ^ (Fintype.card (CP K) - 1)) :=
          mul_le_mul a1 b2 (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)
      _ = t ^ (Fintype.card (RP K) + (1 + 2 * (Fintype.card (CP K) - 1))) := by rw [pow_add, pow_add, pow_mul, pow_one]
      _ ≤ t ^ Dg' K := pow_le_pow_right₀ t1 (by simp only [Dg']; omega)
theorem val1 {a : ArchimedeanGL₃ K m} (h : IsDiagonalElement₃ a) (w) : (a.1 w).val = Matrix.diagonal fun i => (ent a i i).1 w := by
  ext i j
  by_cases e : i = j
  · subst e; simp [ent]
  · rw [Matrix.diagonal_apply_ne _ e]; exact congrArg (fun z : ArchimedeanCompletionProduct K => z.1 w) (h i j e)
theorem val2 {a : ArchimedeanGL₃ K m} (h : IsDiagonalElement₃ a) (w) : (a.2 w).val = Matrix.diagonal fun i => (ent a i i).2 w := by
  ext i j
  by_cases e : i = j
  · subst e; simp [ent]
  · rw [Matrix.diagonal_apply_ne _ e]; exact congrArg (fun z : ArchimedeanCompletionProduct K => z.2 w) (h i j e)
theorem adI_eq_prod_of_diagonal {a : ArchimedeanGL₃ K m} (h : IsDiagonalElement₃ a) : adI a = ∏ i, ab (ent a i i) := by
  have : adI a = (∏ w, |(a.1 w).val.det|) * ∏ w, ‖(a.2 w).val.det‖ ^ 2 := by simp [adI, ad, abI, adelicDet]
  rw [this]
  simp only [ab, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [val1 h, Matrix.det_diagonal, Finset.abs_prod]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [val2 h, Matrix.det_diagonal, norm_prod, Finset.prod_pow]
theorem norm_rI_le_of_diagonal {a : ArchimedeanGL₃ K m} (h : IsDiagonalElement₃ a) {T : ℝ} (T0 : 0 ≤ T) (hT : ∀ i, ‖ent a i i‖ ≤ T) : ‖rI a‖ ≤ T := by
  refine (Prod.norm_def _).le.trans (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg T0).2 fun w => ?_
    show ‖(a.1 w).val‖ ≤ T
    rw [val1 h, Matrix.linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg T0).2 fun i => (le1 _ w).trans (hT i)
  · refine (pi_norm_le_iff_of_nonneg T0).2 fun w => ?_
    show ‖(a.2 w).val‖ ≤ T
    rw [val2 h, Matrix.linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg T0).2 fun i => (le2 _ w).trans (hT i)
theorem ent_mul_ent_inv_of_diagonal {a : ArchimedeanGL₃ K m} (h : IsDiagonalElement₃ a) (i) : ent a i i * ent a⁻¹ i i = 1 := by
  have := ent_mul a a⁻¹ i i
  rw [mul_inv_cancel, ent_one, Matrix.one_apply_eq, Finset.sum_eq_single i (fun j _ e => by rw [h i j e.symm, zero_mul]) (by simp)] at this
  exact this.symm
theorem ineq {ρ N : ℕ} {σ A h u : ℝ} (A0 : 0 < A) (u1 : 1 ≤ u) (Au : A ≤ u) (h0 : 0 ≤ h) (hb : h ≤ 3 * u * max 1 A⁻¹)
    (s1 : (ρ : ℝ) ≤ σ) (s2 : σ ≤ N) : h ^ ρ * A ^ σ ≤ 3 ^ ρ * u ^ (ρ + N) := by
  have u0 : 0 < u := one_pos.trans_le u1
  have s0 : 0 ≤ σ := (Nat.cast_nonneg _).trans s1
  have M : max 1 A⁻¹ ^ ρ * A ^ σ ≤ u ^ N := by
    rcases le_total 1 A with e | e
    · rw [max_eq_left (inv_le_one_of_one_le₀ e), one_pow, one_mul]
      calc A ^ σ ≤ u ^ σ := Real.rpow_le_rpow A0.le Au s0
        _ ≤ u ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le u1 s2
        _ = u ^ N := Real.rpow_natCast _ _
    · rw [max_eq_right ((one_le_inv₀ A0).2 e)]
      have : A⁻¹ ^ ρ * A ^ σ = A ^ (σ - ρ) := by
        rw [Real.rpow_sub A0, Real.rpow_natCast, inv_pow]; field_simp
      rw [this]
      exact (Real.rpow_le_one A0.le e (by linarith)).trans (one_le_pow₀ u1)
  calc h ^ ρ * A ^ σ ≤ (3 * u * max 1 A⁻¹) ^ ρ * A ^ σ := by gcongr
    _ = 3 ^ ρ * u ^ ρ * (max 1 A⁻¹ ^ ρ * A ^ σ) := by rw [mul_pow, mul_pow]; ring
    _ ≤ 3 ^ ρ * u ^ ρ * u ^ N := by gcongr
    _ = 3 ^ ρ * u ^ (ρ + N) := by rw [pow_add]; ring
theorem e_le {a : ArchimedeanGL₃ K m} (hm : 0 < m) {s : ℝ} (s1 : 1 ≤ s)
    (hr : ∀ (i : ℕ) (l : i + 1 < m), ‖ent a ⟨i, by omega⟩ ⟨i, by omega⟩ * ent a⁻¹ ⟨i + 1, l⟩ ⟨i + 1, l⟩‖ ≤ s)
    (hl : ‖ent a ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩‖ ≤ s) (ha : IsDiagonalElement₃ a) (i : Fin m) : ‖ent a i i‖ ≤ s ^ m := by
  have s0 : 0 ≤ s := zero_le_one.trans s1
  have key : ∀ (d i : ℕ) (l : i < m), i + d + 1 = m → ‖ent a ⟨i, l⟩ ⟨i, l⟩‖ ≤ s ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      intro i l e
      obtain rfl : i = m - 1 := by omega
      simpa using hl
    | succ d ih =>
      intro i l e
      have l' : i + 1 < m := by omega
      have i1 := ih (i + 1) l' (by omega)
      have e1 : ent a ⟨i, l⟩ ⟨i, l⟩ = (ent a ⟨i, l⟩ ⟨i, l⟩ * ent a⁻¹ ⟨i + 1, l'⟩ ⟨i + 1, l'⟩) * ent a ⟨i + 1, l'⟩ ⟨i + 1, l'⟩ := by
        rw [mul_assoc, mul_comm (ent a⁻¹ _ _), ent_mul_ent_inv_of_diagonal ha, mul_one]
      rw [e1, pow_succ' s (d + 1)]
      exact (norm_mul_le _ _).trans (mul_le_mul (hr i l') i1 (norm_nonneg _) s0)
  exact (key (m - 1 - i.val) i.val i.2 (by omega)).trans (pow_le_pow_right₀ s1 (by omega))
theorem core (hm : 0 < m) (ρ : ℕ) (σ : ℝ) (hσ : (ρ : ℝ) ≤ σ) : ∃ (J : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : ArchimedeanGL₃ K m, IsDiagonalElement₃ a → IsDiagonalElement₃ a⁻¹ → ∀ s : ℝ, 1 ≤ s →
    (∀ (i : ℕ) (l : i + 1 < m), ‖ent a ⟨i, by omega⟩ ⟨i, by omega⟩ * ent a⁻¹ ⟨i + 1, l⟩ ⟨i + 1, l⟩‖ ≤ s) →
    ‖ent a ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩‖ ≤ s → ht a ^ ρ * adI a ^ σ ≤ C * s ^ J := by
  obtain ⟨N, hN⟩ := exists_nat_ge σ
  refine ⟨m * (1 + Dg' K * m) * (ρ + N), 3 ^ ρ, by positivity, fun a ha ha' s s1 hr hl => ?_⟩
  set t := s ^ m with ht'
  have t1 : 1 ≤ t := one_le_pow₀ s1
  have be := e_le hm s1 hr hl ha
  set u := t ^ (1 + Dg' K * m) with hu
  have u1 : 1 ≤ u := one_le_pow₀ t1
  have A0 : 0 < adI a := RankinSelbergTheory.ad_pos _
  have ab0 : ∀ j, 0 ≤ ab (ent a j j) := fun j => ab_nonneg _
  have Ae := adI_eq_prod_of_diagonal ha
  have tD : t ^ (Dg' K * m) ≤ u := pow_le_pow_right₀ t1 (by omega)
  have Au : adI a ≤ u := by
    rw [Ae]
    calc ∏ i, ab (ent a i i) ≤ ∏ i : Fin m, t ^ Dg' K := Finset.prod_le_prod₀ (fun j _ => ab0 j) fun j _ => ab_le t1 (be j)
      _ = t ^ (Dg' K * m) := by simp [pow_mul]
      _ ≤ u := tD
  have inv : ∀ i, ‖ent a⁻¹ i i‖ ≤ u * (adI a)⁻¹ := fun i => by
    rw [le_mul_inv_iff₀ A0, Ae, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
    have p1 := inv_ab t1 (be i) (ent_mul_ent_inv_of_diagonal ha i)
    have p2 : ∏ j ∈ Finset.univ.erase i, ab (ent a j j) ≤ ∏ j ∈ Finset.univ.erase i, t ^ Dg' K :=
      Finset.prod_le_prod₀ (fun j _ => ab0 j) fun j _ => ab_le t1 (be j)
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at p2
    have p3 : t ^ Dg' K * (t ^ Dg' K) ^ (m - 1) = t ^ (Dg' K * m) := by
      rw [← pow_succ', ← pow_mul]; congr 2; omega
    calc _ ≤ t ^ Dg' K * (t ^ Dg' K) ^ (m - 1) := mul_le_mul p1 p2 (Finset.prod_nonneg fun j _ => ab0 j) (by positivity)
      _ ≤ u := p3.le.trans tD
  have hb : ht a ≤ 3 * u * max 1 (adI a)⁻¹ := by
    have tu : t ≤ u := by
      have := pow_le_pow_right₀ t1 (show 1 ≤ 1 + Dg' K * m by omega)
      simpa [hu] using this
    have q0 : 0 < u := one_pos.trans_le u1
    have m1 : 1 ≤ max 1 (adI a)⁻¹ := le_max_left _ _
    have m2 : (adI a)⁻¹ ≤ max 1 (adI a)⁻¹ := le_max_right _ _
    have r1 : ‖rI a‖ ≤ t := norm_rI_le_of_diagonal ha (by positivity) be
    have r2 : ‖rI a⁻¹‖ ≤ u * (adI a)⁻¹ := norm_rI_le_of_diagonal ha' (by positivity) inv
    unfold ht
    nlinarith [mul_le_mul_of_nonneg_left m2 q0.le, mul_le_mul_of_nonneg_left m1 q0.le]
  have := ineq A0 u1 Au (ArchimedeanWhittakerTheory.Ker.ht_pos a).le hb hσ hN
  refine this.trans (le_of_eq ?_)
  rw [hu, ht', ← pow_mul, ← pow_mul]; congr 2; ring
end RankinSelbergTheory.HeightIntegrability
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.HeightIntegrability
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory RankinSelbergTheory.ArchimedeanIwasawa
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def IsSimpleRootValue (hm : 0 < m) (a : ArchimedeanGL₃ K m) (s : ℝ) : Prop := s = 1 ∨
  (∃ (i : ℕ) (l : i + 1 < m), s = ‖ent a ⟨i, by omega⟩ ⟨i, by omega⟩ * ent a⁻¹ ⟨i + 1, l⟩ ⟨i + 1, l⟩‖) ∨
  s = ‖ent a ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩‖
theorem exists_greatest_Rt (hm : 0 < m) (a : ArchimedeanGL₃ K m) : ∃ s, IsSimpleRootValue hm a s ∧ ∀ t, IsSimpleRootValue hm a t → t ≤ s := by
  let f : Option (Fin m) → ℝ := fun o => match o with
    | none => 1
    | some i => if l : i.val + 1 < m then ‖ent a ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ * ent a⁻¹ ⟨i.val + 1, l⟩ ⟨i.val + 1, l⟩‖
        else ‖ent a ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩‖
  obtain ⟨o, ho⟩ := Finite.exists_max f
  refine ⟨f o, ?_, fun t ht => ?_⟩
  · rcases o with _ | i
    · exact .inl rfl
    · by_cases l : i.val + 1 < m
      · exact .inr (.inl ⟨i.val, l, by simp [f, l]⟩)
      · exact .inr (.inr (by simp [f, l]))
  · rcases ht with rfl | ⟨i, l, rfl⟩ | rfl
    · exact ho none
    · have := ho (some ⟨i, by omega⟩)
      simpa [f, l] using this
    · have := ho (some ⟨m - 1, by omega⟩)
      have l : ¬ (m - 1 + 1 < m) := by omega
      simpa [f, l] using this
theorem exists_gauge_of_simpleRoot_decay (hm : 0 < m) {ν : Measure (ArchimedeanGL₃ K m)} (hν : IsSec ν) {A : ArchimedeanGL₃ K m → ℂ} (mA : Measurable A)
    (hN : ∀ u, IsArchimedeanUnitriangular u → ∀ g, ‖A (u * g)‖ = ‖A g‖)
    (hd : ∀ j : ℕ, ∃ C : ℝ, ∀ a, IsDiagonalElement₃ a → IsDiagonalElement₃ a⁻¹ → ∀ k ∈ ArchimedeanMaximalCompact₂ K m, ∀ s, IsSimpleRootValue hm a s → ‖A (a * k⁻¹)‖ * s ^ j ≤ C) :
    ∃ x : ℕ → ℝ, IsGaugeIntegrable ν A fun r => x r := by
  obtain ⟨R, hR⟩ := lint_lt hν
  refine ⟨fun r => (r + R : ℕ), mA, fun r σ hσ H mH HN HB => ?_⟩
  have hσ' : ((r + R : ℕ) : ℝ) ≤ σ := (EReal.coe_lt_coe_iff.1 hσ).le
  obtain ⟨J, C₀, C₀0, hcore⟩ := core (K := K) hm (r + R) σ hσ'
  obtain ⟨C₁, hC₁⟩ := hd J
  obtain ⟨D, D1, hD⟩ := exists_height_inv_le_of_mem_Kc (K := K) (m := m)
  obtain ⟨D₂, hD₂⟩ := (isCompact_archimedeanMaximalCompact (K := K) (n := m)).bddAbove_image (f := fun k => adI k⁻¹ ^ σ)
    ((LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.comp continuous_inv).rpow_const fun k => .inl (LocalIntegrandEulerProduct.archimedeanAbsDet_pos _).ne').continuousOn
  have mf : Measurable fun h => ‖A h‖ * H h * adI h ^ σ :=
    (mA.norm.mul mH).mul (LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.measurable.pow_const σ)
  refine ⟨mf.aestronglyMeasurable, ?_⟩
  refine hR (fun h => ‖‖A h‖ * H h * adI h ^ σ‖ₑ) (C₀ * C₁ * D ^ r * D₂) (fun u hu g => ?_) fun a ha ha' k hk => ?_
  · simp only [hN u hu, HN u hu, LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent_mul hu]
  · obtain ⟨s, hs, hmax⟩ := exists_greatest_Rt hm a
    have s1 : 1 ≤ s := hmax 1 (.inl rfl)
    have c1 := hcore a ha ha' s s1 (fun i l => hmax _ (.inr (.inl ⟨i, l, rfl⟩))) (hmax _ (.inr (.inr rfl)))
    have c2 := hC₁ a ha ha' k hk s hs
    have h0 := ArchimedeanWhittakerTheory.Ker.ht_pos a
    have A0 := LocalIntegrandEulerProduct.archimedeanAbsDet_pos a
    have Hb := HB (a * k⁻¹)
    have d0 : 0 < D := one_pos.trans_le D1
    have hb : ht (a * k⁻¹) ≤ ht a * D := (ArchimedeanWhittakerTheory.Ker.ht_mul a k⁻¹).trans (mul_le_mul_of_nonneg_left (hD k hk) h0.le)
    have Hb' : H (a * k⁻¹) ≤ ht a ^ r * D ^ r := by
      rw [← mul_pow]; exact Hb.2.trans (pow_le_pow_left₀ (ArchimedeanWhittakerTheory.Ker.ht_pos _).le hb r)
    have e2 : adI (a * k⁻¹) ^ σ ≤ adI a ^ σ * D₂ := by
      rw [LocalIntegrandEulerProduct.archimedeanAbsDet_mul, Real.mul_rpow A0.le (LocalIntegrandEulerProduct.archimedeanAbsDet_pos _).le]
      exact mul_le_mul_of_nonneg_left (hD₂ ⟨k, hk, rfl⟩) (by positivity)
    have p0 : 0 ≤ adI (a * k⁻¹) ^ σ := by have := LocalIntegrandEulerProduct.archimedeanAbsDet_pos (a * k⁻¹); positivity
    have D₂0 : 0 ≤ D₂ := by
      have q : 0 ≤ adI (k⁻¹ : ArchimedeanGL₃ K m) ^ σ := by have := LocalIntegrandEulerProduct.archimedeanAbsDet_pos (k⁻¹ : ArchimedeanGL₃ K m); positivity
      exact q.trans (hD₂ ⟨k, hk, rfl⟩)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) Hb.1) p0)]
    set X := ‖A (a * k⁻¹)‖ with hX
    have X0 : 0 ≤ X := norm_nonneg _
    have sJ : 0 ≤ s ^ J := by have := zero_le_one.trans s1; positivity
    have Cp : 0 ≤ C₁ := (mul_nonneg X0 sJ).trans c2
    calc X * H (a * k⁻¹) * adI (a * k⁻¹) ^ σ ≤ X * (ht a ^ r * D ^ r) * (adI a ^ σ * D₂) := by gcongr
      _ = D ^ r * D₂ * X * (ht a ^ (r + R) * adI a ^ σ) * (ht a ^ R)⁻¹ := by
        rw [pow_add]; field_simp
      _ ≤ D ^ r * D₂ * X * (C₀ * s ^ J) * (ht a ^ R)⁻¹ := by gcongr
      _ = D ^ r * D₂ * C₀ * (X * s ^ J) * (ht a ^ R)⁻¹ := by ring
      _ ≤ D ^ r * D₂ * C₀ * C₁ * (ht a ^ R)⁻¹ := by gcongr
      _ = C₀ * C₁ * D ^ r * D₂ * (ht a ^ R)⁻¹ := by ring
end RankinSelbergTheory.HeightIntegrability
end
end
