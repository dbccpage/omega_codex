import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.AveragingOverUnits
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.DilationMeasure
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerShellTorusReduction
variable {x : LF} {n : ℕ}
open ArtinGaloisProofs.GodementJacquetBox (dgG dgH firstDiagonalHom_apply)
open ArtinGaloisProofs.ElementaryZetaIntegral (UnipotentDiagonalCongruenceSet firstDiagonalGL_val_eq exists_firstDiagonalGL_mul_decomposition firstDiagonalGL_mem_integralGL norm_t exists_mem_congruence_of_inK isOpen_Sset)

structure Good (m : ℕ) (Γ : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞) : Prop where
  meas : Measurable (fun M : Fin n → Fin n → x.K => Γ (Matrix.of M))
  left : ∀ (v : UnipotentIndex n → x.K) (M : Matrix (Fin n) (Fin n) x.K), Γ (unip v * M) = Γ M
  right : ∀ g j : x.G n, j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m → Γ (g.val * j.val) = Γ g.val
  supp : ∀ g : x.G n, Γ g.val ≠ 0 → ∃ v t j, t ≠ 0 ∧ InPrincipalCongruenceSubgroup m j ∧ g.val = unip v * dg t * j
  sing : ∀ M : Matrix (Fin n) (Fin n) x.K, M.det = 0 → Γ M = 0

theorem diagonalElement_mul_eq (a b : x.K) : dg (n := n) a * dg b = dg (a * b) := by
  simp only [dg, diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

theorem good_val {m : ℕ} {Γ : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞} (hm : 0 < m) (hΓ : Good m Γ) (w : x.Kˣ)
    (g : x.G n) (v : UnipotentIndex n → x.K) (t : x.K) (ht : t ≠ 0) (j : Matrix (Fin n) (Fin n) x.K) (hj : InPrincipalCongruenceSubgroup m j)
    (e : g.val = unip v * dg t * j) : Γ ((dgG n w).val * g.val) = Γ (dg ((w : x.K) * t)) := by
  obtain ⟨v', e'⟩ := exists_firstDiagonalGL_mul_decomposition w g v t j e
  obtain ⟨jG, hjG, hmem⟩ := exists_mem_congruence_of_inK hm hj
  have hu : (w : x.K) * t ≠ 0 := mul_ne_zero w.ne_zero ht
  have e2 : (dgG n w).val * g.val = unip v' * (dgG n (Units.mk0 _ hu) * jG).val := by
    rw [← Units.val_mul, e', Units.val_mul, firstDiagonalGL_val_eq, hjG, Units.val_mk0, Matrix.mul_assoc]
  rw [e2, hΓ.left, Units.val_mul, hΓ.right _ _ hmem, firstDiagonalGL_val_eq, Units.val_mk0]

theorem good_zero {m : ℕ} {Γ : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞} (hΓ : Good m Γ) (w : x.Kˣ)
    (kk : RamanujanSelberg.KO x.v n) (h : Γ ((dgG n w).val * kk.1.val) ≠ 0) : kk ∈ UnipotentDiagonalCongruenceSet (n := n) m := by
  rw [← Units.val_mul] at h
  obtain ⟨v, t, j, _, hj, e⟩ := hΓ.supp _ h
  have e2 : kk.1 = dgG n w⁻¹ * (dgG n w * kk.1) := by
    rw [← mul_assoc, ← firstDiagonalHom_apply, ← firstDiagonalHom_apply, ← map_mul, inv_mul_cancel, map_one, one_mul]
  obtain ⟨v', e'⟩ := exists_firstDiagonalGL_mul_decomposition w⁻¹ _ v t j e
  exact ⟨v', _, j, hj, by rw [e2]; exact e'⟩

theorem measurableSet_norm_eq_one : MeasurableSet {y : x.K | ‖y‖ = 1} := measurableSet_eq_fun measurable_norm measurable_const

theorem unit_inv (D : Ms x) {t : x.K} (ht : ‖t‖ = 1) (g : x.K → ℝ≥0∞) :
    ∫⁻ y in {y : x.K | ‖y‖ = 1}, g (t * y) ∂D.dx = ∫⁻ y in {y : x.K | ‖y‖ = 1}, g y ∂D.dx := by
  have t0 : t ≠ 0 := by intro h; rw [h, norm_zero] at ht; exact zero_ne_one ht
  rw [← lintegral_indicator measurableSet_norm_eq_one, ← lintegral_indicator measurableSet_norm_eq_one,
    ArtinGaloisProofs.ShellIntegralChangeOfVariables.lint_K D t0 ({y : x.K | ‖y‖ = 1}.indicator g), ht, ENNReal.ofReal_one, one_mul]
  congr 1; funext y
  simp only [Set.indicator, Set.mem_ofPred_eq, norm_mul, ht, one_mul]

theorem lintegral_eq_mul_lintegral_unit_sphere (D : Ms x) {m : ℕ} {Γ : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞} (hm : 0 < m) (hn : 1 ≤ n)
    (hΓ : Good m Γ) (w : x.Kˣ) :
    (∫⁻ kk : RamanujanSelberg.KO x.v n, Γ ((dgG n w).val * kk.1.val) ∂D.dk n) * D.dx {y : x.K | ‖y‖ = 1} =
      D.dk n (UnipotentDiagonalCongruenceSet m) * ∫⁻ y in {y : x.K | ‖y‖ = 1}, Γ (dg ((w : x.K) * y)) ∂D.dx := by
  have := D.haarK n
  have := D.haar
  haveI : IsFiniteMeasure (D.dk n) := ⟨isCompact_univ.measure_lt_top⟩
  set U : Set x.K := {y : x.K | ‖y‖ = 1} with hUdef
  have hU : MeasurableSet U := measurableSet_norm_eq_one
  set L := ∫⁻ kk : RamanujanSelberg.KO x.v n, Γ ((dgG n w).val * kk.1.val) ∂D.dk n with hL
  set J := ∫⁻ y in U, Γ (dg ((w : x.K) * y)) ∂D.dx with hJ
  have y0 : ∀ y ∈ U, y ≠ 0 := fun y hy h => by
    simp only [hUdef, Set.mem_ofPred_eq] at hy; rw [h, norm_zero] at hy; exact zero_ne_one hy
  have step1 : ∀ y ∈ U, ∫⁻ kk : RamanujanSelberg.KO x.v n, Γ (dg ((w : x.K) * y) * kk.1.val) ∂D.dk n = L := by
    intro y hy
    have hy1 : ‖((Units.mk0 y (y0 y hy) : x.Kˣ) : x.K)‖ = 1 := by simpa [hUdef] using hy
    let g0 : RamanujanSelberg.KO x.v n := ⟨dgG n (Units.mk0 y (y0 y hy)), firstDiagonalGL_mem_integralGL _ hy1⟩
    have e : ∀ kk : RamanujanSelberg.KO x.v n, dg ((w : x.K) * y) * kk.1.val = (dgG n w).val * (g0 * kk).1.val := by
      intro kk
      show _ = (dgG n w).val * (dgG n (Units.mk0 y (y0 y hy)) * kk.1).val
      rw [Units.val_mul, firstDiagonalGL_val_eq, firstDiagonalGL_val_eq, Units.val_mk0, ← Matrix.mul_assoc, diagonalElement_mul_eq]
    simp only [e]
    exact lintegral_mul_left_eq_self (fun kk : RamanujanSelberg.KO x.v n => Γ ((dgG n w).val * kk.1.val)) g0
  have hmeas : Measurable (Function.uncurry fun (y : x.K) (kk : RamanujanSelberg.KO x.v n) => Γ (dg ((w : x.K) * y) * kk.1.val)) := by
    have hk : ∀ i j : Fin n, Measurable (fun kk : RamanujanSelberg.KO x.v n => kk.1.val i j) := fun i j =>
      (Continuous.matrix_elem (Units.continuous_val.comp continuous_subtype_val :
        Continuous fun kk : RamanujanSelberg.KO x.v n => ((kk.1 : x.G n).val : Matrix (Fin n) (Fin n) x.K)) i j).measurable
    have hent : ∀ i j : Fin n, Measurable (fun p : x.K × RamanujanSelberg.KO x.v n => (dg ((w : x.K) * p.1) * p.2.1.val : Matrix (Fin n) (Fin n) x.K) i j) := by
      intro i j
      simp only [dg, diagonal_mul]
      by_cases hi : i.val = 0
      · simp only [if_pos hi]
        exact (measurable_const.mul measurable_fst).mul ((hk i j).comp measurable_snd)
      · simp only [if_neg hi, one_mul]
        exact (hk i j).comp measurable_snd
    have hX : @Measurable (x.K × RamanujanSelberg.KO x.v n) (Fin n → Fin n → x.K) _ MeasurableSpace.pi
        (fun p => (dg ((w : x.K) * p.1) * p.2.1.val : Matrix (Fin n) (Fin n) x.K)) :=
      CompatibilityTheory.measurable_pi_lambda _ fun i => CompatibilityTheory.measurable_pi_lambda _ fun j => hent i j
    have hb : @BorelSpace (Fin n → Fin n → x.K) _ MeasurableSpace.pi := Pi.borelSpace
    have heq : (MeasurableSpace.pi : MeasurableSpace (Fin n → Fin n → x.K)) = borel _ := hb.measurable_eq
    have hX' : @Measurable (x.K × RamanujanSelberg.KO x.v n) (Fin n → Fin n → x.K) _ _
        (fun p => (dg ((w : x.K) * p.1) * p.2.1.val : Matrix (Fin n) (Fin n) x.K)) := by
      rw [heq] at hX; exact hX
    exact hΓ.meas.comp hX'
  have step3 : ∀ kk : RamanujanSelberg.KO x.v n, ∫⁻ y in U, Γ (dg ((w : x.K) * y) * kk.1.val) ∂D.dx =
      (UnipotentDiagonalCongruenceSet (n := n) m).indicator (fun _ => J) kk := by
    intro kk
    by_cases hk : kk ∈ UnipotentDiagonalCongruenceSet (n := n) m
    · rw [Set.indicator_of_mem hk]
      obtain ⟨v, t, j, hj, e⟩ := hk
      have ht1 : ‖t‖ = 1 := norm_t hm hn kk v t j hj e
      have ht : t ≠ 0 := by intro h; rw [h, norm_zero] at ht1; exact zero_ne_one ht1
      have h1 : ∀ y ∈ U, Γ (dg ((w : x.K) * y) * kk.1.val) = Γ (dg ((w : x.K) * (t * y))) := by
        intro y hy
        have := good_val hm hΓ (w * Units.mk0 y (y0 y hy)) kk.1 v t ht j hj e
        rw [firstDiagonalGL_val_eq, Units.val_mul, Units.val_mk0] at this
        rw [this]; congr 2; ring
      rw [setLIntegral_congr_fun hU h1]
      exact unit_inv D ht1 (fun y => Γ (dg ((w : x.K) * y)))
    · rw [Set.indicator_of_notMem hk]
      have h0 : ∀ y ∈ U, Γ (dg ((w : x.K) * y) * kk.1.val) = 0 := by
        intro y hy
        by_contra hne
        apply hk
        refine good_zero hΓ (w * Units.mk0 y (y0 y hy)) kk ?_
        rwa [firstDiagonalGL_val_eq, Units.val_mul, Units.val_mk0]
      rw [setLIntegral_congr_fun hU h0, lintegral_zero]
  have hswap := lintegral_lintegral_swap (μ := D.dx.restrict U) (ν := D.dk n) hmeas.aemeasurable
  calc L * D.dx U = ∫⁻ _ in U, L ∂D.dx := (setLIntegral_const U L).symm
    _ = ∫⁻ y in U, ∫⁻ kk : RamanujanSelberg.KO x.v n, Γ (dg ((w : x.K) * y) * kk.1.val) ∂D.dk n ∂D.dx :=
        setLIntegral_congr_fun hU fun y hy => (step1 y hy).symm
    _ = ∫⁻ kk : RamanujanSelberg.KO x.v n, ∫⁻ y in U, Γ (dg ((w : x.K) * y) * kk.1.val) ∂D.dx ∂D.dk n := hswap
    _ = ∫⁻ kk : RamanujanSelberg.KO x.v n, (UnipotentDiagonalCongruenceSet (n := n) m).indicator (fun _ => J) kk ∂D.dk n := lintegral_congr step3
    _ = D.dk n (UnipotentDiagonalCongruenceSet m) * J := by
        rw [lintegral_indicator_const (isOpen_Sset m).measurableSet, mul_comm]

theorem dx_unit_sphere_ne_zero (D : Ms x) : D.dx {y : x.K | ‖y‖ = 1} ≠ 0 := by
  have := D.haar
  obtain ⟨c, hc⟩ : ∃ c : NNReal, D.dx = c • SymplecticTransfer.localFieldHaar x.v :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul D.dx (SymplecticTransfer.localFieldHaar x.v)⟩
  have e : {y : x.K | ‖y‖ = 1} = {y : x.K | ‖y‖ = SymplecticTransfer.qv x.v ^ (0 : ℤ)} := by simp
  have hv : SymplecticTransfer.localFieldHaar x.v {y : x.K | ‖y‖ = 1} ≠ 0 := by
    rw [e, SymplecticTransfer.localVolume_sphere, zpow_zero, one_mul, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ x.v)
  have hc0 : c ≠ 0 := by
    intro h
    apply ArtinGaloisProofs.ShellIntegralChangeOfVariables.B_ne0 D
    rw [hc, h, zero_smul, Measure.coe_zero, Pi.zero_apply]
  rw [hc, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact mul_ne_zero (ENNReal.coe_ne_zero.2 hc0) hv

theorem dx_unit_sphere_ne_top (D : Ms x) : D.dx {y : x.K | ‖y‖ = 1} ≠ ∞ :=
  ne_top_of_le_ne_top (ArtinGaloisProofs.ShellIntegralChangeOfVariables.B_fin D) (measure_mono fun y (hy : ‖y‖ = 1) => (show ‖y‖ ≤ 1 from hy.le))

theorem lintegral_dk_eq_ofReal_mul_lintegral_sphere (D : Ms x) {m : ℕ} {Γ : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞} (hm : 0 < m) (hn : 1 ≤ n)
    (hΓ : Good m Γ) (w : x.Kˣ) :
    ∫⁻ kk : RamanujanSelberg.KO x.v n, Γ ((dgG n w).val * kk.1.val) ∂D.dk n =
      ENNReal.ofReal ((D.dk n (UnipotentDiagonalCongruenceSet m)).toReal / vU D) * ∫⁻ y in {y : x.K | ‖y‖ = 1}, Γ (dg ((w : x.K) * y)) ∂D.dx := by
  have := D.haarK n
  haveI : IsFiniteMeasure (D.dk n) := ⟨isCompact_univ.measure_lt_top⟩
  have e := lintegral_eq_mul_lintegral_unit_sphere D hm hn hΓ w
  have hb0 := dx_unit_sphere_ne_zero D
  have hbt := dx_unit_sphere_ne_top D
  have ha : D.dk n (UnipotentDiagonalCongruenceSet m) ≠ ∞ := measure_ne_top _ _
  have hL : ∫⁻ kk : RamanujanSelberg.KO x.v n, Γ ((dgG n w).val * kk.1.val) ∂D.dk n =
      D.dk n (UnipotentDiagonalCongruenceSet m) * (∫⁻ y in {y : x.K | ‖y‖ = 1}, Γ (dg ((w : x.K) * y)) ∂D.dx) / D.dx {y : x.K | ‖y‖ = 1} := by
    rw [← e, ENNReal.mul_div_cancel_right hb0 hbt]
  rw [hL, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, vU,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hb0 hbt), ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hbt]

end ArtinGaloisProofs.WhittakerShellTorusReduction
