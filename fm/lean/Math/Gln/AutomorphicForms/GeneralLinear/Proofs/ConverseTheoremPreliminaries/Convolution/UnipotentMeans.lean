import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.TranslateDifferences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementConvolutionBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.SiegelSetDecayProof GeneralLinearForms.Proofs₂.RoundPart1

theorem uni_nsmul {R : Type} [CommRing R] {n i : ℕ} (x : Blk n i → R) (j : ℕ) : (uni (j • x) : GL (Fin n) R) = uni x ^ j := by
  induction j with
  | zero => rw [zero_smul, pow_zero]; exact left_eq_mul.1 (by rw [← uni_add 0, add_zero])
  | succ j ih => rw [succ_nsmul, uni_add, ih, pow_succ]

theorem gap' {m : ℕ} (x : Fin (m + 2) → ℝ) {c : ℝ} (h : ∀ i j, i ≤ j → x j ≤ x i + c) : ∃ i : Fin (m + 1),
    ∀ a b, x a - x b ≤ (m + 2 : ℕ) * max (x i.castSucc - x i.succ) 0 + c := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i : Fin (m + 1) => x i.castSucc - x i.succ
  refine ⟨i, fun a b => ?_⟩
  generalize hG : max (x i.castSucc - x i.succ) 0 = G
  have G0 : 0 ≤ G := hG ▸ le_max_right _ _
  have c0 : 0 ≤ c := by linarith [h 0 0 le_rfl]
  have mono : Monotone fun a : Fin (m + 2) => x a + a.val * G := Fin.monotone_iff_le_succ.2 fun l => by
    have := (hi l).trans (hG ▸ le_max_left _ _)
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith
  rcases le_total a b with e | e
  · have := mono e
    dsimp only at this
    have b1 : (b.val : ℝ) ≤ (m + 2 : ℕ) := Nat.cast_le.2 b.2.le
    nlinarith [Nat.cast_nonneg (α := ℝ) a.val]
  · have := h b a e
    have : 0 ≤ ((m + 2 : ℕ) : ℝ) * G := by positivity
    linarith

variable {k : Type} [Field k] [NumberField k] {n i : ℕ}

theorem avg_dif [AdeleTopologyProperties k] (V : AdelicAverageProperties k (Blk n i)) {w : G k n → ℂ} (cw : Continuous w) (iv : ∀ γ g, w (rat γ * g) = w g) {g}
    (cu : avg (fun y : Blk n i → Ad k => w (uni y * g)) = 0) {N : ℕ} (N0 : N ≠ 0) (P : ℕ) :
    avg (fun y : Blk n i → Ad k => ∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℂ) * w (uni (j • N • y) * g)) = w g := by
  have cf : Continuous fun y : Blk n i → Ad k => w (uni y * g) := cw.comp' (cont_uni.mul_const g)
  have cj : ∀ j : ℕ, Continuous fun y : Blk n i → Ad k => w (uni (j • N • y) * g) := fun j =>
    cf.comp' ((continuous_nsmul j).comp' (continuous_nsmul N))
  have val : ∀ j : ℕ, avg (fun y : Blk n i → Ad k => w (uni (j • N • y) * g)) = if j = 0 then w g else 0 := fun j => by
    split_ifs with e
    · have := V.prob
      simp [e, show (uni (0 : Blk n i → Ad k) : G k n) = 1 from left_eq_mul.1 (by rw [← uni_add 0, add_zero]), avg]
    · rw [← cu, ← avg_smul V cf (fun ξ y => by
          show w (uni _ * g) = w (uni y * g)
          rw [uni_add, mul_assoc, show uni (ra ξ) = rat (uni ξ) from (uni_map _ _).symm, iv]) (mul_ne_zero e N0)]
      simp only [mul_smul]
  unfold avg at val ⊢
  rw [integral_finsetSum _ fun j _ => (V.int _ (cj j)).const_mul _]
  simp only [integral_const_mul, val]
  rw [Finset.sum_eq_single 0 (fun j _ e => by simp [e]) (fun e => (e (by simp)).elim)]
  simp

theorem avg_le [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (V : AdelicAverageProperties k ι) (mD : MeasurableSet (D0 k)) {H : (ι → Ad k) → ℂ} {b : ℝ≥0∞}
    (h : ∀ y : ι → Ad k, (∀ p, y p ∈ D0 k) → ‖H y‖ₑ ≤ b) : ‖avg H‖ₑ ≤ b := by
  have := V.prob
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae ((ae_restrict_mem (.univ_pi fun _ => mD)).mono
    fun y hy => h y fun p => hy p trivial)).trans_eq ?_)
  rw [lintegral_const, measure_univ, mul_one]

theorem nat_le (A : AdeleComponentProperties k) (j : ℕ) (v : Pl k) : ‖pv v (j : Ad k)‖ ≤ 1 := by
  have := (A.alg j).2.2.2 ⟨j, by simp⟩ v
  rwa [map_natCast] at this

theorem geo (A : AdeleComponentProperties k) (L : IdeleLogNormProperties k) (C : AdelicGLComponentProperties k n) {K : Set (G k n)} (cK : IsCompact K) (M : (Ad k)ˣ) {R : ℝ}
    (hR : D0 k ⊆ box R) : ∃ (N₀ : ℕ) (E : ℝ), N₀ ≠ 0 ∧ 0 ≤ E ∧ ∀ κ ∈ K, ∀ (x : Fin n → ℝ) (i : ℕ) (a : ℝ),
      (∀ p : Blk n i, x p.1.2 - x p.1.1 ≤ a) → ∀ y : Blk n i → Ad k, (∀ p, y p ∈ D0 k) → ∃ u : GL (Fin n) (EE k),
        ‖u.val - 1‖ ≤ E * Real.exp (a / Module.finrank ℚ k) ∧ ∀ w : G k n → ℂ, Lev Set.univ M w → ∀ j : ℕ,
          w (uni (j • N₀ • y) * ((dg fun i => zr k (x i)) * κ)) = w ((dg fun i => zr k (x i)) * κ * jE u ^ j) := by
  obtain ⟨E, E0, hE⟩ := bE C cK
  obtain ⟨N₀, N0, hN⟩ := fix A C cK M
  refine ⟨N₀, E * (n * (N₀ * |R|)), N0, by positivity, fun κ κ1 x i a ha y hy => ?_⟩
  generalize ht : (dg fun i => zr k (x i)) = t
  have zz : ∀ s r, (zr k (x s))⁻¹ * zr k (x r) = zr k (x r - x s) := fun s r =>
    inv_mul_eq_of_eq_mul (by rw [← L.zr'.2, add_sub_cancel])
  generalize hy' : (fun p : Blk n i => (((zr k (x p.1.1))⁻¹ * zr k (x p.1.2) : (Ad k)ˣ) : Ad k) * (N₀ • y) p) = y'
  refine ⟨glInfiniteComponent (κ⁻¹ * uni y' * κ), ?_, fun w lev j => ?_⟩
  · rw [map_mul, map_mul, map_inv, show glInfiniteComponent (uni _) = _ from uni_map pinf _, (conj_unipotent_val_sub_one_and_inv _ _).1]
    refine norm_mul₃_le.trans ?_
    rw [mul_right_comm]
    refine (mul_le_mul (hE κ κ1) (SmoothVectorGaugeEstimate.nrm_le (C := Real.exp (a / Module.finrank ℚ k) * (N₀ * |R|)) (by positivity)
      fun s r => ?_) (norm_nonneg _) E0).trans_eq (by ring)
    simp only [blk, Matrix.of_apply]
    split_ifs with h
    · simp only [← hy', Function.comp, zz, map_mul, Pi.smul_apply, map_nsmul]
      exact norm_mul_le_of_le (zr_box L (ha ⟨(s, r), h⟩)).1 (norm_nsmul_le.trans
        (mul_le_mul_of_nonneg_left ((hR (hy _)).1.trans (le_abs_self R)) N₀.cast_nonneg))
    · rw [norm_zero]; positivity
  · have e1 : uni (N₀ • y) * (t * κ) = t * κ * (κ⁻¹ * uni y' * κ) := by
      rw [← mul_assoc, ← ht, unipotent_mul_diagonal, hy']; group
    have e2 : ∀ j : ℕ, uni (N₀ • y) ^ j * (t * κ) = t * κ * (κ⁻¹ * uni y' * κ) ^ j := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, e1, mul_assoc, ← pow_succ']
    have e3 : (κ⁻¹ * uni y' * κ) ^ j = κ⁻¹ * uni (j • y') * κ := by
      have := conj_pow (a := κ⁻¹) (b := uni y') (i := j)
      rwa [inv_inv, ← uni_nsmul] at this
    have nr := hN κ κ1 i (j • y') fun v p => by
      rw [← hy', Pi.smul_apply, zz, nsmul_eq_mul, map_mul, map_mul, (L.zr _).2.2, one_mul, Pi.smul_apply, nsmul_eq_mul, map_mul,
        norm_mul, norm_mul]
      calc _ ≤ 1 * (‖pv v (N₀ : Ad k)‖ * 1) := by
            gcongr
            exacts [nat_le A j v, (hy p).2 v]
        _ = _ := by ring
    rw [uni_nsmul, e2, ← map_pow, ← map_pow, e3, ← lev _ (t * κ * jE (glInfiniteComponent (κ⁻¹ * uni (j • y') * κ))) nr]
    congr 1; group

end GeneralLinearForms.Proofs₂.GodementConvolutionBound
