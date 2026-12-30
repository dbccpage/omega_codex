import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GrowthAndConvergence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.AbsoluteConvergence
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.z6conv
open ArtinGaloisProofs.LaurentPolynomialValue (P box mem_box)
variable {x : LF} {n : ℕ}

theorem det_bd {R : ℝ} (hR : 0 ≤ R) (A : Matrix (Fin n) (Fin n) x.K) (h : ∀ i j, ‖A i j‖ ≤ R) : ‖A.det‖ ≤ R ^ n := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hR n) fun σ _ => ?_
  have e : ∀ (u : ℤˣ) (z : x.K), ‖u • z‖ = ‖z‖ := fun u z => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [e, norm_prod]
  exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _).trans_eq (by simp)

theorem inv_bd {R : ℝ} (hR : 1 ≤ R) (g : x.G n) (h : ∀ i j, ‖g.val i j‖ ≤ R) (i j : Fin n) :
    ‖g⁻¹.val i j‖ ≤ R ^ n / ‖g.val.det‖ := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv,
    inv_mul_eq_div]
  gcongr
  rw [Matrix.adjugate_apply]
  refine det_bd (zero_le_one.trans hR) _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp [hR, zero_le_one.trans hR]
  · exact h a b

theorem det_pos (g : x.G n) : 0 < ‖g.val.det‖ := norm_pos_iff.2 (GeneralLinearGroup.det g).ne_zero

def Kb (x : LF) (n : ℕ) (r : ℝ) : Set (x.G n) := {g | (∀ i j, ‖g.val i j‖ ≤ r) ∧ ∀ i j, ‖g⁻¹.val i j‖ ≤ r}

theorem isCompact_Kb₂ (r : ℝ) : IsCompact (Kb x n r) := by
  let B : Set (Matrix (Fin n) (Fin n) x.K) := box x n r
  have hB : IsCompact B := ArtinGaloisProofs.LaurentPolynomialValue.box_compact r
  have h := (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin n) (Fin n) x.K)).isCompact_preimage
    (hB.prod (hB.image MulOpposite.continuous_op))
  convert h using 1
  ext g
  constructor
  · exact fun hg => ⟨mem_box.2 hg.1, ⟨_, mem_box.2 hg.2, rfl⟩⟩
  · rintro ⟨h1, y, hy, e⟩
    have e' : y = g⁻¹.val := MulOpposite.op_injective e
    exact ⟨mem_box.1 h1, mem_box.1 (e' ▸ hy)⟩

theorem cover (x : LF) (R : ℝ) (ϖ : x.K) (h0 : ϖ ≠ 0) : ∃ A N : ℕ, 0 < N ∧ ∀ j : ℕ, ∃ T : Finset x.K, T.card ≤ A * N ^ j ∧
    ∀ y : x.K, ‖y‖ ≤ R → ∃ c ∈ T, ‖y - c‖ ≤ ‖ϖ‖ ^ j := by
  have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 h0
  have key : ∀ S s : ℝ, 0 < s → ∃ T : Finset x.K, ∀ y : x.K, ‖y‖ ≤ S → ∃ c ∈ T, ‖y - c‖ ≤ s := fun S s hs => by
    obtain ⟨T, -, hT⟩ := (isCompact_closedBall (0 : x.K) S).elim_nhds_subcover (fun c => Metric.closedBall c s)
      fun c _ => Metric.closedBall_mem_nhds c hs
    refine ⟨T, fun y hy => ?_⟩
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 (hT (mem_closedBall_zero_iff.2 hy))
    exact ⟨c, hc, by simpa [dist_eq_norm] using hyc⟩
  obtain ⟨T0, h0'⟩ := key R 1 one_pos
  obtain ⟨T1, h1⟩ := key 1 ‖ϖ‖ hp
  refine ⟨T0.card, T1.card + 1, Nat.succ_pos _, fun j => ?_⟩
  induction j with
  | zero => exact ⟨T0, by simp, by simpa using h0'⟩
  | succ j ih =>
    obtain ⟨T, hc, hT⟩ := ih
    refine ⟨(T ×ˢ T1).image fun p => p.1 + ϖ ^ j * p.2, ?_, fun y hy => ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul hc (Nat.le_succ _)
    obtain ⟨c, hcT, hyc⟩ := hT y hy
    obtain ⟨d, hd, hyd⟩ := h1 ((y - c) / ϖ ^ j) (by rw [norm_div, norm_pow]; exact (div_le_one (pow_pos hp j)).2 hyc)
    refine ⟨_, Finset.mem_image.2 ⟨(c, d), Finset.mem_product.2 ⟨hcT, hd⟩, rfl⟩, ?_⟩
    have e : y - (c + ϖ ^ j * d) = ϖ ^ j * ((y - c) / ϖ ^ j - d) := by
      rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero j h0)]; ring
    rw [e, norm_mul, norm_pow, pow_succ]
    gcongr

theorem inv_mul_mem_bounded_of_congruent {R a : ℝ} (hR : 1 ≤ R) (ha : 0 < a) (ha' : a ≤ 1) {k : ℕ} {g g' : x.G n} (hg : ∀ i j, ‖g.val i j‖ ≤ R)
    (hgk : a ^ (k + 1) * R ^ n ≤ ‖g.val.det‖) (hgk' : ‖g.val.det‖ ≤ a ^ k * R ^ n)
    (hk : a ^ (k + 1) * R ^ n ≤ ‖g'.val.det‖) (hd : ∀ i j, ‖g'.val i j - g.val i j‖ ≤ a ^ (k + 1)) :
    g⁻¹ * g' ∈ Kb x n a⁻¹ := by
  have hRn : 0 < R ^ n := pow_pos (one_pos.trans_le hR) n
  have hgi : ∀ i j, ‖g⁻¹.val i j‖ ≤ (a ^ (k + 1))⁻¹ := fun i j => (inv_bd hR g hg i j).trans (by
    rw [div_le_iff₀ (det_pos g), ← div_eq_inv_mul, le_div_iff₀ (pow_pos ha _), mul_comm]; exact hgk)
  have h1 : ∀ i j, ‖(g⁻¹ * g').val i j‖ ≤ 1 := fun i j => by
    have e : (g⁻¹ * g').val = 1 + g⁻¹.val * (g'.val - g.val) := by
      rw [mul_sub, Units.inv_mul, Units.val_mul]; abel
    rw [e, Matrix.add_apply, Matrix.mul_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [Matrix.one_apply]; split_ifs <;> simp
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ => ?_
    rw [norm_mul, Matrix.sub_apply]
    exact (mul_le_mul (hgi i l) (hd l j) (norm_nonneg _) (inv_nonneg.2 (pow_pos ha _).le)).trans_eq
      (inv_mul_cancel₀ (pow_pos ha _).ne')
  have hinv : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha'
  refine ⟨fun i j => (h1 i j).trans hinv, fun i j => (inv_bd le_rfl _ h1 i j).trans ?_⟩
  rw [one_pow, one_div]
  refine inv_anti₀ ha ?_
  have e : (g⁻¹ * g').val.det = (g.val.det)⁻¹ * g'.val.det := by
    rw [Units.val_mul, Matrix.det_mul, Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [e, norm_mul, norm_inv, ← div_eq_inv_mul, le_div_iff₀ (det_pos g)]
  calc a * ‖g.val.det‖ ≤ a * (a ^ k * R ^ n) := by gcongr
    _ = a ^ (k + 1) * R ^ n := by ring
    _ ≤ _ := hk

def Bd (x : LF) (n : ℕ) (R : ℝ) : Set (x.G n) := {g | ∀ i j, ‖g.val i j‖ ≤ R}

theorem det_cont : Continuous fun g : x.G n => ‖g.val.det‖ := (Units.continuous_val.matrix_det).norm

theorem det_fin (μ : Measure (x.G n)) [μ.IsHaarMeasure] {R : ℝ} (hR : 1 ≤ R) : ∃ t : ℕ,
    ∫⁻ g, (Bd x n R).indicator (fun g => ENNReal.ofReal (‖g.val.det‖ ^ t)) g ∂μ < ⊤ := by
  obtain ⟨ϖ, hϖ, ha'⟩ := NormedField.exists_norm_lt_one x.K
  set a := ‖ϖ‖
  obtain ⟨A, N, hN, hcov⟩ := cover x R ϖ (norm_pos_iff.1 hϖ)
  choose T hTc hT using hcov
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ((N : ℝ) ^ (n * n))⁻¹ from
    inv_pos.2 (pow_pos (Nat.cast_pos.2 hN) _)) ha'
  refine ⟨t, ?_⟩
  let Band : ℕ → Set (x.G n) := fun k =>
    {g | (∀ i j, ‖g.val i j‖ ≤ R) ∧ a ^ (k + 1) * R ^ n ≤ ‖g.val.det‖ ∧ ‖g.val.det‖ ≤ a ^ k * R ^ n}
  let near : ∀ k, (Fin n → Fin n → T (k + 1)) → x.G n → Prop :=
    fun k b g => g ∈ Band k ∧ ∀ i j, ‖g.val i j - (b i j).1‖ ≤ a ^ (k + 1)
  let rep : ∀ k, (Fin n → Fin n → T (k + 1)) → x.G n := fun k b => Classical.epsilon (near k b)
  let U : ℕ → Set (x.G n) := fun k => ⋃ b, (fun y => (rep k b)⁻¹ * y) ⁻¹' Kb x n a⁻¹
  have hU : ∀ k, ∀ g ∈ Band k, g ∈ U k := fun k g hg => by
    choose b hb hb' using fun i j => hT (k + 1) (g.val i j) (hg.1 i j)
    have hn : near k (fun i j => ⟨b i j, hb i j⟩) g := ⟨hg, hb'⟩
    obtain ⟨⟨r1, r2, r3⟩, r4⟩ := Classical.epsilon_spec (p := near k _) ⟨g, hn⟩
    refine Set.mem_iUnion.2 ⟨fun i j => ⟨b i j, hb i j⟩, inv_mul_mem_bounded_of_congruent hR hϖ ha'.le r1 r2 r3 hg.2.1 fun i j => ?_⟩
    rw [← sub_sub_sub_cancel_right _ _ (b i j), sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb' i j) (by rw [norm_neg]; exact r4 i j))
  have hUm : ∀ k, MeasurableSet (U k) := fun k => MeasurableSet.iUnion fun b =>
    ((isCompact_Kb₂ a⁻¹).isClosed.preimage (continuous_const.mul continuous_id)).measurableSet
  have hμU : ∀ k, μ (U k) ≤ ((A * N ^ (k + 1)) ^ (n * n) : ℕ) * μ (Kb x n a⁻¹) := fun k => by
    refine (measure_iUnion_fintype_le μ _).trans ?_
    simp only [measure_preimage_mul, Finset.sum_const, nsmul_eq_mul]
    gcongr
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [← pow_mul]
    exact Nat.pow_le_pow_left (hTc (k + 1)) _
  have hpt : ∀ g : x.G n, (Bd x n R).indicator (fun g => ENNReal.ofReal (‖g.val.det‖ ^ t)) g ≤
      ∑' k, (U k).indicator (fun _ => ENNReal.ofReal ((a ^ k * R ^ n) ^ t)) g := fun g => by
    by_cases hg : ∀ i j, ‖g.val i j‖ ≤ R
    swap
    · rw [Set.indicator_of_notMem (show g ∉ Bd x n R from hg)]; exact zero_le
    rw [Set.indicator_of_mem (show g ∈ Bd x n R from hg)]
    have hRn : 0 < R ^ n := pow_pos (one_pos.trans_le hR) n
    obtain ⟨k, h1, h2⟩ := exists_nat_pow_near_of_lt_one (div_pos (det_pos g) hRn)
      ((div_le_one hRn).2 (det_bd (zero_le_one.trans hR) _ hg)) hϖ ha'
    rw [lt_div_iff₀ hRn] at h1
    rw [div_le_iff₀ hRn] at h2
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [Set.indicator_of_mem (hU k g ⟨hg, h1.le, h2⟩)]
    gcongr
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_tsum fun k => (measurable_const.indicator (hUm k)).aemeasurable]
  simp only [lintegral_indicator_const (hUm _)]
  set c : ℝ := ((A * N : ℕ) : ℝ) ^ (n * n) * (R ^ n) ^ t
  set w : ℝ := (N : ℝ) ^ (n * n) * a ^ t
  have hw : w < 1 := by
    have hp : (0 : ℝ) < (N : ℝ) ^ (n * n) := pow_pos (Nat.cast_pos.2 hN) _
    exact (mul_lt_mul_of_pos_left ht hp).trans_eq (mul_inv_cancel₀ hp.ne')
  have hs : Summable fun k : ℕ => c * w ^ k := (summable_geometric_of_lt_one (by positivity) hw).mul_left c
  have hc0 : 0 ≤ c := by have := one_pos.trans_le hR; positivity
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl (hμU k)) ?_
  have e : ∀ k, ENNReal.ofReal ((a ^ k * R ^ n) ^ t) * (((A * N ^ (k + 1)) ^ (n * n) : ℕ) * μ (Kb x n a⁻¹)) =
      ENNReal.ofReal (c * w ^ k) * μ (Kb x n a⁻¹) := fun k => by
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by have := one_pos.trans_le hR; positivity)]
    congr 2
    simp only [c, w]; push_cast
    ring
  simp only [e, ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]; exact ENNReal.ofReal_lt_top)
    (isCompact_Kb₂ _).measure_lt_top

end ArtinGaloisProofs.z6conv
