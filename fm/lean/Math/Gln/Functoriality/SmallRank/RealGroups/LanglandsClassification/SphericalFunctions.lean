import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
section
open Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.L
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem realDegree_pos₁₁ : 0 < dk 𝕜 := Module.finrank_pos
theorem iwasawaDiag_pos (g : G 𝕜 n) (a) : 0 < dI g a := norm_pos_iff.2 (tri_ne (iwasawa_decomposition₂ g).choose_spec.choose_spec.2.1 a)
theorem tri_diag {b c : Matrix (Fin n) (Fin n) 𝕜} (hb : b.BlockTriangular id) (hc : c.BlockTriangular id) (a) :
    (b * c) a a = b a a * c a a := by
  rw [mul_apply, Finset.sum_eq_single a _ (by simp)]
  intro x _ h
  rcases lt_or_gt_of_ne h with h | h
  · rw [hb h, zero_mul]
  · rw [hc h, mul_zero]
theorem sphericalFunction_pos (ν) (g : G 𝕜 n) : 0 < ph ν g := prod_pos fun a _ => Real.rpow_pos_of_pos (iwasawaDiag_pos g a) _
theorem continuous_of_smoothG₄ {f : G 𝕜 n → ℂ} (h : SmoothG f) : Continuous f :=
  smoothG_continuous_comp h (γ := id) fun a b => by fun_prop
variable (hE : Ext 𝕜)
include hE
theorem dI_blockTriangular_mul {b : G 𝕜 n} (hb : b.val.BlockTriangular id) (g a) : dI (b * g) a = ‖b.val a a‖ * dI g a := by
  obtain ⟨c, k, hk, hc, rfl⟩ := iwasawa_decomposition₂ g
  rw [← mul_assoc, (hE n).2.1 _ _ (hb.mul hc) hk, (hE n).2.1 _ _ hc hk, Units.val_mul, tri_diag hb hc, norm_mul]
theorem dI_mul_maximalCompact (g : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : dI (g * k) a = dI g a := by
  obtain ⟨c, l, hl, hc, rfl⟩ := iwasawa_decomposition₂ g
  rw [mul_assoc, (hE n).2.1 _ _ hc (mul_mem hl hk), (hE n).2.1 _ _ hc hl]
theorem iwasawaDiag_one (a : Fin n) : dI (1 : G 𝕜 n) a = 1 := by
  simpa using (hE n).2.1 1 1 blockTriangular_one (one_mem _) a
theorem continuous_dI (a : Fin n) : Continuous fun g : G 𝕜 n => dI g a := by
  exact Complex.continuous_re.comp (continuous_of_smoothG₄ ((hE n).1 a))
theorem continuous_ph (ν) : Continuous (ph (𝕜 := 𝕜) (n := n) ν) :=
  continuous_finsetProd _ fun a _ => (continuous_dI hE a).rpow_const fun g => .inl (iwasawaDiag_pos g a).ne'
theorem continuous_rowExteriorNorm (i) : Continuous (RowExteriorNorm (𝕜 := 𝕜) (n := n) i) := continuous_finsetProd _ fun a _ => continuous_dI hE a
theorem ph_mul_maximalCompact (ν) (g : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : ph ν (g * k) = ph ν g := by simp only [ph, dI_mul_maximalCompact hE g hk]
theorem ph_blockTriangular_mul (ν) {b : G 𝕜 n} (hb : b.val.BlockTriangular id) (g) :
    ph ν (b * g) = (∏ a, ‖b.val a a‖ ^ (dk 𝕜 * (ν a + (rhoB n a).re))) * ph ν g := by
  rw [ph, ph, ← prod_mul_distrib]
  exact prod_congr rfl fun a _ => by rw [dI_blockTriangular_mul hE hb, Real.mul_rpow (norm_nonneg _) (iwasawaDiag_pos _ _).le]
theorem sphericalFunction_one (ν) : ph ν (1 : G 𝕜 n) = 1 := by simp [ph, iwasawaDiag_one hE]
theorem exists_ph_mul_right_le (ν) (m : G 𝕜 n) : ∃ C, 0 ≤ C ∧ ∀ g, ph ν (g * m) ≤ C * ph ν g := by
  obtain ⟨C, hC⟩ := (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n)).bddAbove_image
    ((continuous_ph hE ν).comp (continuous_id.mul (continuous_const (y := m)))).continuousOn
  refine ⟨C, (sphericalFunction_pos _ _).le.trans (hC ⟨1, one_mem _, rfl⟩), fun g => ?_⟩
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  rw [mul_assoc, ph_blockTriangular_mul hE ν hb, ph_blockTriangular_mul hE ν hb, ← one_mul k, ph_mul_maximalCompact hE ν 1 hk, sphericalFunction_one hE, mul_one, one_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC ⟨k, hk, rfl⟩) (prod_nonneg fun a _ => by positivity)
omit hE
theorem abel (c : ℕ → ℝ) (l : ℕ → ℝ) (N : ℕ) :
    ∑ a ∈ range N, c a * (l a - l (a + 1)) = c 0 * l 0 - c N * l N + ∑ a ∈ range N, (c (a + 1) - c a) * l (a + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, sum_range_succ, ih]; ring
theorem rowExteriorNorm_pos (i) (g : G 𝕜 n) : 0 < RowExteriorNorm i g := prod_pos fun a _ => iwasawaDiag_pos g a
theorem Dl_top_eq_one (g : G 𝕜 n) : RowExteriorNorm n g = 1 := prod_eq_one fun a h => absurd (mem_filter.1 h).2 (not_le.2 a.2)
theorem rowExteriorNorm_eq_dI_mul_succ (g : G 𝕜 n) (a : Fin n) : RowExteriorNorm a g = dI g a * RowExteriorNorm (a + 1) g := by
  rw [RowExteriorNorm, RowExteriorNorm, ← prod_insert (by simp)]
  congr 1; ext x; simp [Fin.ext_iff]; omega
def ex (ν : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then ν ⟨i, h⟩ else 0
theorem rho_re (a : Fin n) : (rhoB n a).re = ((n : ℝ) - 1) / 2 - a := by simp [rhoB]
theorem log_ph_eq_sum_log_rowExteriorNorm (ν) {g : G 𝕜 n} (h0 : RowExteriorNorm 0 g = 1) : Real.log (ph ν g) =
    dk 𝕜 * ∑ a ∈ range n, (ex ν (a + 1) - ex ν a - 1) * Real.log (RowExteriorNorm (a + 1) g) := by
  have := abel (fun a => ex ν a + (((n : ℝ) - 1) / 2 - a)) (fun a => Real.log (RowExteriorNorm a g)) n
  simp only [h0, Dl_top_eq_one, Real.log_one, mul_zero, sub_zero, zero_add] at this
  rw [ph, Real.log_prod fun a _ => (Real.rpow_pos_of_pos (iwasawaDiag_pos g a) _).ne']
  rw [show ∑ a ∈ range n, (ex ν (a + 1) - ex ν a - 1) * Real.log (RowExteriorNorm (a + 1) g) = _ from
    (sum_congr rfl fun a _ => by push_cast; ring).trans this.symm, ← Fin.sum_univ_eq_sum_range, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Real.log_rpow (iwasawaDiag_pos g a), rowExteriorNorm_eq_dI_mul_succ g a, Real.log_mul (iwasawaDiag_pos g a).ne' (rowExteriorNorm_pos _ _).ne', rho_re, ex, dif_pos a.2]
  ring
def ej (n j : ℕ) (ε : ℝ) (a : Fin n) : ℝ := if a.val < j then ε else 0
theorem dom (hM : Mon 𝕜) {ν : Fin n → ℝ} (hν : Antitone ν) (j : ℕ) {ε η t : ℝ} (e1 : ε ≤ 1) (h0 : 0 ≤ η)
    (h : ∀ a b : Fin n, a.val < j → j ≤ b.val → ε ≤ ν a - ν b + η) (t0 : 0 < t) (t1 : t ≤ 1) (Y : LowerLeftBlockIndex n j → 𝕜) :
    ph ν (nb j Y) * ph (-ν) (nb j (t • Y)) ≤ t ^ (-(dk 𝕜 * n * n * η)) * ph (ej n j ε) (nb j Y) := by
  have M := fun i => hM n j i Y t t0.le t1
  have z := (hM n j 0 (t • Y) 1 zero_le_one le_rfl).2.2.2.1
  rw [← Real.log_le_log_iff (mul_pos (sphericalFunction_pos _ _) (sphericalFunction_pos _ _)) (mul_pos (by positivity) (sphericalFunction_pos _ _)),
    Real.log_mul (sphericalFunction_pos _ _).ne' (sphericalFunction_pos _ _).ne', Real.log_mul (by positivity) (sphericalFunction_pos _ _).ne',
    log_ph_eq_sum_log_rowExteriorNorm _ (M 0).2.2.2.1, log_ph_eq_sum_log_rowExteriorNorm _ z, log_ph_eq_sum_log_rowExteriorNorm _ (M 0).2.2.2.1, Real.log_rpow t0,
    show -((dk 𝕜 : ℝ) * n * n * η) * Real.log t = dk 𝕜 * ∑ _a ∈ range n, -(n * η * Real.log t) by simp; ring,
    ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => ?_) (by positivity)
  have lt : Real.log t ≤ 0 := Real.log_nonpos t0.le t1
  have q : 0 ≤ -(n * Real.log t) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have ha := mem_range.1 ha
  by_cases e : a + 1 = n
  · simp only [e, Dl_top_eq_one, Real.log_one, mul_zero, add_zero]; nlinarith
  have hb : a + 1 < n := by omega
  obtain ⟨m1, m2, m3, -⟩ := M (a + 1)
  have l1 := Real.log_nonneg m1
  have l2 := Real.log_le_log (rowExteriorNorm_pos _ _) m2
  have l3 := Real.log_le_log (mul_pos (by positivity) (rowExteriorNorm_pos _ _)) m3
  rw [Real.log_mul (by positivity) (rowExteriorNorm_pos _ _).ne', Real.log_pow] at l3
  have a1 : ν ⟨a + 1, hb⟩ ≤ ν ⟨a, ha⟩ := hν (by simp [Fin.le_def])
  simp only [ex, dif_pos ha, dif_pos hb, ej, Pi.neg_apply]
  generalize Real.log (RowExteriorNorm (a + 1) (nb j Y)) = L at *
  generalize Real.log (RowExteriorNorm (a + 1) (nb j (t • Y))) = L' at *
  have q2 : 0 ≤ η * (-(n * Real.log t) - (L - L')) := mul_nonneg h0 (by linarith)
  split_ifs with h1 h2 h2
  · nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 l2), mul_nonneg h0 q]
  · omega
  · have := h ⟨a, ha⟩ ⟨a + 1, hb⟩ h2 (not_lt.1 h1)
    nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 l2), mul_nonneg (sub_nonneg.2 e1) l1]
  · nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 l2), mul_nonneg h0 q]
end LocalHarmonicAnalysis.Lr.L
end
end
section
open Matrix MeasureTheory Finset Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.L
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ}
instance instSecondCountableTopologyG : SecondCountableTopology (G 𝕜 n) := val_emb.secondCountableTopology
instance (S : Subgroup (G 𝕜 n)) [CompactSpace S] : (hm S).IsHaarMeasure := hm_isHaarMeasure S
instance (S : Subgroup (G 𝕜 n)) [CompactSpace S] : IsProbabilityMeasure (hm S) := isProbabilityMeasure_hm S
theorem inv_val {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : (k⁻¹).val = k.valᴴ :=
  Units.inv_eq_of_mul_eq_one_left (mem_unitaryMaximalCompact.1 hk)
theorem upperRight_eq_zero_of_mem_compactInterLevi {k : G 𝕜 n} (hk : k ∈ MaximalCompactInterLevi 𝕜 n j) (a b : Fin n) (ha : a.val < j) (hb : j ≤ b.val) : k.val a b = 0 := by
  have := (inv_mem hk).2 b a ha hb
  rw [inv_val hk.1, conjTranspose_apply] at this
  simpa using this
def cj (k : G 𝕜 n) : (LowerLeftBlockIndex n j → 𝕜) →ₗ[ℝ] (LowerLeftBlockIndex n j → 𝕜) where
  toFun X p := (k.val * nM j X * (k⁻¹).val) p.1.1 p.1.2
  map_add' X Y := funext fun p => by
    rw [show nM j (X + Y) = nM j X + nM j Y by ext a b; simp only [nM, Matrix.add_apply]; split_ifs <;> simp]
    simp [mul_add, add_mul]
  map_smul' c X := funext fun p => by
    rw [show nM j (c • X) = c • nM j X by ext a b; simp only [nM, Matrix.smul_apply]; split_ifs <;> simp]
    simp
theorem nM_cj_eq_conj {k : G 𝕜 n} (hk : k ∈ MaximalCompactInterLevi 𝕜 n j) (X : LowerLeftBlockIndex n j → 𝕜) : nM j (cj k X) = k.val * nM j X * (k⁻¹).val := by
  ext a b
  rw [nM]
  split_ifs with h
  · rfl
  simp only [mul_apply, sum_mul]
  refine (sum_eq_zero fun d _ => sum_eq_zero fun c _ => ?_).symm
  rw [nM]
  split_ifs with e
  · by_cases h1 : b.val < j
    · rw [upperRight_eq_zero_of_mem_compactInterLevi hk a c (by omega) e.2]; simp
    · rw [upperRight_eq_zero_of_mem_compactInterLevi (inv_mem hk) d b e.1 (by omega)]; simp
  · simp
theorem mul_nb_eq_nb_cj_mul {k : G 𝕜 n} (hk : k ∈ MaximalCompactInterLevi 𝕜 n j) (X : LowerLeftBlockIndex n j → 𝕜) : k * nb j X = nb j (cj k X) * k := Units.ext (by
  show k.val * (1 + nM j X) = (1 + nM j (cj k X)) * k.val
  rw [nM_cj_eq_conj hk]; simp [mul_add, add_mul, mul_assoc])
theorem eq_of_nM_eq {X Y : LowerLeftBlockIndex n j → 𝕜} (h : nM j X = nM j Y) : X = Y := funext fun p => by
  have := congrFun (congrFun h p.1.1) p.1.2
  simpa [nM, p.2] using this
def fr (X : LowerLeftBlockIndex n j → 𝕜) : ℝ := ∑ p, ‖X p‖ ^ 2
theorem fr_eq (X : LowerLeftBlockIndex n j → 𝕜) : (fr X : 𝕜) = ((nM j X)ᴴ * nM j X).trace := by
  simp only [trace, Matrix.diag, mul_apply, conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
  rw [sum_comm, ← Fintype.sum_prod_type', ← Fintype.sum_subtype_add_sum_subtype
    (fun p : Fin n × Fin n => p.2.val < j ∧ j ≤ p.1.val), sum_eq_zero (s := univ) (f := fun p : {p // ¬_} => _)
      fun p _ => by simp [nM, p.2], add_zero, fr]
  push_cast
  exact sum_congr rfl fun p _ => by simp [nM, p.2]
theorem fr_cj_eq {k : G 𝕜 n} (hk : k ∈ MaximalCompactInterLevi 𝕜 n j) (X : LowerLeftBlockIndex n j → 𝕜) : fr (cj k X) = fr X := by
  refine RCLike.ofReal_injective (K := 𝕜) ?_
  rw [fr_eq, fr_eq, nM_cj_eq_conj hk, inv_val hk.1]
  have h := mem_unitaryMaximalCompact.1 hk.1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc k.valᴴ, h, one_mul, trace_mul_comm, mul_assoc, mul_assoc, h, mul_one]
theorem fr_cont : Continuous (fr : (LowerLeftBlockIndex n j → 𝕜) → ℝ) := by unfold fr; fun_prop
theorem fr_cpt (R : ℝ) : IsCompact {X : LowerLeftBlockIndex n j → 𝕜 | fr X ≤ R} :=
  (isCompact_closedBall 0 (√R)).of_isClosed_subset (isClosed_le fr_cont continuous_const) fun X h => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun p => Real.le_sqrt_of_sq_le ((single_le_sum (f := fun p => ‖X p‖ ^ 2) (fun _ _ => by positivity)
      (mem_univ p)).trans h)
theorem map_cj_eq_self (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] {k : G 𝕜 n} (hk : k ∈ MaximalCompactInterLevi 𝕜 n j) : μ.map (cj k) = μ := by
  have inj : Function.Injective (cj (j := j) k) := fun X Y h => eq_of_nM_eq (by
    have := congrArg (nM j) h
    rw [nM_cj_eq_conj hk, nM_cj_eq_conj hk] at this
    exact (Units.mul_right_inj k).1 ((Units.mul_left_inj k⁻¹).1 this))
  have d : LinearMap.det (cj (j := j) k) ≠ 0 :=
    ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 inj)).map LinearMap.det |>.ne_zero
  have e := Measure.map_linearMap_addHaar_eq_smul_addHaar μ d
  have b := congrArg (fun m : Measure _ => m {X | fr X ≤ 1}) e
  simp only [Measure.smul_apply, smul_eq_mul] at b
  rw [Measure.map_apply (cj k).continuous_of_finiteDimensional.measurable (fr_cpt 1).measurableSet] at b
  simp only [Set.preimage_ofPred_eq, fr_cj_eq hk] at b
  have p : μ {X : LowerLeftBlockIndex n j → 𝕜 | fr X ≤ 1} ≠ 0 := fun z => (isOpen_lt fr_cont continuous_const (g := fun _ => (1 : ℝ))).measure_ne_zero μ
    ⟨0, by simp [fr]⟩ (measure_mono_null (fun X (h : fr X < 1) => show fr X ≤ 1 from h.le) z)
  rw [e, (ENNReal.mul_left_inj p (fr_cpt 1).measure_lt_top.ne).1 (b.symm.trans (one_mul _).symm), one_smul]
theorem continuous_nb : Continuous (nb (𝕜 := 𝕜) (n := n) j) := val_emb.continuous_iff.2 (by
  refine continuous_const.add (continuous_matrix fun a b => ?_)
  unfold nM; split_ifs <;> fun_prop)
theorem lowerUnipotent_zero₄ : nb j (0 : LowerLeftBlockIndex n j → 𝕜) = 1 := Units.ext (by
  show 1 + nM j 0 = 1
  rw [show nM j (0 : LowerLeftBlockIndex n j → 𝕜) = 0 by ext a b; simp [nM], add_zero])
def at' (𝕜 : Type) [RCLike 𝕜] (n j : ℕ) (t : ℝ) : G 𝕜 n :=
  if h : t = 0 then 1 else ⟨diagonal fun a => if a.val < j then (t : 𝕜) else 1,
    diagonal fun a => if a.val < j then (t : 𝕜)⁻¹ else 1,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a; split_ifs <;> simp [h],
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a; split_ifs <;> simp [h]⟩
theorem at_val {t : ℝ} (h : 0 < t) : (at' 𝕜 n j t).val = diagonal fun a => if a.val < j then (t : 𝕜) else 1 := by
  rw [at', dif_neg h.ne']
theorem at_tri {t : ℝ} (h : 0 < t) : (at' 𝕜 n j t).val.BlockTriangular id := by
  rw [at_val h]; exact blockTriangular_diagonal _
theorem at_K {t : ℝ} (h : 0 < t) {k : G 𝕜 n} (hk : k ∈ MaximalCompactInterLevi 𝕜 n j) : k * at' 𝕜 n j t = at' 𝕜 n j t * k := by
  ext a b
  simp only [Units.val_mul, at_val h, mul_diagonal, diagonal_mul]
  split_ifs with h1 h2 h2
  · ring
  · rw [hk.2 a b h1 (by omega)]; simp
  · rw [upperRight_eq_zero_of_mem_compactInterLevi hk a b h2 (by omega)]; simp
  · ring
theorem nb_mul_at_eq_at_mul_nb_smul {t : ℝ} (h : 0 < t) (X : LowerLeftBlockIndex n j → 𝕜) : nb j X * at' 𝕜 n j t = at' 𝕜 n j t * nb j (t • X) := by
  ext a b
  simp only [Units.val_mul, at_val h, mul_diagonal, diagonal_mul, nb, Matrix.add_apply, nM, one_apply]
  split_ifs <;> first | omega | simp [RCLike.real_smul_eq_coe_mul, mul_comm]
section av
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem integrable_of_continuous_compactSpace {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] {f : Y → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)
theorem continuous_integral_compact_subgroup {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (H : Subgroup (G 𝕜 n)) [CompactSpace H] {f : X → H → E} (h : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ k, f x k ∂hm H := by
  simpa using continuous_parametric_integral_of_continuous (μ := hm H) h isCompact_univ
theorem av {S H : Subgroup (G 𝕜 n)} [CompactSpace S] [CompactSpace H] (le : S ≤ H) {Φ : G 𝕜 n → E} (h : Continuous Φ) :
    ∫ k : H, Φ k ∂hm H = ∫ k : H, ∫ s : S, Φ (s.1 * k.1) ∂hm S ∂hm H := by
  rw [integral_integral_swap (integrable_of_continuous_compactSpace _ (by fun_prop))]
  have (s : S) : ∫ k : H, Φ (s.1 * k.1) ∂hm H = ∫ k : H, Φ k ∂hm H :=
    integral_mul_left_eq_self (fun k : H => Φ k) ⟨s.1, le s.2⟩
  simp [this]
end av
theorem dbH (hE : Ext 𝕜) {S H : Subgroup (G 𝕜 n)} [CompactSpace S] [CompactSpace H] (le : S ≤ H) {f v : G 𝕜 n → ℂ}
    (hf : Continuous f) (hv : Continuous v) {ν} {C : ℝ}
    (db : ∀ x y, ‖∫ s : S, f (s * x) * v (s * y) ∂hm _‖ ≤ C * ∫ s : S, ph ν (s.1 * x) * ph (-ν) (s.1 * y) ∂hm _) (x y) :
    ‖∫ s : H, f (s * x) * v (s * y) ∂hm _‖ ≤ |C| * ∫ s : H, ph ν (s.1 * x) * ph (-ν) (s.1 * y) ∂hm _ := by
  have := continuous_ph (n := n) hE
  rw [av le (Φ := fun g => f (g * x) * v (g * y)) (by fun_prop),
    av le (Φ := fun g => ph ν (g * x) * ph (-ν) (g * y)) (by fun_prop), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_of_continuous_compactSpace _ (continuous_integral_compact_subgroup S (by unfold Function.uncurry; fun_prop))).const_mul _) (.of_forall fun k => ?_)
  simp only [mul_assoc]
  exact (db _ _).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (integral_nonneg fun s => (mul_pos (sphericalFunction_pos _ _) (sphericalFunction_pos _ _)).le))
end LocalHarmonicAnalysis.Lr.L
end
end
section
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.L
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ}
def InDualPrincipalSeries (f v : G 𝕜 n → ℂ) : Prop := ∀ x y, EqD fun g => f (g * x) * v (g * y)
theorem inDualPrincipalSeries_of_borel_mul (f v : G 𝕜 n → ℂ) (h : ∀ b x y : G 𝕜 n, b.val.BlockTriangular id → f (b * x) * v (b * y) =
    (∏ a, (‖b.val a a‖ : ℂ) ^ (2 * (dk 𝕜 : ℂ) * rhoB n a)) * (f x * v y)) : InDualPrincipalSeries f v :=
  fun x y b g hb => by simp only [mul_assoc b]; exact h b _ _ hb
theorem qc_ne {χ : 𝕜 → ℂ} (h : IsQuasiCharacter₂ χ) {x} (hx : x ≠ 0) : χ x ≠ 0 := fun e => by
  have := h.mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, h.one, e] at this; simp at this
theorem inDualPrincipalSeries_of_eqv_inv {χ : Fin n → 𝕜 → ℂ} (q : ∀ a, IsQuasiCharacter₂ (χ a)) {f v} (hf : Eqv χ f) (hv : Eqv (fun a x => (χ a x)⁻¹) v) : InDualPrincipalSeries f v :=
  inDualPrincipalSeries_of_borel_mul f v fun b x y hb => by
    rw [hf b x hb, hv b y hb, mul_mul_mul_comm, cB, cB, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun a _ => ?_
    have := qc_ne (q a) (tri_ne hb a)
    rw [mul_mul_mul_comm, mul_inv_cancel₀ this, one_mul, ← Complex.cpow_add _ _ (by simpa using tri_ne hb a)]
    congr 1; ring
theorem rho_c (a : Fin n) : ((rhoB n a).re : ℂ) = rhoB n a := by rw [rho_re]; simp [rhoB]
theorem du_ph_ph_neg (hE : Ext 𝕜) (ν) : InDualPrincipalSeries (fun g : G 𝕜 n => (ph ν g : ℂ)) fun g => (ph (-ν) g : ℂ) :=
  inDualPrincipalSeries_of_borel_mul _ _ fun b x y hb => by
    rw [ph_blockTriangular_mul hE _ hb, ph_blockTriangular_mul hE _ hb]
    push_cast
    rw [mul_mul_mul_comm, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun a _ => ?_
    rw [← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.2 (tri_ne hb a)), Complex.ofReal_cpow (norm_nonneg _)]
    congr 1
    push_cast
    rw [rho_c, Pi.neg_apply]; push_cast; ring
def inn (f v : G 𝕜 n → ℂ) (X : LowerLeftBlockIndex n j → 𝕜) (y : G 𝕜 n) : ℂ := ∫ k : MaximalCompactInterLevi 𝕜 n j, f (k * nb j X) * v (k * y) ∂hm _
def CompactUnipotentIntegralFormula (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) (c : ℝ) : Prop := ∀ F : G 𝕜 n → ℂ, Continuous F → EqD F →
  ∫ k : MaximalCompactGL 𝕜 n, F k ∂hm _ = c * ∫ X, ∫ k : MaximalCompactInterLevi 𝕜 n j, F (k * nb j X) ∂hm _ ∂μ
theorem form {μ : Measure (LowerLeftBlockIndex n j → 𝕜)} {c} (hB : CompactUnipotentIntegralFormula μ c) {f v : G 𝕜 n → ℂ} (hf : Continuous f) (hv : Continuous v)
    (d : InDualPrincipalSeries f v) {t : ℝ} (ht : 0 < t) {N : ℂ} (hN : ∀ x, v (at' 𝕜 n j t * x) = N * v x) (m) :
    ∫ k : MaximalCompactGL 𝕜 n, f k * v (k * (at' 𝕜 n j t * m)) ∂hm _ = c * N * ∫ X, inn f v X (nb j (t • X) * m) ∂μ := by
  have := hB _ (by fun_prop) (d 1 (at' 𝕜 n j t * m))
  simp only [mul_one] at this
  rw [this, mul_assoc, ← integral_const_mul N]
  congr 2; funext X
  rw [inn, ← integral_const_mul]
  congr 1; funext k
  rw [mul_assoc k.1, ← mul_assoc (nb j X), nb_mul_at_eq_at_mul_nb_smul ht, ← mul_assoc k.1, ← mul_assoc k.1, at_K ht k.2, mul_assoc, mul_assoc, hN]
  ring
def gI (ε : ℝ) (X : LowerLeftBlockIndex n j → 𝕜) : ℝ := ∫ k : MaximalCompactInterLevi 𝕜 n j, ph (ej n j ε) (k.1 * nb j X) ∂hm _
theorem integrable_gI (hG : GK 𝕜) (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] {ε} (h : 0 < ε) : Integrable (gI ε) μ :=
  (hG n j μ inferInstance ε h).integral_prod_left
def LeviCompactIntegralBound (j : ℕ) (ν : Fin n → ℝ) (f v : G 𝕜 n → ℂ) (C : ℝ) : Prop := 0 ≤ C ∧ ∀ x y,
  ‖∫ s : MaximalCompactInterLevi 𝕜 n j, f (s * x) * v (s * y) ∂hm _‖ ≤ C * ∫ s : MaximalCompactInterLevi 𝕜 n j, ph ν (s.1 * x) * ph (-ν) (s.1 * y) ∂hm _
theorem db_ph_ph_neg_one (ν) : LeviCompactIntegralBound j ν (fun g : G 𝕜 n => (ph ν g : ℂ)) (fun g => (ph (-ν) g : ℂ)) 1 := ⟨zero_le_one, fun x y => by
  simp only [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.norm_real, one_mul, Real.norm_of_nonneg
    (integral_nonneg fun s => (mul_pos (sphericalFunction_pos _ _) (sphericalFunction_pos _ _)).le)]⟩
variable (hE : Ext 𝕜) (hM : Mon 𝕜)
include hE hM
theorem exists_norm_inn_le_rpow_mul_gI {ν : Fin n → ℝ} (hν : Antitone ν) {ε η : ℝ} (e1 : ε ≤ 1) (h0 : 0 ≤ η)
    (h : ∀ a b : Fin n, a.val < j → j ≤ b.val → ε ≤ ν a - ν b + η) {f v C} (db : LeviCompactIntegralBound j ν f v C) (m : G 𝕜 n) :
    ∃ D, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ X : LowerLeftBlockIndex n j → 𝕜,
      ‖inn f v X (nb j (t • X) * m)‖ ≤ D * t ^ (-(dk 𝕜 * n * n * η)) * gI ε X := by
  obtain ⟨D, D0, hD⟩ := exists_ph_mul_right_le hE (-ν) m
  have := continuous_ph (n := n) hE
  refine ⟨C * D, mul_nonneg db.1 D0, fun t t0 t1 X => (db.2 _ _).trans ?_⟩
  rw [mul_assoc, mul_assoc, gI, ← integral_const_mul (t ^ _), ← integral_const_mul D]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun k => ?_) db.1
  · exact integrable_of_continuous_compactSpace _ (by fun_prop)
  · exact integrable_of_continuous_compactSpace _ (by fun_prop)
  have a := hD (k.1 * nb j (t • X))
  have b := dom hM hν j e1 h0 h t0 t1 (cj k.1 X)
  simp only [← mul_assoc k.1]
  rw [mul_nb_eq_nb_cj_mul k.2, mul_nb_eq_nb_cj_mul k.2, map_smul] at *
  simp only [ph_mul_maximalCompact hE _ _ k.2.1] at *
  nlinarith [mul_le_mul_of_nonneg_left a (sphericalFunction_pos ν (nb j (cj k.1 X))).le, mul_le_mul_of_nonneg_left b D0]
omit hE hM in
theorem continuous_inn₂ {f v : G 𝕜 n → ℂ} (hf : Continuous f) (hv : Continuous v) :
    Continuous fun p : (LowerLeftBlockIndex n j → 𝕜) × G 𝕜 n => inn f v p.1 p.2 := by
  have := continuous_nb (𝕜 := 𝕜) (n := n) (j := j)
  have : LocallyCompactSpace (G 𝕜 n) := inferInstance
  exact continuous_integral_compact_subgroup _ (by unfold Function.uncurry; fun_prop)
omit hE hM in
theorem exists_gap_le_sub_of_brk {ν : Fin n → ℝ} (b : Brk ν j) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ a b : Fin n, a.val < j → j ≤ b.val → ε ≤ ν a - ν b + 0 := by
  have : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 ∧ ∀ a b : Fin n, a.val < j → j ≤ b.val → ε ≤ ν a - ν b + 0 := by
    refine Eventually.filter_mono nhdsWithin_le_nhds (.and (eventually_le_nhds one_pos) ?_)
    simp only [eventually_all]
    exact fun a c h1 h2 => eventually_le_nhds (by linarith [b.2 a c h1 h2])
  exact (eventually_mem_nhdsWithin.and this).exists
theorem lim (hG : GK 𝕜) (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] {ν : Fin n → ℝ} (hν : Antitone ν) (b : Brk ν j)
    {f v C} (hf : Continuous f) (hv : Continuous v) (db : LeviCompactIntegralBound j ν f v C) (m : G 𝕜 n) :
    Integrable (fun X => inn f v X m) μ ∧
      Tendsto (fun t : ℝ => ∫ X, inn f v X (nb j (t • X) * m) ∂μ) (𝓝[>] 0) (𝓝 (∫ X, inn f v X m ∂μ)) := by
  obtain ⟨ε, e0, e1, h⟩ := exists_gap_le_sub_of_brk b
  obtain ⟨D, -, hD⟩ := exists_norm_inn_le_rpow_mul_gI hE hM hν e1 le_rfl h db m
  have I := (integrable_gI hG μ e0).const_mul D
  have c := continuous_inn₂ (j := j) hf hv
  have nc := continuous_nb (𝕜 := 𝕜) (n := n) (j := j)
  have bd : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ X : LowerLeftBlockIndex n j → 𝕜, ‖inn f v X (nb j (t • X) * m)‖ ≤ D * gI ε X := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht X
    simpa using hD t ht.1 ht.2 X
  have tt (X : LowerLeftBlockIndex n j → 𝕜) : Tendsto (fun t : ℝ => inn f v X (nb j (t • X) * m)) (𝓝[>] 0) (𝓝 (inn f v X m)) := by
    have : Continuous fun t : ℝ => inn f v X (nb j (t • X) * m) :=
      c.comp (f := fun t : ℝ => (X, nb j (t • X) * m)) (by fun_prop)
    simpa [lowerUnipotent_zero₄] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨I.mono' (c.comp (f := fun X => (X, m)) (by fun_prop)).aestronglyMeasurable (.of_forall fun X =>
    le_of_tendsto (tt X).norm (bd.mono fun t h => h X)), tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun t => (c.comp (f := fun X => (X, nb j (t • X) * m)) (by fun_prop)).aestronglyMeasurable)
    (bd.mono fun t h => .of_forall h) I (.of_forall tt)⟩
def sj (j : ℕ) (ν : Fin n → ℝ) : ℝ := ∑ a : Fin n with a.val < j, ν a
omit hE hM in
theorem at_pow {t : ℝ} (ht : 0 < t) (c : Fin n → ℝ) : ∏ a, ‖(at' 𝕜 n j t).val a a‖ ^ c a = t ^ sj j c := by
  rw [sj, Real.rpow_sum_of_pos ht, prod_filter]
  refine prod_congr rfl fun a _ => ?_
  rw [at_val ht, diagonal_apply_eq]
  split_ifs <;> simp [abs_of_pos ht]
theorem upper (hG : GK 𝕜) {μ : Measure (LowerLeftBlockIndex n j → 𝕜)} [μ.IsAddHaarMeasure] {c} (hB : CompactUnipotentIntegralFormula μ c) {ν : Fin n → ℝ}
    (hν : Antitone ν) {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) : ∃ D, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫ k : MaximalCompactGL 𝕜 n, ph ν k.1 * ph (-ν) (k.1 * at' 𝕜 n j t) ∂hm _ ≤
        D * t ^ (dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν - n * n * ε)) := by
  obtain ⟨D, D0, hD⟩ := exists_norm_inn_le_rpow_mul_gI hE hM (j := j) hν e1 e0.le (fun a b h1 h2 => by
    linarith [hν (show a ≤ b from Fin.le_def.2 (by omega))]) (db_ph_ph_neg_one ν) 1
  have pc := continuous_ph (n := n) hE
  refine ⟨|c| * (D * ∫ X, gI ε X ∂μ), fun t t0 t1 => ?_⟩
  have := form hB (by fun_prop) (by fun_prop) (du_ph_ph_neg hE ν) t0 (N := (t ^ sj j fun a => dk 𝕜 * ((-ν) a + (rhoB n a).re) : ℝ))
    (fun x => by rw [ph_blockTriangular_mul hE _ (at_tri t0), at_pow t0, Complex.ofReal_mul]) 1
  simp only [← Complex.ofReal_mul] at this
  rw [integral_complex_ofReal, mul_one] at this
  have b := norm_integral_le_of_norm_le ((integrable_gI hG μ e0).const_mul _) (.of_forall (hD t t0 t1))
  rw [integral_const_mul] at b
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, this, norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)) (abs_nonneg _)
  rw [show dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν - n * n * ε) =
    (sj j fun a => dk 𝕜 * ((-ν) a + (rhoB n a).re)) + -(dk 𝕜 * n * n * ε) by
      simp only [sj, ← mul_sum, sum_add_distrib, Pi.neg_apply, sum_neg_distrib]; ring, Real.rpow_add t0]
  ring
end LocalHarmonicAnalysis.Lr.L
end
end
section
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.L
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
theorem laplace {X : Type} [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] {l : X → ℂ} (hl : Continuous l) (il : Integrable l μ) (l0 : 0 < (l 0).re) {q : X → ℝ}
    (hq : Continuous q) (q1 : q 0 = 1) (q0 : ∀ x, 0 ≤ q x) (q2 : ∀ x, q x ≤ (1 + ‖x‖ ^ 2)⁻¹) :
    ∃ N : ℕ, ∫ x, (q x : ℂ) ^ N * l x ∂μ ≠ 0 := by
  set c := (l 0).re / 2
  have c0 : 0 < c := half_pos l0
  obtain ⟨δ, d0, hδ⟩ := Metric.isOpen_iff.1 (isOpen_lt (continuous_const (y := c)) (Complex.continuous_re.comp hl)) 0
    (half_lt_self l0)
  set r := (1 + δ ^ 2)⁻¹
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := inv_lt_one_of_one_lt₀ (by nlinarith [sq_pos_of_pos d0])
  set s := (1 + r) / 2
  have s0 : r < s := by simp only [s]; linarith
  let U := Metric.ball (0 : X) δ ∩ {x | s < q x}
  have Uo : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const hq)
  have Uf : μ U ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have Up : 0 < μ.real U := ENNReal.toReal_pos (Uo.measure_ne_zero μ
    ⟨0, Metric.mem_ball_self d0, show s < q 0 by rw [q1]; simp only [s]; linarith⟩) Uf
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos r0 (r0.trans s0)).le
    ((div_lt_one (r0.trans s0)).2 s0)).mul_const (∫ x, ‖l x‖ ∂μ)).eventually
      (gt_mem_nhds (a := c * μ.real U) (by rw [zero_mul]; positivity))).exists
  have ql : ∀ x, q x ≤ 1 := fun x => (q2 x).trans (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖]))
  have I : Integrable (fun x => (q x : ℂ) ^ N * l x) μ := il.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun x => by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (q0 x)]; exact pow_le_one₀ (q0 x) (ql x))
  refine ⟨N, fun e => ?_⟩
  have i1 : Integrable (U.indicator fun _ => c * s ^ N) μ := (integrable_indicator_iff Uo.measurableSet).2 (integrableOn_const Uf)
  have := integral_mono (i1.sub (il.norm.const_mul (r ^ N))) I.re fun x => by
    simp only [Pi.sub_apply, RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have p : 0 ≤ r ^ N * ‖l x‖ := by positivity
    have p2 := pow_nonneg (q0 x) N
    by_cases h : x ∈ U
    · rw [Set.indicator_of_mem h]
      have a : s ^ N ≤ q x ^ N := pow_le_pow_left₀ (r0.trans s0).le h.2.le N
      have b : c < (l x).re := hδ h.1
      nlinarith [mul_le_mul a b.le c0.le p2]
    rw [Set.indicator_of_notMem h]
    by_cases h' : x ∈ Metric.ball (0 : X) δ
    · have b : c < (l x).re := hδ h'
      nlinarith [mul_nonneg p2 (c0.trans b).le]
    · have a : q x ^ N ≤ r ^ N := pow_le_pow_left₀ (q0 x) ((q2 x).trans (inv_anti₀ (by positivity) (by
        have : δ ≤ ‖x‖ := by simpa using h'
        nlinarith))) N
      have b := (abs_le.1 (Complex.abs_re_le_norm (l x))).1
      nlinarith [mul_le_mul_of_nonneg_left b p2, mul_le_mul_of_nonneg_right a (norm_nonneg (l x))]
  rw [integral_re I, e] at this
  simp only [Pi.sub_apply] at this
  rw [integral_sub i1 (il.norm.const_mul _), integral_indicator_const _ Uo.measurableSet, integral_const_mul] at this
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos (r0.trans s0) N)] at hN
  simp at this
  nlinarith
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ}
theorem exJ (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] {f v : G 𝕜 n → ℂ} (hf : Continuous f) (hv : Continuous v)
    (fd : IsRightTranslationFinite (MaximalCompactGL 𝕜 n : Set _) f) (I : ∀ m, Integrable (fun X => inn f v X m) μ) :
    ∃ J : G 𝕜 n → ℂ, Continuous J ∧ ∀ m, ∫ X, inn f v X m ∂μ = ∫ k : MaximalCompactInterLevi 𝕜 n j, J k * v (k * m) ∂hm _ := by
  classical
  unfold IsRightTranslationFinite at fd
  obtain ⟨s, s1, s2⟩ := interp (Submodule.span ℂ ((fun k => rt k f) '' (MaximalCompactGL 𝕜 n : Set _)))
  have nc := continuous_nb (𝕜 := 𝕜) (n := n) (j := j)
  have sc : ∀ t ∈ s, Continuous t.2 := fun t ht => by
    refine Submodule.span_induction (p := fun w _ => Continuous w) ?_ continuous_const (fun _ _ _ _ a b => a.add b)
      (fun c _ _ a => a.const_smul c) (s1 t ht)
    rintro _ ⟨k, -, rfl⟩
    exact hf.comp (continuous_id.mul continuous_const)
  have ex : ∀ k ∈ MaximalCompactGL 𝕜 n, ∀ g, f (g * k) = ∑ t ∈ s, f (t.1 * k) * t.2 g := fun k hk g => by
    have := congrFun (s2 _ (rightTranslate_mem_span_translates f hk)) g
    rw [Finset.sum_apply] at this
    exact this
  let Θ : s → G 𝕜 n → ℂ := fun t m => ∫ k : MaximalCompactInterLevi 𝕜 n j, f (t.1.1 * k) * v (k * m) ∂hm _
  have th : ∀ (c : s → ℂ) m, (∑ t, c t • Θ t) m = ∫ k : MaximalCompactInterLevi 𝕜 n j, (∑ t : s, c t * f (t.1.1 * k)) * v (k * m) ∂hm _ :=
    fun c m => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Θ, ← integral_const_mul, sum_mul, mul_assoc]
      exact (integral_finsetSum _ fun t _ => integrable_of_continuous_compactSpace _ (by fun_prop)).symm
  let V := Submodule.span ℂ (Set.range Θ)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  let B : ℕ → Set (LowerLeftBlockIndex n j → 𝕜) := fun R => {X | fr X ≤ R}
  have Bm : ∀ R, MeasurableSet (B R) := fun R => (fr_cpt R).measurableSet
  have mem : ∀ R, (fun m => ∫ X in B R, inn f v X m ∂μ) ∈ V := fun R => by
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun t => ∫ X in B R, t.1.2 (nb j X) ∂μ, funext fun m => ?_⟩
    have : IsFiniteMeasure (μ.restrict (B R)) := ⟨by simpa using (fr_cpt R).measure_lt_top⟩
    rw [th]
    unfold inn
    rw [integral_integral_swap]
    · congr 1; funext k
      rw [integral_mul_const]
      congr 1
      have mp : MeasurePreserving (cj k.1) (μ.restrict (B R)) (μ.restrict (B R)) := by
        have := (MeasurePreserving.mk (cj (j := j) k.1).continuous_of_finiteDimensional.measurable
          (map_cj_eq_self μ k.2)).restrict_preimage (Bm R)
        rwa [show cj k.1 ⁻¹' B R = B R by ext X; simp [B, fr_cj_eq k.2]] at this
      simp only [mul_nb_eq_nb_cj_mul k.2]
      rw [← integral_map (f := fun X => f (nb j X * k)) mp.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)), mp.map_eq]
      simp only [ex k k.2.1 (nb j _)]
      rw [integral_finsetSum (f := fun (t : G 𝕜 n × (G 𝕜 n → ℂ)) y => f (t.1 * k) * t.2 (nb j y)) _ fun t ht =>
        ((continuous_const.mul ((sc t ht).comp nc)).continuousOn.integrableOn_compact (fr_cpt R)), ← Finset.sum_coe_sort s]
      exact sum_congr rfl fun t _ => by rw [integral_const_mul, mul_comm]
    · rw [← Measure.restrict_univ (μ := hm _), Measure.prod_restrict]
      exact ContinuousOn.integrableOn_compact ((fr_cpt R).prod isCompact_univ)
        (Continuous.continuousOn (by unfold Function.uncurry; fun_prop))
  have lim : Tendsto (fun R m => ∫ X in B R, inn f v X m ∂μ) atTop (𝓝 fun m => ∫ X, inn f v X m ∂μ) :=
    tendsto_pi_nhds.2 fun m => by
      have u : ⋃ R, B R = Set.univ := Set.eq_univ_of_forall fun X => Set.mem_iUnion.2 (exists_nat_ge (fr X))
      have := tendsto_setIntegral_of_monotone (μ := μ) (f := fun X => inn f v X m) Bm
        (fun a b h X (hX : fr X ≤ a) => show fr X ≤ b from hX.trans (by exact_mod_cast h)) (I m).integrableOn
      rwa [u, Measure.restrict_univ] at this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (V.closed_of_finiteDimensional.mem_of_tendsto lim (.of_forall mem))
  exact ⟨fun k => ∑ t : s, c t * f (t.1.1 * k), by fun_prop, fun m => (congrFun hc m).symm.trans (th c m)⟩
end LocalHarmonicAnalysis.Lr.L
end
end
section
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.L
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {j l : ℕ}
def bm (A : Matrix (Fin j) (Fin j) 𝕜) (D : Matrix (Fin l) (Fin l) 𝕜) : Matrix (Fin (j + l)) (Fin (j + l)) 𝕜 :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 D)
theorem blockDiagMatrix_mul₂ (A A' : Matrix (Fin j) (Fin j) 𝕜) (D D' : Matrix (Fin l) (Fin l) 𝕜) :
    bm A D * bm A' D' = bm (A * A') (D * D') := by
  simp [bm, submatrix_mul_equiv, fromBlocks_multiply]
theorem blockDiagMatrix_one : bm (1 : Matrix (Fin j) (Fin j) 𝕜) (1 : Matrix (Fin l) (Fin l) 𝕜) = 1 := by simp [bm]
theorem conjTranspose_bm (A : Matrix (Fin j) (Fin j) 𝕜) (D : Matrix (Fin l) (Fin l) 𝕜) : (bm A D)ᴴ = bm Aᴴ Dᴴ := by
  simp [bm, fromBlocks_conjTranspose]
theorem left_eq_of_bm_eq {A A' : Matrix (Fin j) (Fin j) 𝕜} {D D' : Matrix (Fin l) (Fin l) 𝕜} (h : bm A D = bm A' D') : A = A' :=
  (fromBlocks_inj.1 ((reindex _ _).injective h)).1
def emb (l : ℕ) : G 𝕜 j →* G 𝕜 (j + l) where
  toFun g := ⟨bm g.val 1, bm (g⁻¹).val 1, by rw [blockDiagMatrix_mul₂]; simp [blockDiagMatrix_one], by rw [blockDiagMatrix_mul₂]; simp [blockDiagMatrix_one]⟩
  map_one' := Units.ext blockDiagMatrix_one
  map_mul' a b := Units.ext (by show bm _ _ = bm _ _ * bm _ _; simp [blockDiagMatrix_mul₂])
theorem emb_cont : Continuous (emb (𝕜 := 𝕜) (j := j) l) := val_emb.continuous_iff.2 (by
  show Continuous fun g : G 𝕜 j => bm g.val (1 : Matrix (Fin l) (Fin l) 𝕜)
  unfold bm
  exact (Units.continuous_val.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_reindex _ _)
def tl (k : G 𝕜 (j + l)) : Matrix (Fin j) (Fin j) 𝕜 := k.val.submatrix (Fin.castAdd l) (Fin.castAdd l)
def br (k : G 𝕜 (j + l)) : Matrix (Fin l) (Fin l) 𝕜 := k.val.submatrix (Fin.natAdd j) (Fin.natAdd j)
theorem val_eq_bm_of_mem_KM {k : G 𝕜 (j + l)} (hk : k ∈ MaximalCompactInterLevi 𝕜 (j + l) j) : k.val = bm (tl k) (br k) := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  rcases a with a | a <;> rcases b with b | b <;> simp [bm, tl, br]
  · exact upperRight_eq_zero_of_mem_compactInterLevi hk _ _ (by simp) (by simp)
  · exact hk.2 _ _ (by simp) (by simp)
theorem tl_conjTranspose_mul_self {k : G 𝕜 (j + l)} (hk : k ∈ MaximalCompactInterLevi 𝕜 (j + l) j) : (tl k)ᴴ * tl k = 1 := by
  have := mem_unitaryMaximalCompact.1 hk.1
  rw [val_eq_bm_of_mem_KM hk, conjTranspose_bm, blockDiagMatrix_mul₂, ← blockDiagMatrix_one] at this
  exact left_eq_of_bm_eq this
def kap (k : MaximalCompactInterLevi 𝕜 (j + l) j) : G 𝕜 j := ⟨tl k.1, (tl k.1)ᴴ, mul_eq_one_comm.1 (tl_conjTranspose_mul_self k.2), tl_conjTranspose_mul_self k.2⟩
theorem kap_cont : Continuous (kap (𝕜 := 𝕜) (j := j) (l := l)) := val_emb.continuous_iff.2 (by
  show Continuous fun k : MaximalCompactInterLevi 𝕜 (j + l) j => tl k.1
  unfold tl; fun_prop)
theorem kap_eq (k : MaximalCompactInterLevi 𝕜 (j + l) j) (g : G 𝕜 j) :
    emb l (kap k * g) * ((emb l (kap k))⁻¹ * k.1) = k.1 * emb l g := by
  rw [← map_inv]
  refine Units.ext ?_
  show bm (tl k.1 * g.val) 1 * (bm (tl k.1)ᴴ 1 * k.1.val) = k.1.val * bm g.val 1
  rw [val_eq_bm_of_mem_KM k.2]
  simp only [blockDiagMatrix_mul₂]
  rw [show tl k.1 = tl k.1 from rfl]
  simp [tl_conjTranspose_mul_self k.2]
theorem emb_tri {b : G 𝕜 j} (hb : b.val.BlockTriangular id) : (emb l b).val.BlockTriangular id := by
  intro a c h
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
  show bm _ _ _ _ = 0
  rcases a with a | a <;> rcases c with c | c <;> simp [bm]
  · exact hb (show c.val < a.val from h)
  · exact one_apply_ne (by rintro rfl; exact lt_irrefl _ h)
theorem nus_mul_cB_emb {χ : Fin (j + l) → 𝕜 → ℂ} (h1 : ∀ a, χ a 1 = 1) {b : G 𝕜 j} (hb : b.val.BlockTriangular id) :
    nuCpow (-(l / 2 : ℂ)) b * cB χ (emb l b) = cB (fun a => χ (Fin.castAdd l a)) b := by
  have e1 : ∀ a, (emb l b).val (Fin.castAdd l a) (Fin.castAdd l a) = b.val a a := fun a => by
    show bm _ _ _ _ = _; simp [bm]
  have e2 : ∀ a, (emb l b).val (Fin.natAdd j a) (Fin.natAdd j a) = 1 := fun a => by
    show bm _ _ _ _ = _; simp [bm]
  have p := fun a => norm_pos_iff.2 (tri_ne hb a)
  have : nuCpow (-(l / 2 : ℂ)) b = ∏ a, (‖b.val a a‖ : ℂ) ^ (dk 𝕜 * -(l / 2 : ℂ)) := by
    simp only [nuCpow, MonoidHom.coe_mk, OneHom.coe_mk, ofReal_cpow_eq_exp_log (nu_pos b), ofReal_cpow_eq_exp_log (p _), ← Complex.exp_sum]
    rw [nu, Real.log_pow, tri_det hb, norm_prod, Real.log_prod fun a _ => (p a).ne', ← sum_mul]
    push_cast; ring_nf
  rw [this, cB, cB, Fin.prod_univ_add]
  simp only [e1, e2, h1, norm_one, Complex.ofReal_one, Complex.one_cpow, mul_one, prod_const_one, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [mul_left_comm, ← Complex.cpow_add _ _ (by simpa using tri_ne hb a)]
  congr 2
  simp [rhoB]; ring
theorem coef_of {χ : Fin (j + l) → 𝕜 → ℂ} (h1 : ∀ a, χ a 1 = 1) {v J : G 𝕜 (j + l) → ℂ} (hv : Continuous v)
    (hJ : Continuous J) (e : Eqv χ v) : Coef (fun a => χ (Fin.castAdd l a))
      fun g => nuCpow (-(l / 2 : ℂ)) g * ∫ k : MaximalCompactInterLevi 𝕜 (j + l) j, J k * v (k * emb l g) ∂hm _ := by
  have := kap_cont (𝕜 := 𝕜) (j := j) (l := l)
  have := emb_cont (𝕜 := 𝕜) (j := j) (l := l)
  have := continuous_of_smoothG₄ (smoothG_nuCpow (𝕜 := 𝕜) (n := j) (-(l / 2 : ℂ)))
  have kk : ∀ y : MaximalCompactInterLevi 𝕜 (j + l) j, kap y ∈ MaximalCompactGL 𝕜 j := fun y => mem_unitaryMaximalCompact.2 (tl_conjTranspose_mul_self y.2)
  refine ⟨MaximalCompactInterLevi 𝕜 (j + l) j, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hm _, kap,
    fun k g => nuCpow (-(l / 2 : ℂ)) g * (J k * v (emb l g * ((emb l (kap k))⁻¹ * k.1))), inferInstance, kap_cont, kk,
    by unfold Function.uncurry; fun_prop, fun y b g hb => ?_, fun g => ?_⟩
  · simp only [map_mul, mul_assoc (emb l b)]
    rw [e _ _ (emb_tri hb), ← nus_mul_cB_emb h1 hb]; ring
  · simp only [kap_eq, ← integral_const_mul]
    simp only [map_mul, detNormPow_eq_one_of_mem_maximalCompact _ (kk _), one_mul]
end LocalHarmonicAnalysis.Lr.L
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.L
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ χ' : Fin n → 𝕜 → ℂ} {ν ν' : Fin n → ℝ}
  {P P' : Submodule ℂ (G 𝕜 n → ℂ)} {S S' : Subgroup (G 𝕜 n)}
theorem qc_inv {χ : 𝕜 → ℂ} (h : IsQuasiCharacter₂ χ) : IsQuasiCharacter₂ fun x => (χ x)⁻¹ :=
  ⟨by simp [h.one], fun x y a b => by rw [h.mul x y a b, mul_inv], h.sm.inv fun x hx => qc_ne h hx,
    fun x a => by rw [norm_inv, h.un x a, inv_one]⟩
theorem fc (A : Adm χ ν P S) {f} (h : f ∈ P) : Continuous f := continuous_of_smoothG₄ (A.le h).1
theorem fe (A : Adm χ ν P S) {f} (h : f ∈ P) : Eqv χ f := (A.le h).2.2
theorem tri_K {t : G 𝕜 n} (hk : t ∈ MaximalCompactGL 𝕜 n) (ht : t.val.BlockTriangular id) (a) : ‖t.val a a‖ = 1 := by
  have h := (tri_inv ht).2 a
  rw [inv_val hk, conjTranspose_apply] at h
  have := congrArg norm h
  rw [norm_star, norm_inv] at this
  have p := norm_pos_iff.2 (tri_ne ht a)
  field_simp at this
  nlinarith
structure ExtendsConj (χ : Fin n → 𝕜 → ℂ) (f₀ v : G 𝕜 n → ℂ) : Prop where
  c : Continuous v
  e : Eqv (fun a x => (χ a x)⁻¹) v
  k : ∀ k ∈ MaximalCompactGL 𝕜 n, v k = conj (f₀ k)
theorem ex_v (hE : Ext 𝕜) (A : Adm χ ν P S) {f₀} (h : f₀ ∈ P) : ∃ v, ExtendsConj χ f₀ v := by
  obtain ⟨v, a, b, c, -⟩ := (hE n).2.2 (fun a x => (χ a x)⁻¹) (fun g => conj (f₀ g)) (fun a => qc_inv (A.qc a))
    fun t ht tt k hk => by
      rw [fe A h t k tt, map_mul, cB, map_prod]
      congr 1
      refine prod_congr rfl fun a _ => ?_
      rw [tri_K ht tt, Complex.inv_def, Complex.normSq_eq_norm_sq, (A.qc a).un _ (tri_K ht tt a)]; simp
  exact ⟨v, c (Complex.continuous_conj.comp (fc A h)), a, b⟩
theorem coefficient_inv_eq_integral_compact (hI : Inv 𝕜) (A : Adm χ ν P S) {f₀ v f} (x : ExtendsConj χ f₀ v) (h : f ∈ P) (g) :
    pr f₀ f g⁻¹ = ∫ k : MaximalCompactGL 𝕜 n, f k * v (k * g) ∂hm _ := by
  have := fc A h; have := x.c
  have := hI n _ (by fun_prop) (inDualPrincipalSeries_of_eqv_inv A.qc (fe A h) x.e g⁻¹ 1) g
  simp only [mul_inv_cancel_right, mul_one] at this
  rw [this, pr]
  congr 1; funext k; rw [x.k k k.2, mul_comm]
theorem exists_dominating_bound (hE : Ext 𝕜) (A : Adm χ ν P S) (b : Brk ν j) {f₀ v f} (h0 : f₀ ∈ P) (x : ExtendsConj χ f₀ v) (h : f ∈ P) :
    ∃ C, LeviCompactIntegralBound j ν f v C := by
  have := A.sc
  obtain ⟨C, hC⟩ := A.db f h f₀ h0 v x.c x.e x.k
  exact ⟨|C|, abs_nonneg _, dbH hE (H := MaximalCompactInterLevi 𝕜 n j) (fun s hs => ⟨A.sK hs, A.sP j b s hs⟩) (fc A h) x.c hC⟩
theorem nrm (A : Adm χ ν P S) (b : Brk ν j) {t : ℝ} (ht : 0 < t) : ‖cB (fun a x => (χ a x)⁻¹) (at' 𝕜 n j t)‖ =
    t ^ (dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν)) := by
  have e : ∏ a, χ a ((at' 𝕜 n j t).val a a) = ∏ a : Fin n with a.val < j, χ a (t : 𝕜) := by
    rw [prod_filter]
    exact prod_congr rfl fun a _ => by rw [at_val ht, diagonal_apply_eq]; split_ifs <;> simp [(A.qc a).one]
  rw [cB, prod_mul_distrib, prod_inv_distrib, e, norm_mul, norm_inv, A.cen j b t ht, norm_prod,
    prod_congr rfl fun a _ => Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (tri_ne (at_tri ht) a)) _, at_pow ht,
    ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
  congr 1
  simp [sj, ← mul_sum]; ring
variable (hE : Ext 𝕜) (hM : Mon 𝕜) (hG : GK 𝕜) (hP : Psi 𝕜) (hI : Inv 𝕜)
include hE hM hG hP in
theorem exists_intertwining_integral_ne_zero (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] (A : Adm χ ν P S) (b : Brk ν j) {f₀ v} (h0 : f₀ ∈ P)
    (x : ExtendsConj χ f₀ v) (h1 : f₀ 1 ≠ 0) : ∃ f ∈ P, ∫ X, inn f v X 1 ∂μ ≠ 0 := by
  obtain ⟨ψ, p1, p2, p3⟩ := hP n j
  obtain ⟨C, db⟩ := exists_dominating_bound hE A b h0 x h0
  have c0 := fc A h0
  obtain ⟨N, hN⟩ := laplace μ (l := fun X => inn f₀ v X 1) ((continuous_inn₂ c0 x.c).comp (f := fun X => (X, 1)) (by fun_prop))
    (lim hE hM hG μ A.anti b c0 x.c db 1).1 (by
      have : inn f₀ v (0 : LowerLeftBlockIndex n j → 𝕜) 1 = ((∫ k : MaximalCompactInterLevi 𝕜 n j, ‖f₀ k‖ ^ 2 ∂hm _ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal, inn]
        congr 1; funext k
        rw [lowerUnipotent_zero₄, mul_one, x.k k k.2.1, Complex.mul_conj']; simp
      rw [this, Complex.ofReal_re]
      exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (.of_compactSpace _)
        (fun _ => by positivity) (by simpa using h1))
    (q := fun X => (RowExteriorNorm j (nb j X) ^ 2)⁻¹) ((((continuous_rowExteriorNorm hE j).comp continuous_nb).pow 2).inv₀ fun X => (pow_pos (rowExteriorNorm_pos _ _) 2).ne')
    (by simp [lowerUnipotent_zero₄, RowExteriorNorm, iwasawaDiag_one hE]) (fun _ => by positivity)
    fun X => inv_anti₀ (by positivity) (hM n j 0 X 1 zero_le_one le_rfl).2.2.2.2
  refine ⟨ψ ^ N * f₀, ?_, fun e => hN (e ▸ ?_)⟩
  · clear hN
    induction N with
    | zero => simpa using h0
    | succ N ih => rw [pow_succ', mul_assoc]; exact A.mul j b ψ p1 p2 _ ih
  · congr 1; funext X
    rw [inn, inn, ← integral_const_mul]
    congr 1; funext k
    rw [Pi.mul_apply, Pi.pow_apply, p2 _ _ k.2.2, p3, mul_assoc]
include hE hM hG hP hI in
theorem side (hB : Big 𝕜) (A : Adm χ ν P S) (A' : Adm χ' ν' P' S') {f₀ f₀'} (h0 : f₀ ∈ P) (h0' : f₀' ∈ P') (h1 : f₀ ≠ 0)
    (lk : ∀ f ∈ P, ∃ f' ∈ P', pr f₀ f = pr f₀' f') (b : Brk ν j) : sj j ν ≤ sj j ν' ∧ (ν = ν' → ∃ v v' J J' : G 𝕜 n → ℂ,
      Continuous v ∧ Continuous v' ∧ Continuous J ∧ Continuous J' ∧ Eqv (fun a x => (χ a x)⁻¹) v ∧
      Eqv (fun a x => (χ' a x)⁻¹) v' ∧ ∫ k : MaximalCompactInterLevi 𝕜 n j, J k * v (k * 1) ∂hm _ ≠ 0 ∧
      ∀ m, ∫ k : MaximalCompactInterLevi 𝕜 n j, J k * v (k * m) ∂hm _ = ∫ k : MaximalCompactInterLevi 𝕜 n j, J' k * v' (k * m) ∂hm _) := by
  obtain ⟨k0, hk, h2⟩ : ∃ k ∈ MaximalCompactGL 𝕜 n, f₀ k ≠ 0 := by
    by_contra! z
    refine h1 (funext fun g => ?_)
    obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    rw [fe A h0 b k hb, z k hk, mul_zero]; rfl
  have tr : ∀ a f : G 𝕜 n → ℂ, pr (rt k0 a) f = fun g => pr a f (k0⁻¹ * g) := fun a f => funext fun g => by
    have := integral_mul_right_eq_self (μ := hm (MaximalCompactGL 𝕜 n)) (fun k => conj (a k) * f (k * (k0⁻¹ * g))) ⟨k0, hk⟩
    simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left] at this
    exact this
  have g0 := (A.gk _ h0).2.2.1 k0 hk
  have g0' := (A'.gk _ h0').2.2.1 k0 hk
  let μ : Measure (LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  obtain ⟨c, c0, hc⟩ := hB n j μ inferInstance
  have hc : CompactUnipotentIntegralFormula μ c := fun F a b => (hc F a b).2
  obtain ⟨v, x⟩ := ex_v hE A g0
  obtain ⟨v', x'⟩ := ex_v hE A' g0'
  obtain ⟨f, hf, nz⟩ := exists_intertwining_integral_ne_zero hE hM hG hP μ A b g0 x (by simpa [rt] using h2)
  obtain ⟨f', hf', e⟩ := lk f hf
  have E : ∀ g, ∫ k : MaximalCompactGL 𝕜 n, f k * v (k * g) ∂hm _ = ∫ k : MaximalCompactGL 𝕜 n, f' k * v' (k * g) ∂hm _ := fun g => by
    rw [← coefficient_inv_eq_integral_compact hI A x hf, ← coefficient_inv_eq_integral_compact hI A' x' hf', tr, tr, e]
  obtain ⟨C, db⟩ := exists_dominating_bound hE A b g0 x hf
  have L := lim hE hM hG μ A.anti b (fc A hf) x.c db
  have F := fun t (ht : 0 < t) => form hc (fc A hf) x.c (inDualPrincipalSeries_of_eqv_inv A.qc (fe A hf) x.e) ht fun y => x.e _ y (at_tri ht)
  refine ⟨?_, ?_⟩
  · by_contra! lt
    have := A'.sc
    obtain ⟨C', hC⟩ := A'.db f' hf' _ g0' v' x'.c x'.e x'.k
    have hC := dbH hE A'.sK (fc A' hf') x'.c hC 1
    obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ n * n * ε < sj j ν - sj j ν' := by
      have : ∀ᶠ ε : ℝ in 𝓝 0, n * n * ε < sj j ν - sj j ν' :=
        Continuous.continuousAt (by fun_prop) |>.eventually_lt continuousAt_const (by simpa using lt)
      exact (eventually_mem_nhdsWithin.and (((eventually_le_nhds one_pos).and this).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
    obtain ⟨D, hD⟩ := upper hE hM hG hc A'.anti e0 e1
    set δ := dk 𝕜 * (sj j ν - sj j ν' - n * n * ε)
    have d0 : 0 < δ := mul_pos (by exact_mod_cast realDegree_pos₁₁) (by linarith)
    have t0 : Tendsto (fun t : ℝ => |C'| * D * t ^ δ) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow d0.ne'] using (((Real.continuousAt_rpow_const 0 δ (.inr d0.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul (|C'| * D))
    refine absurd (le_of_tendsto_of_tendsto ((L 1).2.norm.const_mul c) t0 ?_) (not_le.2 (mul_pos c0 (norm_pos_iff.2 nz)))
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    have a := (hC (at' 𝕜 n j t)).trans (mul_le_mul_of_nonneg_left (by simpa using hD t ht.1 ht.2) (abs_nonneg _))
    simp only [mul_one] at a
    rw [← E, ← mul_one (at' 𝕜 n j t), F t ht.1, norm_mul, norm_mul, nrm A b ht.1, Complex.norm_real,
      Real.norm_of_nonneg c0.le, show dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν' - n * n * ε) =
        δ + dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν) by simp only [δ]; ring, Real.rpow_add ht.1] at a
    refine le_of_mul_le_mul_right (a := t ^ (dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν))) ?_
      (Real.rpow_pos_of_pos ht.1 _)
    linarith
  rintro rfl
  obtain ⟨C', db'⟩ := exists_dominating_bound hE A' b g0' x' hf'
  have L' := lim hE hM hG μ A'.anti b (fc A' hf') x'.c db'
  have F' := fun t (ht : 0 < t) => form hc (fc A' hf') x'.c (inDualPrincipalSeries_of_eqv_inv A'.qc (fe A' hf') x'.e) ht fun y => x'.e _ y (at_tri ht)
  obtain ⟨J, cJ, hJ⟩ := exJ μ (fc A hf) x.c (A.le hf).2.1 fun m => (L m).1
  obtain ⟨J', cJ', hJ'⟩ := exJ μ (fc A' hf') x'.c (A'.le hf').2.1 fun m => (L' m).1
  have c1 : (c : ℂ) ≠ 0 := by simpa using c0.ne'
  have R : ∀ t, 0 < t → ∀ m, cB (fun a x => (χ a x)⁻¹) (at' 𝕜 n j t) * ∫ X, inn f v X (nb j (t • X) * m) ∂μ =
      cB (fun a x => (χ' a x)⁻¹) (at' 𝕜 n j t) * ∫ X, inn f' v' X (nb j (t • X) * m) ∂μ := fun t ht m =>
    mul_left_cancel₀ c1 (by rw [← mul_assoc, ← mul_assoc, ← F t ht, ← F' t ht, E])
  have nz' : ∫ X, inn f' v' X 1 ∂μ ≠ 0 := fun z => nz (norm_eq_zero.1 ((tendsto_nhds_unique_of_eventuallyEq (L 1).2.norm
    (L' 1).2.norm (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := congrArg norm (R t ht 1)
      rw [norm_mul, norm_mul, nrm A b ht, nrm A' b ht] at this
      exact mul_left_cancel₀ (Real.rpow_pos_of_pos ht _).ne' this)).trans (by rw [z, norm_zero])))
  have Q : ∀ m, (∫ X, inn f v X m ∂μ) * ∫ X, inn f' v' X 1 ∂μ = (∫ X, inn f v X 1 ∂μ) * ∫ X, inn f' v' X m ∂μ := fun m =>
    tendsto_nhds_unique_of_eventuallyEq ((L m).2.mul (L' 1).2) ((L 1).2.mul (L' m).2) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have n0 : cB (fun a x => (χ a x)⁻¹) (at' 𝕜 n j t) ≠ 0 := norm_pos_iff.1 (by
        rw [nrm A b ht]; exact Real.rpow_pos_of_pos ht _)
      refine mul_left_cancel₀ n0 ?_
      rw [← mul_assoc, R t ht, ← mul_assoc, R t ht]; ring)
  refine ⟨v, v', J, fun k => (∫ X, inn f v X 1 ∂μ) / (∫ X, inn f' v' X 1 ∂μ) * J' k, x.c, x'.c, cJ, by fun_prop, x.e, x'.e,
    hJ 1 ▸ nz, fun m => ?_⟩
  simp only [mul_assoc]
  rw [integral_const_mul, ← hJ, ← hJ', div_mul_eq_mul_div, ← Q, mul_div_cancel_right₀ _ nz']
theorem le_of_antitone_of_sj_le (a : Antitone ν) (a' : Antitone ν') (h : ∀ j, Brk ν j → sj j ν ≤ sj j ν') (i : Fin n)
    (e : ∀ c < i, ν c = ν' c) : ν i ≤ ν' i := by
  classical
  by_contra! lt
  let j := (univ.filter fun c => ν i ≤ ν c).card
  have hj : ∀ c : Fin n, c.val < j ↔ ν i ≤ ν c := fun c =>
    Fin.lt_card_filter_univ_iff_apply_of_imp _ fun x y l hx => hx.trans (a l)
  refine absurd (h j ⟨by simpa using card_filter_le (univ : Finset (Fin n)) _, fun x y h1 h2 =>
    (not_le.1 (mt (hj y).2 (not_lt.2 h2))).trans_le ((hj x).1 h1)⟩) (not_le.2 (sum_lt_sum (fun c hc => ?_)
      ⟨i, by simp [hj], lt⟩))
  rcases lt_or_ge c i with l | l
  · exact (e c l).ge
  · exact ((a' l).trans lt.le).trans ((hj c).1 (mem_filter.1 hc).2)
end LocalHarmonicAnalysis.Lr.L
open LocalHarmonicAnalysis.Lr.L in
theorem LocalHarmonicAnalysis.Lr.lim {𝕜 : Type} [RCLike 𝕜] (hE : Ext 𝕜) (hM : Mon 𝕜) (hG : GK 𝕜) (hP : Psi 𝕜) (hI : Inv 𝕜) (hB : Big 𝕜) :
    Lim 𝕜 := by
  rintro n χ χ' ν ν' P P' S S' A A' ⟨f₀, h0, f₀', h0', n0, n0', l, l'⟩
  have s := fun j => side (j := j) hE hM hG hP hI hB A A' h0 h0' n0 l
  have s' := fun j => side (j := j) hE hM hG hP hI hB A' A h0' h0 n0' fun f hf => let ⟨g, a, b⟩ := l' f hf; ⟨g, a, b.symm⟩
  have e : ν = ν' := funext fun i => (wellFounded_lt (α := Fin n)).induction (C := fun i => ν i = ν' i) i fun i ih =>
    le_antisymm (le_of_antitone_of_sj_le A.anti A'.anti (fun j b => (s j b).1) i ih) (le_of_antitone_of_sj_le A'.anti A.anti (fun j b => (s' j b).1) i fun c h => (ih c h).symm)
  refine ⟨e, fun j b => ?_⟩
  obtain ⟨v, v', J, J', c1, c2, c3, c4, e1, e2, nz, q⟩ := (s j b).2 e
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le b.1
  have a := coef_of (χ := fun a x => (χ a x)⁻¹) (fun a => by simp [(A.qc a).one]) c1 c3 e1
  have a' := coef_of (χ := fun a x => (χ' a x)⁻¹) (fun a => by simp [(A'.qc a).one]) c2 c4 e2
  simp only [← q] at a'
  refine ⟨_, fun z => nz ?_, a, a'⟩
  have := congrFun z 1
  rwa [map_one, map_one, one_mul] at this
end
end
section
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.L
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
theorem laplaceU {X Y : Type} [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] [TopologicalSpace Y] [CompactSpace Y] {h : Y → X → ℂ} (hc : Continuous (Function.uncurry h))
    (hi : ∀ y, Integrable (h y) μ) {B : ℝ} (hB : ∀ y, ∫ x, ‖h y x‖ ∂μ ≤ B) (h0 : ∀ y, ‖h y 0‖ ≤ B) (B0 : 0 ≤ B)
    {w : X → ℝ} (wc : Continuous w) (wi : Integrable w μ) (wp : ∀ x, 0 < w x) (w0 : w 0 = 1) {q : X → ℝ}
    (hq : Continuous q) (q1 : q 0 = 1) (q0 : ∀ x, 0 ≤ q x) (q2 : ∀ x, q x ≤ (1 + ‖x‖ ^ 2)⁻¹) {ε : ℝ} (e0 : 0 < ε) :
    ∃ (N : ℕ) (I : ℝ), 0 < I ∧ ∀ y, ‖∫ x, (q x : ℂ) ^ N * h y x ∂μ - I * h y 0‖ ≤ ε * I := by
  have hc' : Continuous fun p : Y × X => h p.1 p.2 := hc
  obtain ⟨δ, d0, hδ⟩ : ∃ δ > 0, ∀ x : X, ‖x‖ < δ → ∀ y, ‖h y x - h y 0 * w x‖ < ε / 2 * w x := by
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : X))
      (P := fun x y => ‖h y x - h y 0 * w x‖ < ε / 2 * w x) fun y _ =>
        ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop))
          (by simpa [w0] using e0)
    obtain ⟨δ, a, b⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨δ, a, fun x hx y => b (by simpa using hx) y trivial⟩
  set r := (1 + δ ^ 2)⁻¹
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := inv_lt_one_of_one_lt₀ (by nlinarith [sq_pos_of_pos d0])
  set s := (1 + r) / 2
  have s0 : r < s := by simp only [s]; linarith
  let U := {x | s < q x}
  have Uo : IsOpen U := isOpen_lt continuous_const hq
  have Up : 0 < ∫ x in U, w x ∂μ := (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x => (wp x).le)
    wi.integrableOn).2 (by
      rw [show Function.support w = Set.univ from Set.eq_univ_of_forall fun x => (wp x).ne', Set.univ_inter]
      exact Uo.measure_pos μ ⟨0, show s < q 0 by rw [q1]; simp only [s]; linarith⟩)
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos r0 (r0.trans s0)).le
    ((div_lt_one (r0.trans s0)).2 s0)).mul_const (B + B * ∫ x, w x ∂μ)).eventually
      (gt_mem_nhds (a := ε / 2 * ∫ x in U, w x ∂μ) (by rw [zero_mul]; positivity))).exists
  have ql : ∀ x, q x ^ N ≤ 1 := fun x => pow_le_one₀ (q0 x)
    ((q2 x).trans (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])))
  have I1 : Integrable (fun x => q x ^ N * w x) μ := wi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun x => by rw [Real.norm_of_nonneg (pow_nonneg (q0 x) N)]; exact ql x)
  have lo : s ^ N * ∫ x in U, w x ∂μ ≤ ∫ x, q x ^ N * w x ∂μ := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (wi.const_mul _).integrableOn I1.integrableOn Uo.measurableSet fun x hx =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (r0.trans s0).le (le_of_lt hx) N) (wp x).le).trans
      (setIntegral_le_integral I1 (.of_forall fun x => mul_nonneg (pow_nonneg (q0 x) N) (wp x).le))
  have sp := pow_pos (r0.trans s0) N
  refine ⟨N, _, (mul_pos sp Up).trans_le lo, fun y => ?_⟩
  have I2 : Integrable (fun x => (q x : ℂ) ^ N * h y x) μ := (hi y).bdd_mul (c := 1)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun x => by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (q0 x)]; exact ql x)
  have I3 : Integrable (fun x => ((q x ^ N * w x : ℝ) : ℂ) * h y 0) μ := I1.ofReal.mul_const _
  rw [← integral_complex_ofReal, ← integral_mul_const, ← integral_sub I2 I3]
  refine (norm_integral_le_of_norm_le ((I1.const_mul (ε / 2)).add (((hi y).norm.add (wi.const_mul B)).const_mul (r ^ N)))
    (.of_forall fun x => ?_)).trans ?_
  · rw [show (q x : ℂ) ^ N * h y x - ((q x ^ N * w x : ℝ) : ℂ) * h y 0 = (q x ^ N : ℝ) * (h y x - h y 0 * w x) by
      push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (q0 x) N)]
    have p2 := pow_nonneg (q0 x) N
    have p3 := wp x
    simp only [Pi.add_apply]
    by_cases hx : ‖x‖ < δ
    · have : 0 ≤ r ^ N * (‖h y x‖ + B * w x) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hδ x hx y).le p2]
    · have a : q x ^ N ≤ r ^ N := pow_le_pow_left₀ (q0 x) ((q2 x).trans (inv_anti₀ (by positivity) (by
        have := not_lt.1 hx
        nlinarith))) N
      have b : ‖h y x - h y 0 * w x‖ ≤ ‖h y x‖ + B * w x := (norm_sub_le _ _).trans (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p3.le]
        nlinarith [h0 y])
      have : 0 ≤ ε / 2 * (q x ^ N * w x) := by positivity
      nlinarith [mul_le_mul a b (norm_nonneg _) (pow_pos r0 N).le]
  · simp only [Pi.add_apply]
    have I4 : Integrable (fun x => r ^ N * (‖h y x‖ + B * w x)) μ := ((hi y).norm.add (wi.const_mul B)).const_mul _
    rw [integral_add (I1.const_mul _) I4, integral_const_mul,
      integral_const_mul, integral_add (hi y).norm (wi.const_mul B), integral_const_mul]
    rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ sp] at hN
    nlinarith [mul_le_mul_of_nonneg_left (hB y) (pow_pos r0 N).le, mul_le_mul_of_nonneg_left lo (half_pos e0).le]
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ}
def HasRealExponents (χ : Fin n → 𝕜 → ℂ) (ν : Fin n → ℝ) : Prop := ∀ a x, x ≠ 0 → ‖χ a x‖ = ‖x‖ ^ (dk 𝕜 * ν a)
theorem HasRealExponents.inv {χ : Fin n → 𝕜 → ℂ} {ν} (h : HasRealExponents χ ν) : HasRealExponents (fun a x => (χ a x)⁻¹) (-ν) := fun a x hx => by
  rw [norm_inv, h a x hx, ← Real.rpow_neg (norm_nonneg _)]; simp
variable (hE : Ext 𝕜)
include hE
theorem norm_le_mul_ph_of_eqv {χ : Fin n → 𝕜 → ℂ} {ν} (h : HasRealExponents χ ν) {f} (e : Eqv χ f) {B : ℝ} (hB : ∀ k ∈ MaximalCompactGL 𝕜 n, ‖f k‖ ≤ B) (g) :
    ‖f g‖ ≤ B * ph ν g := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  rw [e b k hb, ph_blockTriangular_mul hE ν hb, ← one_mul k, ph_mul_maximalCompact hE ν 1 hk, sphericalFunction_one hE, mul_one, one_mul, norm_mul, mul_comm B, cB, norm_prod]
  refine mul_le_mul (le_of_eq (prod_congr rfl fun a _ => ?_)) (hB k hk) (norm_nonneg _) (prod_nonneg fun a _ => by positivity)
  have p := norm_pos_iff.2 (tri_ne hb a)
  rw [norm_mul, h a _ (tri_ne hb a), Complex.norm_cpow_eq_rpow_re_of_pos p, ← Real.rpow_add p]
  congr 1; simp; ring
omit hE in
theorem bdK {f : G 𝕜 n → ℂ} (hf : Continuous f) (m : G 𝕜 n) : ∃ B, 0 ≤ B ∧ ∀ k ∈ MaximalCompactGL 𝕜 n, ‖f (k * m)‖ ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n)).bddAbove_image
    (f := fun k => ‖f (k * m)‖) (Continuous.continuousOn (by fun_prop))
  exact ⟨C, (norm_nonneg _).trans (hC ⟨1, one_mem _, rfl⟩), fun k hk => hC ⟨k, hk, rfl⟩⟩
theorem exists_ph_mul_le_of_isCompact (ν) {Ω : Set (G 𝕜 n)} (hΩ : IsCompact Ω) : ∃ C, ∀ m ∈ Ω, ∀ g, ph ν (g * m) ≤ C * ph ν g := by
  have := continuous_ph (n := n) hE ν
  obtain ⟨C, hC⟩ := ((isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n)).prod hΩ).bddAbove_image
    (f := fun p => ph ν (p.1 * p.2)) (Continuous.continuousOn (by fun_prop))
  refine ⟨C, fun m hm g => ?_⟩
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  rw [mul_assoc, ph_blockTriangular_mul hE ν hb, ph_blockTriangular_mul hE ν hb, ← one_mul k, ph_mul_maximalCompact hE ν 1 hk, sphericalFunction_one hE, mul_one, one_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC ⟨(k, m), ⟨hk, hm⟩, rfl⟩) (prod_nonneg fun a _ => by positivity)
theorem integrable_ph_nb (hM : Mon 𝕜) (hG : GK 𝕜) (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] {ν : Fin n → ℝ} (hν : Antitone ν)
    (b : Brk ν j) : Integrable (fun X => ph ν (nb j X)) μ := by
  obtain ⟨ε, e0, e1, h⟩ := exists_gap_le_sub_of_brk b
  have pc := continuous_ph (n := n) hE
  have nc := continuous_nb (𝕜 := 𝕜) (n := n) (j := j)
  obtain ⟨k, hk⟩ := (hG n j μ inferInstance ε e0).prod_left_ae.exists
  simp only [mul_nb_eq_nb_cj_mul k.2, ph_mul_maximalCompact hE _ _ k.2.1] at hk
  have : Integrable (fun X => ph (ej n j ε) (nb j X)) μ := by
    rw [← map_cj_eq_self μ k.2]
    exact (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      (cj k.1).continuous_of_finiteDimensional.measurable.aemeasurable).2 hk
  refine this.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (sphericalFunction_pos _ _).le]
  have c : Continuous fun t : ℝ => ph ν (nb j X) * ph (-ν) (nb j (t • X)) := by fun_prop
  have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_smul, lowerUnipotent_zero₄, sphericalFunction_one hE, mul_one] at this
  refine le_of_tendsto this ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  simpa using dom hM hν j e1 le_rfl h ht.1 ht.2 X
end LocalHarmonicAnalysis.Lr.L
end
end
section
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.L
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n j l : ℕ}
def Cy (χ : Fin n → 𝕜 → ℂ) (φ : G 𝕜 n → ℂ) : Prop := ∀ v, Continuous v → Eqv (fun a x => (χ a x)⁻¹) v →
  (∀ g, ∫ k : MaximalCompactGL 𝕜 n, φ k * v (k * g) ∂hm _ = 0) → v = 0
theorem bm_inj_right {A A' : Matrix (Fin j) (Fin j) 𝕜} {D D' : Matrix (Fin l) (Fin l) 𝕜} (h : bm A D = bm A' D') : D = D' :=
  (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2
theorem bm_apply_eq_fromBlocks (A : Matrix (Fin j) (Fin j) 𝕜) (D : Matrix (Fin l) (Fin l) 𝕜) (a b) :
    bm A D (finSumFinEquiv a) (finSumFinEquiv b) = fromBlocks A 0 0 D a b := by simp [bm]
theorem emb_P (i : ℕ) {p : G 𝕜 j} (h : MemMaximalParabolic i p) : MemMaximalParabolic i (emb 1 p) := fun a c h1 h2 => by
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
  show bm _ _ _ _ = 0
  rw [bm_apply_eq_fromBlocks]
  rcases a with a | a <;> rcases c with c | c
  · exact h a c (by simpa using h1) (by simpa using h2)
  · rfl
  · rfl
  · simp at h1 h2; omega
theorem emb_K {k : G 𝕜 j} (hk : k ∈ MaximalCompactGL 𝕜 j) : emb l k ∈ MaximalCompactInterLevi 𝕜 (j + l) j := ⟨mem_unitaryMaximalCompact.2 (by
    show (bm _ _)ᴴ * bm _ _ = 1
    rw [conjTranspose_bm, blockDiagMatrix_mul₂, mem_unitaryMaximalCompact.1 hk]; simp [blockDiagMatrix_one]), fun a c h1 h2 => by
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
  show bm _ _ _ _ = 0
  rw [bm_apply_eq_fromBlocks]
  rcases a with a | a <;> rcases c with c | c
  · simp at h2; omega
  · rfl
  · rfl
  · simp at h1⟩
theorem exists_emb_nb_eq_nb (i : ℕ) (X : LowerLeftBlockIndex j i → 𝕜) : ∃ Y : LowerLeftBlockIndex (j + 1) i → 𝕜, emb 1 (nb i X) = nb i Y ∧ ‖X‖ ≤ ‖Y‖ := by
  let Y : LowerLeftBlockIndex (j + 1) i → 𝕜 := fun p => bm (nM i X) 0 p.1.1 p.1.2
  have e : nM i Y = bm (nM i X) 0 := by
    ext a c
    rw [nM]
    split_ifs with h
    · rfl
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
    rw [bm_apply_eq_fromBlocks]
    rcases a with a | a <;> rcases c with c | c
    · show 0 = nM i X a c
      rw [nM, dif_neg fun (e : c.val < i ∧ i ≤ a.val) => h (by simpa using e)]
    all_goals rfl
  refine ⟨Y, Units.ext ?_, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => ?_⟩
  · show bm (1 + nM i X) 1 = 1 + nM i Y
    rw [e, ← blockDiagMatrix_one]; ext a c; simp only [bm, reindex_apply, Matrix.add_apply, submatrix_apply]
    rw [← Matrix.add_apply, fromBlocks_add]; simp
  · refine le_of_eq_of_le ?_ (norm_le_pi_norm Y ⟨(Fin.castAdd 1 p.1.1, Fin.castAdd 1 p.1.2), by simpa using p.2⟩)
    simp [Y, bm, nM, p.2]
def compactLeviUpperBlockHom : MaximalCompactInterLevi 𝕜 (j + l) j →* MaximalCompactGL 𝕜 j := MonoidHom.mk' (fun k => ⟨kap k, mem_unitaryMaximalCompact.2 (tl_conjTranspose_mul_self k.2)⟩) fun a b =>
  Subtype.ext (Units.ext (show tl (a * b).1 = tl a.1 * tl b.1 from left_eq_of_bm_eq (D' := br a.1 * br b.1)
    ((val_eq_bm_of_mem_KM (a * b).2).symm.trans (by rw [← blockDiagMatrix_mul₂, ← val_eq_bm_of_mem_KM a.2, ← val_eq_bm_of_mem_KM b.2]; rfl))))
theorem kap_emb (k : MaximalCompactGL 𝕜 j) : compactLeviUpperBlockHom ⟨emb l k.1, emb_K k.2⟩ = k :=
  Subtype.ext (Units.ext (show tl (emb l k.1) = k.1.val from left_eq_of_bm_eq (D' := 1) (val_eq_bm_of_mem_KM (emb_K (l := l) k.2)).symm))
theorem int_kap {Ψ : G 𝕜 j → ℂ} (h : Continuous Ψ) :
    ∫ k : MaximalCompactInterLevi 𝕜 (j + l) j, Ψ (kap k) ∂hm _ = ∫ k : MaximalCompactGL 𝕜 j, Ψ k ∂hm _ := by
  have c : Continuous (compactLeviUpperBlockHom (𝕜 := 𝕜) (j := j) (l := l)) := continuous_induced_rng.2 kap_cont
  have := Measure.isHaarMeasure_map_of_isFiniteMeasure (hm (MaximalCompactInterLevi 𝕜 (j + l) j)) compactLeviUpperBlockHom c fun k => ⟨_, kap_emb k⟩
  have : IsProbabilityMeasure ((hm (MaximalCompactInterLevi 𝕜 (j + l) j)).map compactLeviUpperBlockHom) := inferInstance
  rw [← Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((hm (MaximalCompactInterLevi 𝕜 (j + l) j)).map compactLeviUpperBlockHom) (hm _),
    integral_map c.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rfl
theorem dual_mul_eq_emb_kap_mul {f v : G 𝕜 (j + 1) → ℂ} (d : InDualPrincipalSeries f v) (k : MaximalCompactInterLevi 𝕜 (j + 1) j) (x y) :
    f (k * x) * v (k * y) = f (emb 1 (kap k) * x) * v (emb 1 (kap k) * y) := by
  have e := kap_eq k 1
  rw [map_one, mul_one, mul_one] at e
  have hz : (k.1 * (emb 1 (kap k))⁻¹).val = bm 1 (br k.1) := by
    rw [← map_inv]
    show k.1.val * bm (tl k.1)ᴴ 1 = _
    rw [val_eq_bm_of_mem_KM k.2, blockDiagMatrix_mul₂, mul_eq_one_comm.1 (tl_conjTranspose_mul_self k.2), mul_one]
  have zK : k.1 * (emb 1 (kap k))⁻¹ ∈ MaximalCompactGL 𝕜 (j + 1) := mul_mem k.2.1 (inv_mem (emb_K (l := 1) (k := kap k) (mem_unitaryMaximalCompact.2 (tl_conjTranspose_mul_self k.2))).1)
  have zt : (k.1 * (emb 1 (kap k))⁻¹).val.BlockTriangular id := fun a c h => by
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
    rw [hz, bm_apply_eq_fromBlocks]
    rcases a with a | a <;> rcases c with c | c
    · exact one_apply_ne (by rintro rfl; exact lt_irrefl _ h)
    · rfl
    · rfl
    · exact absurd (Subsingleton.elim a c) (by rintro rfl; exact lt_irrefl _ h)
  have := d x y _ (emb 1 (kap k)) zt
  simp only [tri_K zK zt, inv_mul_cancel_right] at this
  simpa using this
theorem prod_int {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [IsFiniteMeasure ν] {F : X → Y → ℂ} (c : Continuous (Function.uncurry F)) (i : ∀ y, Integrable (F · y) μ)
    {C : ℝ} (h : ∀ y, ∫ x, ‖F x y‖ ∂μ ≤ C) : Integrable (Function.uncurry F) (μ.prod ν) :=
  (integrable_prod_iff' c.aestronglyMeasurable).2 ⟨.of_forall i, (integrable_const C).mono'
    c.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (.of_forall fun y => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact h y)⟩
variable (hE : Ext 𝕜) (hM : Mon 𝕜) (hG : GK 𝕜) (hB : Big 𝕜)
include hE hM hG in
theorem integrable_mul_nb_and_integral_eq (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] {χ : Fin n → 𝕜 → ℂ} {ν} (hν : Antitone ν) (b : Brk ν j)
    (N : HasRealExponents χ ν) {f} (hf : Continuous f) (e : Eqv χ f) {B} (hB : ∀ k ∈ MaximalCompactGL 𝕜 n, ‖f k‖ ≤ B) {k} (hk : k ∈ MaximalCompactInterLevi 𝕜 n j) :
    Integrable (fun X => f (k * nb j X)) μ ∧ ∫ X, ‖f (k * nb j X)‖ ∂μ ≤ B * ∫ X, ph ν (nb j X) ∂μ ∧
      ∫ X, f (k * nb j X) ∂μ = ∫ X, f (nb j X * k) ∂μ := by
  have nc := continuous_nb (𝕜 := 𝕜) (n := n) (j := j)
  have I := (integrable_ph_nb hE hM hG μ hν b).const_mul B
  have bd : ∀ X, ‖f (nb j X * k)‖ ≤ B * ph ν (nb j X) := fun X => by simpa [ph_mul_maximalCompact hE _ _ hk.1] using norm_le_mul_ph_of_eqv hE N e hB (nb j X * k)
  have I2 : Integrable (fun X => f (nb j X * k)) μ := I.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall bd)
  have m := (cj (j := j) k).continuous_of_finiteDimensional.measurable.aemeasurable (μ := μ)
  simp only [mul_nb_eq_nb_cj_mul hk]
  refine ⟨(integrable_map_measure (g := fun X => f (nb j X * k)) (Continuous.aestronglyMeasurable (by fun_prop)) m).1
    (by rwa [map_cj_eq_self μ hk]), ?_, ?_⟩
  · rw [← integral_map (f := fun X => ‖f (nb j X * k)‖) m (Continuous.aestronglyMeasurable (by fun_prop)), map_cj_eq_self μ hk,
      ← integral_const_mul]
    exact integral_mono I2.norm I bd
  · rw [← integral_map (f := fun X => f (nb j X * k)) m (Continuous.aestronglyMeasurable (by fun_prop)), map_cj_eq_self μ hk]
include hE hM hG hB in
theorem desc (μ : Measure (LowerLeftBlockIndex (j + 1) j → 𝕜)) [μ.IsAddHaarMeasure] {χ : Fin (j + 1) → 𝕜 → ℂ} {ν} (q : ∀ a, IsQuasiCharacter₂ (χ a))
    (hν : Antitone ν) (b : Brk ν j) (N : HasRealExponents χ ν) {φ} (hf : Continuous φ) (e : Eqv χ φ) {φ' : G 𝕜 j → ℂ} {c : ℂ}
    (c' : Continuous φ') (h : ∀ k ∈ MaximalCompactGL 𝕜 j, φ' k = c * ∫ X, φ (emb 1 k * nb j X) ∂μ)
    (cy : Cy (fun a => χ (Fin.castAdd 1 a)) φ') : Cy χ φ := fun v hv ev z => by
  obtain ⟨B, B0, b1⟩ := bdK hf 1
  obtain ⟨B', B0', b2⟩ := bdK hv 1
  simp only [mul_one] at b1 b2
  have pc := continuous_ph (n := j + 1) hE
  have nc := continuous_nb (𝕜 := 𝕜) (n := j + 1) (j := j)
  have ec := emb_cont (𝕜 := 𝕜) (j := j) (l := 1)
  have db : LeviCompactIntegralBound j ν φ v (B * B') := ⟨by positivity, fun x y => by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_of_continuous_compactSpace _ (by fun_prop)) (.of_forall fun s => ?_)
    rw [norm_mul, mul_mul_mul_comm]
    exact mul_le_mul (norm_le_mul_ph_of_eqv hE N e b1 _) (norm_le_mul_ph_of_eqv hE N.inv ev b2 _) (norm_nonneg _) (mul_nonneg B0 (sphericalFunction_pos _ _).le)⟩
  obtain ⟨c1, c0, hc⟩ := hB _ j μ inferInstance
  have d := inDualPrincipalSeries_of_eqv_inv q e ev
  have z1 : ∀ m, ∫ X, inn φ v X m ∂μ = 0 := fun m =>
    tendsto_nhds_unique_of_eventuallyEq (lim hE hM hG μ hν b hf hv db m).2 tendsto_const_nhds (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := form (fun F a b => (hc F a b).2) hf hv d ht (fun y => ev _ y (at_tri ht)) m
      rw [z] at this
      refine (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero (by simpa using c0.ne') (prod_ne_zero_iff.2 fun a _ => ?_))
      have := tri_ne (at_tri (𝕜 := 𝕜) (n := j + 1) (j := j) ht) a
      exact mul_ne_zero (inv_ne_zero (qc_ne (q a) this)) (by simp [this]))
  have z2 : ∀ m, ∫ k : MaximalCompactGL 𝕜 j, φ' k * v (emb 1 k * m) ∂hm _ = 0 := fun m => by
    obtain ⟨D, D0, hD⟩ := bdK hv m
    have cI : Continuous fun p : (LowerLeftBlockIndex (j + 1) j → 𝕜) × MaximalCompactInterLevi 𝕜 (j + 1) j => φ (p.2.1 * nb j p.1) * v (p.2.1 * m) := by fun_prop
    have I := prod_int μ (hm (MaximalCompactInterLevi 𝕜 (j + 1) j)) (F := fun X k => φ (k.1 * nb j X) * v (k.1 * m)) cI
      (fun k => (integrable_mul_nb_and_integral_eq hE hM hG μ hν b N hf e b1 k.2).1.mul_const _) (C := (B * ∫ X, ph ν (nb j X) ∂μ) * D) fun k => by
      simp only [norm_mul, integral_mul_const]
      exact mul_le_mul (integrable_mul_nb_and_integral_eq hE hM hG μ hν b N hf e b1 k.2).2.1 (hD _ k.2.1) (norm_nonneg _)
        (mul_nonneg B0 (integral_nonneg fun _ => (sphericalFunction_pos _ _).le))
    have := z1 m
    unfold inn at this
    rw [integral_integral_swap I] at this
    rw [← int_kap (l := 1) (Ψ := fun k => φ' k * v (emb 1 k * m)) (by fun_prop), ← mul_zero c, ← this, ← integral_const_mul]
    congr 1; funext k
    simp only [dual_mul_eq_emb_kap_mul d k]
    rw [h (kap k) (mem_unitaryMaximalCompact.2 (tl_conjTranspose_mul_self k.2)), integral_mul_const, mul_assoc]
  funext y
  have sc := continuous_of_smoothG₄ (smoothG_nuCpow (𝕜 := 𝕜) (n := j) (-((1 : ℕ) / 2 : ℂ)))
  have := cy (fun g => nuCpow (-((1 : ℕ) / 2 : ℂ)) g * v (emb 1 g * y)) (by fun_prop) (fun b g hb => by
    simp only [map_mul, mul_assoc (emb 1 b)]
    rw [ev _ _ (emb_tri hb), ← nus_mul_cB_emb (χ := fun a x => (χ a x)⁻¹) (fun a => by simp [(q a).one]) hb]; ring) fun g => by
      have := z2 (emb 1 g * y)
      rw [← mul_zero (nuCpow (-((1 : ℕ) / 2 : ℂ)) g), ← this, ← integral_const_mul]
      congr 1; funext k
      rw [map_mul, map_mul, detNormPow_eq_one_of_mem_maximalCompact _ k.2, mul_assoc (emb 1 k.1)]; ring
  simpa using congrFun this 1
end LocalHarmonicAnalysis.Lr.L
end
end
