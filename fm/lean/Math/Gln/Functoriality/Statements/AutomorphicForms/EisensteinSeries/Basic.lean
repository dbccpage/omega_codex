import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
section
open NumberField Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.Bas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RankinSelbergTheory (G ArchimedeanGL₃)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem continuous_logAbsDet : Continuous (IsobaricSumTheory.LogAbsDet : G K n → ℝ) :=
  (continuous_ideleNorm₃.comp continuous_adelicDet).log fun g => (ideleNorm_pos₂ _).ne'
theorem logAbsDet_mul₄ (a b : G K n) : IsobaricSumTheory.LogAbsDet (a * b) = IsobaricSumTheory.LogAbsDet a + IsobaricSumTheory.LogAbsDet b := by
  unfold IsobaricSumTheory.LogAbsDet
  rw [adelicDet_mul, ideleNorm_mul₃, Real.log_mul (ideleNorm_pos₂ _).ne' (ideleNorm_pos₂ _).ne']
theorem logAbsDet_rational (γ : GL (Fin n) K) : IsobaricSumTheory.LogAbsDet (rationalToAdelicGL₄ K (Fin n) γ) = 0 := by
  unfold IsobaricSumTheory.LogAbsDet
  rw [adelicDet_rational, ideleNorm_principal_eq_one, Real.log_one]
theorem logAbsDet_eq_Dt (g : G K n) : IsobaricSumTheory.LogAbsDet g = UnitaryWhittaker.B1.LogAbsDetAdelic (jG g) := by
  unfold IsobaricSumTheory.LogAbsDet UnitaryWhittaker.B1.LogAbsDetAdelic
  rw [LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]
theorem tG_map_mul (a b : GL (Fin n) (AdeleRingProduct K)) : (tG (a * b) : G K n) = tG a * tG b := by
  rw [← LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self a, ← LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self b, ← map_mul, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]
theorem mem_maximalCompact_iff_mem_unitaryGroup₂ {𝕜 : Type} [RCLike 𝕜] {k : GL (Fin n) 𝕜} : k ∈ UnitaryMaximalCompact 𝕜 (Fin n) ↔ k ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 (Fin n) := by
  rw [AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact]
  exact mul_eq_one_comm
theorem mem_KA_iff_jG_mem {g : G K n} : g ∈ StandardMaximalCompactAdelic K n ↔ jG g ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin n) := by
  rw [LocalHarmonicAnalysis.NumberFieldFlath.mem_adelicCompact_iff_components, LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff]
  have e1 : ∀ w, GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eR w) (jG g) = g.1.1 w := fun w => Units.ext rfl
  have e2 : ∀ w, GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) (jG g) = g.1.2 w := fun w => Units.ext rfl
  have e3 : ∀ v, GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eV v) (jG g) = LocalHarmonicAnalysis.NumberFieldFlath.cA v g := fun v => Units.ext rfl
  simp only [e1, e2, e3, LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL, Subgroup.mem_prod, Subgroup.mem_pi, Set.mem_univ, true_imp_iff, mem_maximalCompact_iff_mem_unitaryGroup₂]
theorem isCompact_adelicMaximalCompact₆ : IsCompact (StandardMaximalCompactAdelic K n : Set (G K n)) := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  have := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isCompact_preimage (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ (ι := Fin n) χ)
  convert this using 1
  ext g; exact mem_KA_iff_jG_mem
theorem logAbsDet_eq_zero_of_mem_KA {k : G K n} (hk : k ∈ StandardMaximalCompactAdelic K n) : IsobaricSumTheory.LogAbsDet k = 0 := by
  obtain ⟨B, B0, hB⟩ := UnitaryWhittaker.B1.exists_abs_Dt_le_on_KK (K := K) (m := n)
  have pw : ∀ m : ℕ, IsobaricSumTheory.LogAbsDet (k ^ m) = m * IsobaricSumTheory.LogAbsDet k := fun m => by
    induction m with
    | zero => simp [logAbsDet_eq_Dt, UnitaryWhittaker.B1.logAbsDet_one₂]
    | succ m ih => rw [pow_succ, logAbsDet_mul₄, ih]; push_cast; ring
  have bd : ∀ m : ℕ, |(m : ℝ) * IsobaricSumTheory.LogAbsDet k| ≤ B := fun m => by
    rw [← pw, logAbsDet_eq_Dt]; exact hB _ (mem_KA_iff_jG_mem.1 (pow_mem hk m))
  by_contra h
  obtain ⟨m, hm⟩ := exists_nat_gt (B / |IsobaricSumTheory.LogAbsDet k|)
  have a := bd m
  rw [abs_mul, Nat.abs_cast, ← le_div_iff₀ (abs_pos.2 h)] at a
  linarith
theorem jG_scalar_eq_diagonal (z : IdeleGroup₃ K) : (jG (scA z : G K n)).val = Matrix.diagonal fun _ => LocalHarmonicAnalysis.FlathNumberField.ideleToAdele z := by
  refine Matrix.ext fun a b => ?_
  by_cases h : a = b
  · subst h; simp [jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, scA, LocalHarmonicAnalysis.FlathNumberField.ideleToAdele]
  · simp [jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, scA, LocalHarmonicAnalysis.FlathNumberField.ideleToAdele, h]; exact ⟨rfl, rfl⟩
theorem aSc_eq (τ : ℝ) : (IsobaricSumTheory.aSc τ : G K n) = IsobaricSumTheory.splitTorusElement fun _ => τ := by
  apply LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective
  unfold IsobaricSumTheory.aSc IsobaricSumTheory.splitTorusElement
  rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
  refine Units.ext ?_
  rw [jG_scalar_eq_diagonal, LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA]
  rfl
theorem logAbsDet_splitTorusElement (τ : Fin n → ℝ) : IsobaricSumTheory.LogAbsDet (IsobaricSumTheory.splitTorusElement τ : G K n) = dK K * ∑ a, τ a := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  unfold IsobaricSumTheory.splitTorusElement
  rw [logAbsDet_eq_Dt, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
  exact LocalHarmonicAnalysis.FlathNumberField.AD.Ld_aT_eq_mul_sum (LocalHarmonicAnalysis.FlathNumberField.adK χ) τ
theorem aTo_add (τ τ' : Fin n → ℝ) : (IsobaricSumTheory.splitTorusElement (τ + τ') : G K n) = IsobaricSumTheory.splitTorusElement τ * IsobaricSumTheory.splitTorusElement τ' := by
  unfold IsobaricSumTheory.splitTorusElement
  rw [LocalHarmonicAnalysis.FlathNumberField.aT_add, tG_map_mul]
theorem aTo_cont : Continuous (IsobaricSumTheory.splitTorusElement : _ → G K n) := by
  refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.continuous_iff.2 ?_
  show Continuous fun τ => jG (tG (aT τ) : G K n)
  simp only [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
  exact LocalHarmonicAnalysis.FlathNumberField.aT_cont
theorem uni_det {j : ℕ} (x : RamanujanSelberg.Blk n j → AdeleRingProduct K) : (RamanujanSelberg.uni x).val.det = 1 := by
  have hb : (RamanujanSelberg.uni x).val.BlockTriangular id := fun a b h => by
    show (1 + RamanujanSelberg.blk x) a b = 0
    have hab : b.val < a.val := h
    have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
    have h' : ¬ (a.val < j ∧ j ≤ b.val) := fun c => by omega
    simp [RamanujanSelberg.blk, h', Matrix.one_apply_ne hne]
  rw [Matrix.det_of_isUpperTriangular hb]
  refine Finset.prod_eq_one fun a _ => ?_
  show (1 + RamanujanSelberg.blk x) a a = 1
  have h' : ¬ (a.val < j ∧ j ≤ a.val) := fun c => by omega
  simp [RamanujanSelberg.blk, h']
theorem logAbsDet_unipotent {j : ℕ} (x : RamanujanSelberg.Blk n j → AdeleRingProduct K) : IsobaricSumTheory.LogAbsDet (IsobaricSumTheory.adelicUnipotent x : G K n) = 0 := by
  unfold IsobaricSumTheory.adelicUnipotent
  rw [logAbsDet_eq_Dt, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
  have := UnitaryWhittaker.B1.logAbsDet_one₂ (K := K) (m := n)
  unfold UnitaryWhittaker.B1.LogAbsDetAdelic at this ⊢
  rw [uni_det]
  simpa using this
theorem blk_add {j : ℕ} (x y : RamanujanSelberg.Blk n j → AdeleRingProduct K) : RamanujanSelberg.blk (x + y) = RamanujanSelberg.blk x + RamanujanSelberg.blk y := by
  refine Matrix.ext fun a b => ?_
  simp only [RamanujanSelberg.blk, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp
theorem adelicUnipotent_add {j : ℕ} (x y : RamanujanSelberg.Blk n j → AdeleRingProduct K) : (IsobaricSumTheory.adelicUnipotent (x + y) : G K n) = IsobaricSumTheory.adelicUnipotent x * IsobaricSumTheory.adelicUnipotent y := by
  unfold IsobaricSumTheory.adelicUnipotent
  rw [← tG_map_mul]
  congr 1
  refine Units.ext ?_
  show 1 + RamanujanSelberg.blk (x + y) = (1 + RamanujanSelberg.blk x) * (1 + RamanujanSelberg.blk y)
  rw [blk_add, add_mul, mul_add, mul_add, RamanujanSelberg.blk_mul]
  simp only [mul_one, one_mul, add_zero]
  abel
theorem continuous_adelicUnipotent (j : ℕ) : Continuous (IsobaricSumTheory.adelicUnipotent : (RamanujanSelberg.Blk n j → AdeleRingProduct K) → G K n) := by
  refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.continuous_iff.2 ?_
  show Continuous fun x : RamanujanSelberg.Blk n j → AdeleRingProduct K => jG (tG (RamanujanSelberg.uni x) : G K n)
  simp only [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
  have cb : Continuous fun x : RamanujanSelberg.Blk n j → AdeleRingProduct K => RamanujanSelberg.blk x := continuous_matrix fun a b => by
    simp only [RamanujanSelberg.blk, Matrix.of_apply]
    split_ifs
    exacts [continuous_apply _, continuous_const]
  exact Units.continuous_iff.2 ⟨continuous_const.add cb, continuous_const.sub cb⟩
theorem height_eq_mul_inv (g : G K n) : IsobaricSumTheory.Hgt g = UnitaryWhittaker.ht (jG g) * UnitaryWhittaker.ht (jG g)⁻¹ := rfl
theorem height_cont : Continuous (IsobaricSumTheory.Hgt : G K n → ℝ) := UnitaryWhittaker.B1.continuous_Hh_jG
theorem one_le_adelicHeight (g : G K n) : 1 ≤ IsobaricSumTheory.Hgt g := UnitaryWhittaker.B1.one_le_symmetricHeight _
theorem adelicHeight_inv (g : G K n) : IsobaricSumTheory.Hgt g⁻¹ = IsobaricSumTheory.Hgt g := by
  rw [height_eq_mul_inv, height_eq_mul_inv, map_inv, inv_inv, mul_comm]
theorem adelicHeight_mul_le (a b : G K n) : IsobaricSumTheory.Hgt (a * b) ≤ IsobaricSumTheory.Hgt a * IsobaricSumTheory.Hgt b := by
  rw [height_eq_mul_inv, height_eq_mul_inv, height_eq_mul_inv, map_mul, _root_.mul_inv_rev]
  have h1 := UnitaryWhittaker.AdelicUnitaryHeight.ht_mul (jG a) (jG b)
  have h2 := UnitaryWhittaker.AdelicUnitaryHeight.ht_mul (jG b)⁻¹ (jG a)⁻¹
  have a1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG a)
  have a2 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG b)
  have a3 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG a)⁻¹
  have a4 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG b)⁻¹
  have a5 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht ((jG b)⁻¹ * (jG a)⁻¹)
  calc _ ≤ (UnitaryWhittaker.ht (jG a) * UnitaryWhittaker.ht (jG b)) * (UnitaryWhittaker.ht (jG b)⁻¹ * UnitaryWhittaker.ht (jG a)⁻¹) :=
        mul_le_mul h1 h2 (by linarith) (by positivity)
    _ = _ := by ring
theorem abs_logAbsDet_le_log_height : ∃ C e : ℝ, 0 ≤ e ∧ ∀ g : G K n, |IsobaricSumTheory.LogAbsDet g| ≤ C + e * Real.log (IsobaricSumTheory.Hgt g) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 0, le_rfl, fun g => ?_⟩
    have e : jG g = 1 := Units.ext (Subsingleton.elim _ _)
    rw [logAbsDet_eq_Dt, e, UnitaryWhittaker.B1.logAbsDet_one₂]
    simp
  · obtain ⟨C₂, e₂, c0, h⟩ := UnitaryWhittaker.B1.exists_abs_logAbsDet_le_log_height (K := K) hn
    exact ⟨C₂, e₂, Nat.cast_nonneg _, fun g => by rw [logAbsDet_eq_Dt, height_eq_mul_inv]; exact h _⟩
end IsobaricSumTheory.Bas
end
end
section
open NumberField Matrix Filter Topology
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.Bas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ent_le {𝕜 : Type} [NormedField 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin n) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ k, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => by simp) (Finset.mem_univ j)
  have h2 : ∑ k, ‖A i k‖₊ ≤ Finset.univ.sup fun i => ∑ k, ‖A i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖A i k‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2
theorem norm_entry_le_norm_infinitePart (h : ArchimedeanGL₃ K n) (i j : Fin n) : ‖((jG ((h, 1) : G K n)).val i j).1‖ ≤ ‖RankinSelbergTheory.rI h‖ := by
  have e : ((jG ((h, 1) : G K n)).val i j).1 = ((fun w => (h.1 w).val i j), (fun w => (h.2 w).val i j)) := rfl
  have e2 : RankinSelbergTheory.rI h = ((fun w => (h.1 w).val), (fun w => (h.2 w).val)) := rfl
  rw [e, e2, norm_prod_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_
    exact (ent_le _ i j).trans ((norm_le_pi_norm (fun w => (h.1 w).val) w).trans (norm_fst_le (((fun w => (h.1 w).val), (fun w => (h.2 w).val)) : ArchimedeanMatrixAlgebra₂ K n)))
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_
    exact (ent_le _ i j).trans ((norm_le_pi_norm (fun w => (h.2 w).val) w).trans (norm_snd_le (((fun w => (h.1 w).val), (fun w => (h.2 w).val)) : ArchimedeanMatrixAlgebra₂ K n)))
theorem ht_I (h : ArchimedeanGL₃ K n) : UnitaryWhittaker.ht (jG ((h, 1) : G K n)) ≤ 1 + n * n * ‖RankinSelbergTheory.rI h‖ := by
  have f1 : UnitaryWhittaker.AdelicUnitaryHeight.fM (jG ((h, 1) : G K n)).val = 1 := Matrix.ext fun a b => rfl
  have pp : UnitaryWhittaker.AdelicUnitaryHeight.PP (1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) = 1 := by
    have : ∀ w, UnitaryWhittaker.AdelicUnitaryHeight.lw w (1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) = 1 := fun w =>
      le_antisymm (UnitaryWhittaker.AdelicUnitaryHeight.localHeight_le le_rfl fun i j => by
        by_cases e : i = j
        · subst e; simp
        · simp [Matrix.one_apply_ne e]) (UnitaryWhittaker.AdelicUnitaryHeight.one_le_localHeight _ _)
    unfold UnitaryWhittaker.AdelicUnitaryHeight.PP
    simp only [this, finprod_one]
  rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq, f1, pp, mul_one]
  show 1 + ∑ i, ∑ j, ‖((jG ((h, 1) : G K n)).val i j).1‖ ≤ _
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => norm_entry_le_norm_infinitePart h i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [← mul_assoc] at this
  linarith
theorem height_mul_archimedean_le (g : G K n) : ∃ (C : ℝ) (N : ℕ), ∀ h : ArchimedeanGL₃ K n, IsobaricSumTheory.Hgt (g * (h, 1)) ≤ C * ArchimedeanWhittakerTheory.ht h ^ N := by
  refine ⟨IsobaricSumTheory.Hgt g * (1 + n * n) ^ 2, 2, fun h => ?_⟩
  have a := ht_I (K := K) h
  have b := ht_I (K := K) h⁻¹
  have e : (jG ((h, 1) : G K n))⁻¹ = jG ((h⁻¹, 1) : G K n) := by
    rw [← map_inv, Prod.inv_mk, inv_one]
  have nn : (0 : ℝ) ≤ n * n := by positivity
  have r0 := norm_nonneg (RankinSelbergTheory.rI h)
  have r1 := norm_nonneg (RankinSelbergTheory.rI h⁻¹)
  have l1 : 1 + n * n * ‖RankinSelbergTheory.rI h‖ ≤ (1 + n * n) * ArchimedeanWhittakerTheory.ht h := by
    unfold ArchimedeanWhittakerTheory.ht; nlinarith [mul_nonneg nn r1, mul_nonneg nn r0]
  have l2 : 1 + n * n * ‖RankinSelbergTheory.rI h⁻¹‖ ≤ (1 + n * n) * ArchimedeanWhittakerTheory.ht h := by
    unfold ArchimedeanWhittakerTheory.ht; nlinarith [mul_nonneg nn r1, mul_nonneg nn r0]
  have ah : 0 ≤ ArchimedeanWhittakerTheory.ht h := by unfold ArchimedeanWhittakerTheory.ht; positivity
  have hh : IsobaricSumTheory.Hgt ((h, 1) : G K n) ≤ (1 + n * n) ^ 2 * ArchimedeanWhittakerTheory.ht h ^ 2 := by
    rw [height_eq_mul_inv, e]
    calc _ ≤ (1 + n * n * ‖RankinSelbergTheory.rI h‖) * (1 + n * n * ‖RankinSelbergTheory.rI h⁻¹‖) :=
          mul_le_mul a b (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG ((h⁻¹, 1) : G K n))]) (by positivity)
      _ ≤ ((1 + n * n) * ArchimedeanWhittakerTheory.ht h) * ((1 + n * n) * ArchimedeanWhittakerTheory.ht h) := mul_le_mul l1 l2 (by positivity) (by positivity)
      _ = _ := by ring
  calc _ ≤ IsobaricSumTheory.Hgt g * IsobaricSumTheory.Hgt ((h, 1) : G K n) := adelicHeight_mul_le _ _
    _ ≤ IsobaricSumTheory.Hgt g * ((1 + n * n) ^ 2 * ArchimedeanWhittakerTheory.ht h ^ 2) := mul_le_mul_of_nonneg_left hh (by linarith [one_le_adelicHeight g])
    _ = _ := by ring
end IsobaricSumTheory.Bas
end
end
section
noncomputable section
namespace IsobaricSumTheory
theorem bas_main : IsobaricSumTheory.Bas := by
  intro K _ _ n
  exact ⟨IsobaricSumTheory.Bas.continuous_logAbsDet, IsobaricSumTheory.Bas.logAbsDet_mul₄, IsobaricSumTheory.Bas.logAbsDet_rational, fun k hk => IsobaricSumTheory.Bas.logAbsDet_eq_zero_of_mem_KA hk, IsobaricSumTheory.Bas.logAbsDet_splitTorusElement,
    IsobaricSumTheory.Bas.aSc_eq, IsobaricSumTheory.Bas.aTo_add, IsobaricSumTheory.Bas.aTo_cont, fun τ g => AutomorphicRepresentationsGL.adelicScalar_comm _ _, fun j x => IsobaricSumTheory.Bas.logAbsDet_unipotent x,
    fun j x y => IsobaricSumTheory.Bas.adelicUnipotent_add x y, IsobaricSumTheory.Bas.continuous_adelicUnipotent, IsobaricSumTheory.Bas.isCompact_adelicMaximalCompact₆, fun g => IsobaricSumTheory.Bas.mem_KA_iff_jG_mem, IsobaricSumTheory.Bas.height_cont,
    fun g => ⟨IsobaricSumTheory.Bas.one_le_adelicHeight g, IsobaricSumTheory.Bas.adelicHeight_inv g⟩, IsobaricSumTheory.Bas.adelicHeight_mul_le, IsobaricSumTheory.Bas.abs_logAbsDet_le_log_height, IsobaricSumTheory.Bas.height_mul_archimedean_le⟩
end IsobaricSumTheory
end
end
