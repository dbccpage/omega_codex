import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.RealIwasawa
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def permGL (A : Type) [CommRing A] (σ : Equiv.Perm (Fin n)) : GL (Fin n) A :=
  ⟨(1 : Matrix _ _ A).submatrix id σ, (1 : Matrix _ _ A).submatrix σ id,
    by rw [submatrix_mul_equiv]; simp, by
      have := submatrix_mul_equiv (1 : Matrix (Fin n) (Fin n) A) 1 σ (Equiv.refl _) σ
      simpa using this⟩
theorem mul_permGL {A : Type} [CommRing A] (σ : Equiv.Perm (Fin n)) (g : GL (Fin n) A) (i j) :
    (g * permGL A σ).val i j = g.val i (σ j) := by
  simp [permGL, mul_apply, one_apply]
theorem permGL_inv_mul {A : Type} [CommRing A] (σ : Equiv.Perm (Fin n)) (g : GL (Fin n) A) (i j) :
    ((permGL A σ)⁻¹ * g).val i j = g.val (σ i) j := by
  have : ((permGL A σ)⁻¹).val = (1 : Matrix _ _ A).submatrix σ id := rfl
  rw [Units.val_mul, this]; simp [mul_apply, one_apply]
theorem permGL_mem (σ : Equiv.Perm (Fin n)) : permGL (Fv F v) σ ∈ IntegralGLSubgroup v (Fin n) :=
  mem_integralGLSubgroup.2 ⟨fun _ _ => IsIntegralMatrix₃.one _ _, fun _ _ => IsIntegralMatrix₃.one _ _⟩
theorem col_clear (g : GL (Fin n) (Fv F v)) (r : Fin n) (h : ∀ j < r, ‖g.val r j‖ ≤ ‖g.val r r‖) :
    ∃ k ∈ IntegralGLSubgroup v (Fin n), (∀ j < r, (g * k).val r j = 0) ∧
      ∀ i j, g.val i r = 0 → (g * k).val i j = g.val i j := by
  let c : Fin n → Fv F v := fun j => if j < r then g.val r j / g.val r r else 0
  have hc : ∀ j, ‖c j‖ ≤ 1 := fun j => by
    simp only [c]; split_ifs with hj
    · rw [norm_div]; exact div_le_one_of_le₀ (h j hj) (norm_nonneg _)
    · simp
  let N : Matrix (Fin n) (Fin n) (Fv F v) := of fun a b => if a = r then c b else 0
  have hN : IsIntegralMatrix₃ v N := fun a b => by
    simp only [N, of_apply]; split_ifs; exacts [hc b, by simp]
  have e : ∀ (A : Matrix (Fin n) (Fin n) (Fv F v)) i j, (A * N) i j = A i r * c j := fun A i j => by
    simp [N, mul_apply]
  have hNN : N * N = 0 := by ext i j; rw [e]; simp [N, c]
  refine ⟨⟨1 - N, 1 + N, by simp [mul_add, sub_mul, hNN], by simp [mul_sub, add_mul, hNN]⟩,
    mem_integralGLSubgroup.2 ⟨?_, IsIntegralMatrix₃.one.add hN⟩, fun j hj => ?_, fun i j hi => ?_⟩
  · simpa [sub_eq_add_neg] using IsIntegralMatrix₃.one.add hN.neg
  · simp only [Units.val_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, e, c, if_pos hj]
    by_cases h0 : g.val r r = 0
    · have := h j hj; rw [h0, norm_zero, norm_le_zero_iff] at this; simp [this]
    · field_simp; ring
  · simp [Matrix.mul_sub, e, hi]
theorem exists_upper (g : GL (Fin n) (Fv F v)) (m : ℕ) :
    ∃ k ∈ IntegralGLSubgroup v (Fin n), ∀ i j : Fin n, j < i → n ≤ i + m → (g * k).val i j = 0 := by
  induction m with
  | zero => exact ⟨1, one_mem _, fun i j _ h => absurd i.2 (by omega)⟩
  | succ m ih =>
    obtain ⟨k, hk, H⟩ := ih
    by_cases hm : n ≤ m
    · exact ⟨k, hk, fun i j h _ => H i j h (by omega)⟩
    let r : Fin n := ⟨n - (m + 1), by omega⟩
    have hr : (r : ℕ) = n - (m + 1) := rfl
    obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.Iic r) (fun j => ‖(g * k).val r j‖)
      ⟨r, by simp⟩
    rw [Finset.mem_Iic] at hj0
    have hs : ∀ j ≤ r, Equiv.swap j0 r j ≤ r := fun j hj => by
      rw [Equiv.swap_apply_def]; split_ifs <;> simp [*]
    have hs' : ∀ i j, r < i → j < i → Equiv.swap j0 r j < i := fun i j hi hj => by
      rw [Equiv.swap_apply_def]; split_ifs; exacts [hi, hj0.trans_lt hi, hj]
    obtain ⟨k', hk', h1, h2⟩ := col_clear (g * k * permGL _ (Equiv.swap j0 r)) r fun j hj => by
      rw [mul_permGL, mul_permGL, Equiv.swap_apply_right]
      exact hmax _ (Finset.mem_Iic.2 (hs j hj.le))
    refine ⟨k * permGL _ (Equiv.swap j0 r) * k', mul_mem (mul_mem hk (permGL_mem _)) hk',
      fun i j hij hi => ?_⟩
    rw [← mul_assoc, ← mul_assoc]
    by_cases hir : i = r
    · subst hir; exact h1 j hij
    have hri : r < i := by
      have : (i : ℕ) ≠ r := fun h => hir (Fin.ext h)
      rw [Fin.lt_def]; omega
    have hi' : n ≤ i + m := by rw [Fin.lt_def] at hri; omega
    rw [h2 i j (by rw [mul_permGL]; exact H _ _ (hs' i r hri hri) hi'), mul_permGL]
    exact H _ _ (hs' i j hri hij) hi'
theorem exists_diagonal_eq_uniformizerPow_mul_integral (t : Fin n → (Fv F v)ˣ) : ∃ μ, ∃ k ∈ IntegralGLSubgroup v (Fin n), dg t = tμ n v μ * k := by
  choose μ u hu e using fun i => exists_unif_zpow (t i)
  exact ⟨μ, dg u, diagonal_mem_integralGL_iff.2 hu, by rw [tμ, ← diagonalGL_mul₂]; congr 1; funext i; exact e i⟩
theorem iwasawa_GL (g : GL (Fin n) (Fv F v)) :
    ∃ u μ, ∃ k ∈ IntegralGLSubgroup v (Fin n), UniT u ∧ g = u * tμ n v μ * k := by
  obtain ⟨k, hk, H⟩ := exists_upper g n
  obtain ⟨ν, t, hν, ht, e⟩ := r_split (fun i j h => H i j h (by omega)) (g * k).det_ne_zero
  have hd : t.val = diagonal fun i => t.val i i := by
    ext i j; by_cases h : i = j
    · simp [h]
    · rw [ht i j h, diagonal_apply_ne _ h]
  have h0 : ∀ i, t.val i i ≠ 0 := fun i hi => t.det_ne_zero (by
    rw [hd, det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
  obtain ⟨μ, k', hk', e'⟩ := exists_diagonal_eq_uniformizerPow_mul_integral fun i => Units.mk0 _ (h0 i)
  have e2 : t = tμ n v μ * k' := e' ▸ Units.ext hd
  refine ⟨ν, μ, k' * k⁻¹, mul_mem hk' (inv_mem hk), upperUni_iff.1 hν, ?_⟩
  rw [← mul_assoc, mul_assoc ν, ← e2, Units.ext e, mul_inv_cancel_right]
theorem iwasawaDecompositionGL_holds (F : Type) [Field F] [NumberField F] (n : ℕ) : IwasawaDecompositionGL F n := fun _ g => iwasawa_GL g
theorem norm_det_K {ι : Type} [Fintype ι] [DecidableEq ι] {k : GL ι (Fv F v)} (hk : k ∈ IntegralGLSubgroup v ι) :
    ‖k.val.det‖ = 1 := norm_det_integralGLSubgroup hk
theorem norm_det_tμ (μ : Fin n → ℤ) : ‖(tμ n v μ).val.det‖ = qv v ^ (-∑ i, μ i) := by
  rw [tμ_det, norm_unif_zpow]
theorem iwasawa_le {u u' k k' : GL (Fin n) (Fv F v)} {μ μ' : Fin n → ℤ} (hu : UniT u)
    (hu' : UniT u') (hk : k ∈ IntegralGLSubgroup v (Fin n)) (hk' : k' ∈ IntegralGLSubgroup v (Fin n))
    (e : u * tμ n v μ * k = u' * tμ n v μ' * k') (i) : μ' i ≤ μ i := by
  have e1 : (tμ n v μ')⁻¹ * (u'⁻¹ * u) * tμ n v μ = k' * k⁻¹ := by
    calc _ = (tμ n v μ')⁻¹ * u'⁻¹ * (u * tμ n v μ * k) * k⁻¹ := by group
      _ = _ := by rw [e]; group
  have h1 := (mem_integralGLSubgroup.1 (mul_mem hk' (inv_mem hk))).1 i i
  have h2 := (hu'.inv.mul hu) i i le_rfl
  rw [← e1, ← tμ_neg, Units.val_mul, Units.val_mul, tμ, tμ, diagonalGL_val, diagonalGL_val, mul_diagonal,
    diagonal_mul, h2, one_apply_eq, mul_one, norm_mul, norm_unif_zpow, norm_unif_zpow,
    ← zpow_add₀ (residueCard_ne_zero₄ v), zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)] at h1
  simp only [Pi.neg_apply] at h1; omega
theorem iwasawa_unique {u u' k k' : GL (Fin n) (Fv F v)} {μ μ' : Fin n → ℤ} (hu : UniT u)
    (hu' : UniT u') (hk : k ∈ IntegralGLSubgroup v (Fin n)) (hk' : k' ∈ IntegralGLSubgroup v (Fin n))
    (e : u * tμ n v μ * k = u' * tμ n v μ' * k') : μ = μ' := funext fun i =>
  le_antisymm (iwasawa_le hu' hu hk' hk e.symm i) (iwasawa_le hu hu' hk hk' e i)
theorem norm_tμ_conj (μ : Fin n → ℤ) (u : GL (Fin n) (Fv F v)) (i j) :
    ‖(tμ n v μ * u * (tμ n v μ)⁻¹).val i j‖ = qv v ^ (μ j - μ i) * ‖u.val i j‖ := by
  rw [tμ, diagonalGL_conj_val, ← _root_.zpow_neg, norm_mul, norm_mul, norm_unif_zpow, norm_unif_zpow,
    mul_right_comm, ← zpow_add₀ (residueCard_ne_zero₄ v)]
  congr 2; ring
theorem exists_conj_K {u : GL (Fin n) (Fv F v)} (hu : UniT u) :
    ∃ μ, tμ n v μ * u * (tμ n v μ)⁻¹ ∈ IntegralGLSubgroup v (Fin n) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (matrixEntrySupNorm u.val) (one_lt_residueCard₇ v)
  refine ⟨fun i => -(m * i), mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, by
    rw [tμ, (hu.conj_diagonalGL _).det, norm_one]⟩⟩
  by_cases h : j ≤ i
  · rw [tμ, hu.conj_diagonalGL _ i j h]; exact IsIntegralMatrix₃.one i j
  rw [norm_tμ_conj]
  have h1 : ‖u.val i j‖ ≤ qv v ^ (m : ℤ) := by
    rw [zpow_natCast]
    exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => u.val i j) i)).trans hm.le
  refine (mul_le_mul_of_nonneg_left h1 (zpow_pos (residueCard_pos₃ v) _).le).trans ?_
  rw [← zpow_add₀ (residueCard_ne_zero₄ v), zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)]
  have : ((i : ℕ) : ℤ) + 1 ≤ (j : ℕ) := by rw [not_le, Fin.lt_def] at h; omega
  nlinarith [Int.natCast_nonneg m]
theorem tμ_perm (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    (permGL _ σ)⁻¹ * tμ n v μ * permGL _ σ = tμ n v (μ ∘ σ) := by
  ext i j
  rw [mul_permGL, permGL_inv_mul, tμ, tμ, diagonalGL_val, diagonalGL_val]
  simp [diagonal_apply]
theorem char_K {M : Type*} [CommGroup M] (χ : GL (Fin n) (Fv F v) →* M)
    (h : ∀ k ∈ IntegralGLSubgroup v (Fin n), χ k = 1) {g : GL (Fin n) (Fv F v)} (hg : ‖g.val.det‖ = 1) :
    χ g = 1 := by
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
  obtain ⟨ν, hν⟩ := exists_conj_K hu
  have h1 : χ u = 1 := by simpa using h _ hν
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, hu.det, norm_one,
    norm_det_K hk, norm_det_tμ, one_mul, mul_one,
    zpow_eq_one_iff_right₀ (residueCard_pos₃ v).le (one_lt_residueCard₇ v).ne', neg_eq_zero] at hg
  rw [map_mul, map_mul, h1, h k hk, one_mul, mul_one]
  let φ : (Fin n → ℤ) →+ Additive M := AddMonoidHom.mk' (fun μ => Additive.ofMul (χ (tμ n v μ)))
    fun a b => by rw [tμ_add, map_mul]; rfl
  have h2 : ∀ i j, φ (Pi.single i 1) = φ (Pi.single j 1) := fun i j => by
    have e : (Pi.single i 1 : Fin n → ℤ) = Pi.single j 1 ∘ Equiv.swap i j := by
      funext a; simp [Pi.single_apply, Equiv.swap_apply_eq_iff]
    rw [e]
    change Additive.ofMul (χ _) = Additive.ofMul (χ _)
    rw [← tμ_perm]; simp
  change φ μ = 0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim μ 0, map_zero]
  have e : μ = ∑ i, μ i • Pi.single i 1 := by
    funext a; simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]
  simp only [map_zsmul, fun i => h2 i ⟨0, hn⟩]
  rw [← Finset.sum_smul, hg, zero_smul]
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section gen
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure]
theorem map_eq_of_set (e : V ≃+ V) (he : Continuous e) (he' : Continuous e.symm) {B : Set V}
    (hB : MeasurableSet B) (h0 : μ B ≠ 0) (h1 : μ B ≠ ⊤) {c : ℝ≥0∞} (h : μ (e ⁻¹' B) = c * μ B) :
    μ.map e = c • μ := by
  have := e.isAddHaarMeasure_map μ he he'
  obtain ⟨c', -, e'⟩ := addHaar_eq_smul (μ.map e) μ
  have h2 : (c' : ℝ≥0∞) * μ B = c * μ B := by
    rw [← h, ← map_apply he.measurable hB, e']; simp
  rw [e', ← (ENNReal.mul_left_inj h0 h1).1 h2, ENNReal.smul_def]
theorem integral_of_map {V : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} (e : V ≃ₜ V) {c : ℝ} (hc : 0 ≤ c) (h : μ.map e = ENNReal.ofReal c • μ)
    (f : V → ℂ) : ∫ x, f (e x) ∂μ = c * ∫ x, f x ∂μ := by
  rw [← e.measurableEmbedding.integral_map, h, integral_smul_measure, ENNReal.toReal_ofReal hc,
    Complex.real_smul]
theorem lintegral_of_map {V : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} (e : V ≃ₜ V) {c : ℝ≥0∞} (h : μ.map e = c • μ)
    (f : V → ℝ≥0∞) : ∫⁻ x, f (e x) ∂μ = c * ∫⁻ x, f x ∂μ := by
  rw [← e.measurableEmbedding.lintegral_map, h, lintegral_smul_measure, smul_eq_mul]
theorem integral_char_zero (χ : AddChar V Circle) {B : Set V} {y : V}
    (hB : ∀ x, y + x ∈ B ↔ x ∈ B) (h : χ y ≠ 1) : ∫ x in B, (χ x : ℂ) ∂μ = 0 := by
  have h1 := (measurePreserving_add_left μ y).setIntegral_preimage_emb
    (measurableEmbedding_addLeft y) (fun x => (χ x : ℂ)) B
  have h2 : (fun x => y + x) ⁻¹' B = B := Set.ext hB
  simp only [h2, AddChar.map_add_eq_mul, Circle.coe_mul, integral_const_mul] at h1
  have h3 : (χ y : ℂ) - 1 ≠ 0 := fun e => h (Circle.ext (sub_eq_zero.1 e))
  refine (mul_eq_zero.1 ?_).resolve_left h3
  rw [sub_mul, h1, one_mul, sub_self]
end gen
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem localVolume_spec : (localFieldHaar v).IsAddHaarMeasure ∧ localFieldHaar v {x | ‖x‖ ≤ 1} = 1 :=
  normalizedAddHaar_spec (isCompact_int v) le_rfl (by rw [(isOpen_int v).interior_eq]; exact ⟨0, by simp⟩)
instance vol1_haar : (localFieldHaar v).IsAddHaarMeasure := localVolume_spec.1
theorem localVolume_unitBall : localFieldHaar v {x | ‖x‖ ≤ 1} = 1 := localVolume_spec.2
theorem meas_ball {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (r : ℝ) : MeasurableSet {x : E | ‖x‖ ≤ r} :=
  (isClosed_le continuous_norm continuous_const).measurableSet
theorem addHaar_unitBall_eq_residueCard_mul (μ : Measure (Fv F v)) [μ.IsAddHaarMeasure] :
    μ {x | ‖x‖ ≤ 1} = ENNReal.ofReal (qv v) * μ {x | ‖x‖ ≤ (qv v)⁻¹} := by
  obtain ⟨R, hc, h1, h2, h3⟩ := exists_reps v
  have e : {x : Fv F v | ‖x‖ ≤ 1} = ⋃ r ∈ R, (fun x => -r + x) ⁻¹' {x | ‖x‖ ≤ (qv v)⁻¹} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, ← norm_lt_one_iff, neg_add_eq_sub]
    exact ⟨fun h => let ⟨r, a, b⟩ := h3 x h; ⟨r, a, b⟩, fun ⟨r, a, b⟩ => by
      simpa using norm_add_le_of_le_local b.le (h1 r a)⟩
  rw [e, measure_biUnion_finset]
  · simp only [measure_preimage_add, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, hc]
  · intro r hr r' hr' hne
    refine Set.disjoint_left.2 fun x a b => hne (h2 r hr r' hr' ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← norm_lt_one_iff, neg_add_eq_sub] at a b
    rw [norm_sub_rev] at a
    simpa using norm_add_lt_of_lt_local a b
  · exact fun r _ => (meas_ball _).preimage (measurable_const_add _)
theorem addHaar_ball_residueCard_zpow (μ : Measure (Fv F v)) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ {x | ‖x‖ ≤ qv v ^ k} = ENNReal.ofReal (qv v ^ k) * μ {x | ‖x‖ ≤ 1} := by
  have q := residueCard_pos₃ v
  have step : ∀ k : ℤ, μ {x | ‖x‖ ≤ qv v ^ k} =
      ENNReal.ofReal (qv v) * μ {x | ‖x‖ ≤ qv v ^ (k - 1)} := fun k => by
    let e := DistribMulAction.toAddEquiv (Fv F v) (unif v ^ k)
    have he : Continuous e := continuous_const_smul (unif v ^ k)
    have := e.isAddHaarMeasure_map μ he (continuous_const_smul (unif v ^ k)⁻¹)
    have h := addHaar_unitBall_eq_residueCard_mul (μ.map e)
    rw [map_apply he.measurable (meas_ball _), map_apply he.measurable (meas_ball _)] at h
    have hn : ∀ x, ‖e x‖ = ‖x‖ / qv v ^ k := fun x => by
      change ‖(unif v ^ k).val * x‖ = _
      rw [norm_mul, norm_unif_zpow, _root_.zpow_neg, inv_mul_eq_div]
    convert h using 2
    · ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hn, div_le_one (zpow_pos q k)]
    · congr 1; ext x; simp [hn, div_le_iff₀ (zpow_pos q k), zpow_sub_one₀ q.ne', mul_comm]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [step, add_sub_cancel_right, ih, ← mul_assoc, ← ENNReal.ofReal_mul q.le, zpow_add_one₀ q.ne',
      mul_comm (qv v)]
  | pred k ih =>
    rw [step] at ih
    rw [← ENNReal.mul_right_inj (a := ENNReal.ofReal (qv v)) (by simpa) (by simp), ih, ← mul_assoc,
      ← ENNReal.ofReal_mul q.le, zpow_sub_one₀ q.ne']
    congr 2; field_simp
theorem localVolume_ball (k : ℤ) : localFieldHaar v {x | ‖x‖ ≤ qv v ^ k} = ENNReal.ofReal (qv v ^ k) := by
  rw [addHaar_ball_residueCard_zpow, localVolume_unitBall, mul_one]
theorem localVolume_sphere (k : ℤ) :
    localFieldHaar v {x | ‖x‖ = qv v ^ k} = ENNReal.ofReal (qv v ^ k * (1 - (qv v)⁻¹)) := by
  have e : {x : Fv F v | ‖x‖ = qv v ^ k} = {x | ‖x‖ ≤ qv v ^ k} \ {x | ‖x‖ ≤ qv v ^ (k - 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, ← norm_lt_zpow_iff x (k - 1), sub_add_cancel, not_lt]
    exact le_antisymm_iff
  have s : {x : Fv F v | ‖x‖ ≤ qv v ^ (k - 1)} ⊆ {x | ‖x‖ ≤ qv v ^ k} := fun x hx =>
    le_trans hx (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega))
  rw [e, measure_sdiff s
    (meas_ball _).nullMeasurableSet (by simp [localVolume_ball]), localVolume_ball, localVolume_ball,
    ← ENNReal.ofReal_sub _ (zpow_pos (residueCard_pos₃ v) _).le, zpow_sub_one₀ (residueCard_ne_zero₄ v), mul_sub, mul_one]
theorem addHaar_map_mul_left_local (μ : Measure (Fv F v)) [μ.IsAddHaarMeasure] {a : Fv F v} (ha : a ≠ 0) :
    μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ := by
  obtain ⟨k, hk⟩ := exists_norm_zpow ha
  refine map_eq_of_set μ (DistribMulAction.toAddEquiv (Fv F v) (Units.mk0 a ha))
    (continuous_const_smul (Units.mk0 a ha)) (continuous_const_smul (Units.mk0 a ha)⁻¹) (meas_ball 1)
    ((isOpen_int v).measure_ne_zero μ ⟨0, by simp⟩) (isCompact_int v).measure_lt_top.ne ?_
  rw [hk, ← _root_.zpow_neg, ← addHaar_ball_residueCard_zpow]
  congr 1; ext x
  change ‖a * x‖ ≤ 1 ↔ ‖x‖ ≤ _
  rw [norm_mul, hk, _root_.zpow_neg, ← one_div, le_div_iff₀' (zpow_pos (residueCard_pos₃ v) k)]
theorem integral_comp_mul_left_local (μ : Measure (Fv F v)) [μ.IsAddHaarMeasure] {a : Fv F v} (ha : a ≠ 0)
    (f : Fv F v → ℂ) : ∫ x, f (a * x) ∂μ = (‖a‖⁻¹ : ℝ) * ∫ x, f x ∂μ :=
  integral_of_map (Homeomorph.mulLeft₀ a ha) (by positivity) (addHaar_map_mul_left_local μ ha) f
theorem lintegral_comp_mul_left_local (μ : Measure (Fv F v)) [μ.IsAddHaarMeasure] {a : Fv F v} (ha : a ≠ 0)
    (f : Fv F v → ℝ≥0∞) : ∫⁻ x, f (a * x) ∂μ = ENNReal.ofReal ‖a‖⁻¹ * ∫⁻ x, f x ∂μ :=
  lintegral_of_map (Homeomorph.mulLeft₀ a ha) (addHaar_map_mul_left_local μ ha) f
theorem pi_box {ι : Type} [Fintype ι] (k : ι → ℤ) : Measure.pi (fun _ : ι => localFieldHaar v)
    {x | ∀ i, ‖x i‖ ≤ qv v ^ k i} = ENNReal.ofReal (qv v ^ ∑ i, k i) := by
  have e : {x : ι → Fv F v | ∀ i, ‖x i‖ ≤ qv v ^ k i} =
      Set.univ.pi fun i => {y | ‖y‖ ≤ qv v ^ k i} := by ext; simp
  rw [e, Measure.pi_pi]
  simp only [localVolume_ball]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (zpow_pos (residueCard_pos₃ v) _).le]
  congr 1
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (residueCard_ne_zero₄ v)]
theorem vec_ball_eq {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    {x : ι → Fv F v | ‖x‖ ≤ r} = {x | ∀ i, ‖x i‖ ≤ r} := by
  ext x; exact pi_norm_le_iff_of_nonneg hr
theorem setOf_norm_le_eq_closedBall_vector {ι : Type} [Fintype ι] (r : ℝ) :
    {x : ι → Fv F v | ‖x‖ ≤ r} = Metric.closedBall 0 r := Set.ext fun _ => mem_closedBall_zero_iff.symm
theorem vec_ball_open {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 < r) :
    IsOpen {x : ι → Fv F v | ‖x‖ ≤ r} := by
  rw [setOf_norm_le_eq_closedBall_vector]; exact IsUltrametricDist.isOpen_closedBall _ hr.ne'
theorem vec_ball_compact {ι : Type} [Fintype ι] (r : ℝ) : IsCompact {x : ι → Fv F v | ‖x‖ ≤ r} := by
  rw [setOf_norm_le_eq_closedBall_vector]; exact isCompact_closedBall _ _
theorem vectorVolume_spec : (integralVectorHaar n v).IsAddHaarMeasure ∧ integralVectorHaar n v {x | ‖x‖ ≤ 1} = 1 :=
  normalizedAddHaar_spec (vec_ball_compact 1) le_rfl (by
    rw [(vec_ball_open one_pos).interior_eq]; exact ⟨0, by simp⟩)
instance volO_haar : (integralVectorHaar n v).IsAddHaarMeasure := vectorVolume_spec.1
theorem vectorVolume_unitBall : integralVectorHaar n v {x | ‖x‖ ≤ 1} = 1 := vectorVolume_spec.2
theorem vectorVolume_eq_pi : integralVectorHaar n v = Measure.pi fun _ => localFieldHaar v := by
  have h : Measure.pi (fun _ : Fin n => localFieldHaar v) {x | ‖x‖ ≤ 1} = 1 := by
    simpa [vec_ball_eq] using pi_box (v := v) (fun _ : Fin n => 0)
  exact addHaar_unique _ _ (vectorVolume_unitBall.trans h.symm) (by simp [h]) (by simp [h])
theorem vectorVolume_box (k : Fin n → ℤ) :
    integralVectorHaar n v {x | ∀ i, ‖x i‖ ≤ qv v ^ k i} = ENNReal.ofReal (qv v ^ ∑ i, k i) := by
  rw [vectorVolume_eq_pi, pi_box]
theorem vectorVolume_ball (k : ℤ) : integralVectorHaar n v {x | ‖x‖ ≤ qv v ^ k} = ENNReal.ofReal (qv v ^ (n * k)) := by
  rw [vec_ball_eq (zpow_pos (residueCard_pos₃ v) _).le, vectorVolume_box fun _ => k]; simp
theorem integral_char_ball (μ : Measure (Fv F v)) [μ.IsAddHaarMeasure] (χ : AddChar (Fv F v) Circle)
    {r : ℝ} {y : Fv F v} (hy : ‖y‖ ≤ r) (h : χ y ≠ 1) :
    ∫ x in {x | ‖x‖ ≤ r}, (χ x : ℂ) ∂μ = 0 :=
  integral_char_zero μ χ (fun x => ⟨fun a => by simpa using norm_sub_le_of_le_local a hy, norm_add_le_of_le_local hy⟩) h
theorem integral_char_ball_vec (μ : Measure (Fin n → Fv F v)) [μ.IsAddHaarMeasure]
    (χ : AddChar (Fin n → Fv F v) Circle) {r : ℝ} {y : Fin n → Fv F v} (hy : ‖y‖ ≤ r) (h : χ y ≠ 1) :
    ∫ x in {x | ‖x‖ ≤ r}, (χ x : ℂ) ∂μ = 0 := by
  have a : ∀ x z : Fin n → Fv F v, ‖x‖ ≤ r → ‖z‖ ≤ r → ‖x + z‖ ≤ r := fun x z a b =>
    (IsUltrametricDist.norm_add_le_max x z).trans (max_le a b)
  exact integral_char_zero μ χ (fun x => ⟨fun b => by
    simpa using a _ _ ((norm_neg y).trans_le hy) b, a _ _ hy⟩) h
theorem char_triv' (χ : AddChar (Fv F v) Circle) (hc : Continuous χ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x, ‖x‖ ≤ η → χ x = 1 := by
  have h0 : Continuous fun x => (χ x : ℂ) := continuous_subtype_val.comp hc
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (h0.continuousAt (x := 0)) 1 one_pos
  refine ⟨δ / 2, by positivity, fun x hx => Circle.ext (no_small (Circle.norm_coe _) fun k => ?_)⟩
  have h1 : ‖k • x‖ ≤ ‖x‖ := IsUltrametricDist.norm_nsmul_le x k
  have := @h (k • x) (by rw [dist_zero_right]; linarith)
  rwa [AddChar.map_nsmul_eq_pow, AddChar.map_zero_eq_one, dist_eq_norm, Circle.coe_pow,
    Circle.coe_one] at this
theorem exists_conductor (χ : AddChar (Fv F v) Circle) (hc : Continuous χ) (h : χ ≠ 1) :
    ∃ c : ℤ, (∀ x, ‖x‖ ≤ qv v ^ c → χ x = 1) ∧ ∃ x, ‖x‖ ≤ qv v ^ (c + 1) ∧ χ x ≠ 1 := by
  obtain ⟨η, hη, h1⟩ := char_triv' χ hc
  obtain ⟨y, hy⟩ : ∃ y, χ y ≠ 1 := by
    by_contra! e; exact h (AddChar.ext _ _ e)
  obtain ⟨k, hk⟩ := exists_norm_zpow (x := y) (by rintro rfl; simp at hy)
  obtain ⟨j, hj, -⟩ := exists_mem_Ico_zpow hη (one_lt_residueCard₇ v)
  obtain ⟨c, h2, h3⟩ := Int.exists_greatest_of_bdd (P := fun c => ∀ x, ‖x‖ ≤ qv v ^ c → χ x = 1)
    ⟨k, fun c hc => by
      by_contra! e
      exact hy (hc y (hk ▸ zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le e.le))⟩
    ⟨j, fun x hx => h1 x (hx.trans hj)⟩
  refine ⟨c, h2, ?_⟩
  by_contra! e
  have := h3 _ e; omega
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem gl_scale {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (T : GL (Fin n) (Fv F v) → V →+ V)
    (hc : ∀ g, Continuous (T g)) (h1 : ∀ x, T 1 x = x) (hm : ∀ g h x, T (g * h) x = T g (T h x))
    {B : Set V} (hB : MeasurableSet B) (b0 : μ B ≠ 0) (b1 : μ B ≠ ⊤)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ x ∈ B, T k x ∈ B) (d : ℤ)
    (hd : μ (T (tμ n v fun _ => 1) ⁻¹' B) = ENNReal.ofReal (qv v ^ (n * d)) * μ B)
    (g : GL (Fin n) (Fv F v)) : μ.map (T g) = ENNReal.ofReal (‖g.val.det‖ ^ d)⁻¹ • μ := by
  let e : GL (Fin n) (Fv F v) → V ≃+ V := fun g =>
    { toFun := T g, invFun := T g⁻¹, map_add' := map_add _
      left_inv := fun x => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun x => by rw [← hm, mul_inv_cancel, h1] }
  have H : ∀ g, ∃ c : ℝ≥0, c ≠ 0 ∧ μ.map (T g) = c • μ := fun g =>
    have := (e g).isAddHaarMeasure_map μ (hc g) (hc g⁻¹)
    addHaar_eq_smul (μ.map (e g)) μ
  choose c c0 hcμ using H
  have key : ∀ g, μ (T g ⁻¹' B) = c g * μ B := fun g => by
    rw [← map_apply (hc g).measurable hB, hcμ]; simp
  have inj : ∀ {a b : ℝ≥0∞}, a * μ B = b * μ B → a = b := (ENNReal.mul_left_inj b0 b1).1
  have cm : ∀ g h, c (g * h) = c g * c h := fun g h => by
    have : T (g * h) ⁻¹' B = T h ⁻¹' (T g ⁻¹' B) := by ext; simp [hm]
    have e1 := key (g * h)
    rw [this, ← map_apply (hc h).measurable ((hc g).measurable hB), hcμ, Measure.smul_apply, key,
      ENNReal.smul_def, smul_eq_mul, ← mul_assoc] at e1
    rw [mul_comm]; exact_mod_cast (inj e1).symm
  have cK : ∀ k ∈ IntegralGLSubgroup v (Fin n), c k = 1 := fun k hk => by
    have : T k ⁻¹' B = B := Set.ext fun x => ⟨fun h => by
      have := hK _ (inv_mem hk) _ h
      rwa [← hm, inv_mul_cancel, h1] at this, hK k hk x⟩
    have e1 := key k
    rw [this] at e1
    exact_mod_cast inj (e1.symm.trans (one_mul _).symm)
  let χ0 : GL (Fin n) (Fv F v) →* ℝ :=
    { toFun := fun g => c g * ‖g.val.det‖ ^ d
      map_one' := by simp [cK 1 (one_mem _)]
      map_mul' := fun g h => by simp [cm, mul_zpow]; ring }
  have hp : ∀ g, 0 < ‖(g : GL (Fin n) (Fv F v)).val.det‖ := fun g => norm_pos_iff.2 g.det_ne_zero
  have χK : ∀ k ∈ IntegralGLSubgroup v (Fin n), χ0.toHomUnits k = 1 := fun k hk => Units.ext (by
    change (c k : ℝ) * _ = 1
    simp [cK k hk, norm_det_K hk])
  have χz : χ0 (tμ n v fun _ => 1) = 1 := by
    have e1 := inj ((key _).symm.trans hd)
    have e2 : (c (tμ n v fun _ => 1) : ℝ) = qv v ^ (n * d) := by
      rw [← ENNReal.coe_toReal, e1, ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le]
    change (c _ : ℝ) * _ = 1
    rw [e2, norm_det_tμ, ← _root_.zpow_mul, ← zpow_add₀ (residueCard_ne_zero₄ v)]; simp
  have χ1 : χ0 g = 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show g = 1 from Units.ext (Subsingleton.elim _ _), map_one]
    obtain ⟨k, hk⟩ := exists_norm_zpow g.det_ne_zero
    have e1 := char_K χ0.toHomUnits χK (g := g ^ n * (tμ n v fun _ => 1) ^ k) (by
      have e2 : ∀ g : GL (Fin n) (Fv F v), g.val.det = (GeneralLinearGroup.det g).val := fun _ => rfl
      rw [e2, map_mul, map_pow, map_zpow, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_zpow_eq_zpow_val, ← e2, ← e2, norm_mul, norm_pow, norm_zpow, hk, norm_det_tμ,
        ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ (residueCard_ne_zero₄ v)]
      simp [mul_comm])
    have e3 : χ0.toHomUnits (tμ n v fun _ => 1) = 1 := Units.ext χz
    rw [map_mul, map_zpow, e3, _root_.one_zpow, mul_one, map_pow] at e1
    have e4 : χ0 g ^ n = 1 := congrArg Units.val e1
    exact (pow_eq_one_iff_of_nonneg (mul_nonneg (c g).2 (zpow_pos (hp g) _).le) hn.ne').1 e4
  rw [hcμ, ← eq_inv_of_mul_eq_one_left χ1, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def]
theorem norm_vecMul_le {ι κ : Type} [Fintype ι] [Fintype κ] {a : Matrix ι κ (Fv F v)} (ha : IsIntegralMatrix₃ v a)
    (x : ι → Fv F v) : ‖x ᵥ* a‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_sum_le_of_le_local _ _ (norm_nonneg _) fun i _ => by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (ha i j)).trans (norm_le_pi_norm x i)
theorem vec_ball (μ : Measure (Fin n → Fv F v)) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ {x | ‖x‖ ≤ qv v ^ k} = ENNReal.ofReal (qv v ^ (n * k)) * μ {x | ‖x‖ ≤ 1} := by
  obtain ⟨c, -, rfl⟩ := addHaar_eq_smul μ (integralVectorHaar n v)
  rw [Measure.smul_apply, Measure.smul_apply, vectorVolume_ball, vectorVolume_unitBall, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
theorem vec_map_vecMul (μ : Measure (Fin n → Fv F v)) [μ.IsAddHaarMeasure] (a : GL (Fin n) (Fv F v)) :
    μ.map (· ᵥ* a.val) = ENNReal.ofReal ‖a.val.det‖⁻¹ • μ := by
  have := gl_scale μ (fun g => (vecMulLinear (g⁻¹).val).toAddMonoidHom)
    (fun g => continuous_id.matrix_vecMul continuous_const) (fun x => by simp)
    (fun g h x => by simp [-coe_units_inv]) (meas_ball 1)
    ((vec_ball_open one_pos).measure_ne_zero μ ⟨0, by simp⟩) (vec_ball_compact 1).measure_lt_top.ne
    (fun k hk x hx => (norm_vecMul_le (mem_integralGLSubgroup.1 hk).2 x).trans hx) (-1) (by
      rw [← vec_ball]; congr 1; ext x
      have e : x ᵥ* ((tμ n v fun _ => 1)⁻¹).val = (unif v ^ (-1 : ℤ)).val • x := by
        rw [← tμ_neg, tμ, diagonalGL_val]; ext i; simp [vecMul_diagonal, mul_comm]
      change ‖x ᵥ* _‖ ≤ 1 ↔ ‖x‖ ≤ _
      rw [e, norm_smul, norm_unif_zpow, neg_neg, zpow_one, _root_.zpow_neg_one, ← one_div,
        le_div_iff₀' (residueCard_pos₃ v)]) a⁻¹
  have e : ‖(a⁻¹).val.det‖ ^ (-1 : ℤ) = ‖a.val.det‖⁻¹⁻¹ := by simp
  rw [e, inv_inv a, inv_inv] at this
  exact this
def vecMulH (a : GL (Fin n) (Fv F v)) : (Fin n → Fv F v) ≃ₜ (Fin n → Fv F v) where
  toFun x := x ᵥ* a.val
  invFun x := x ᵥ* (a⁻¹).val
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_id.matrix_vecMul continuous_const
  continuous_invFun := continuous_id.matrix_vecMul continuous_const
theorem vec_integral_vecMul (μ : Measure (Fin n → Fv F v)) [μ.IsAddHaarMeasure]
    (a : GL (Fin n) (Fv F v)) (f : (Fin n → Fv F v) → ℂ) :
    ∫ x, f (x ᵥ* a.val) ∂μ = (‖a.val.det‖⁻¹ : ℝ) * ∫ x, f x ∂μ :=
  integral_of_map (vecMulH a) (by positivity) (vec_map_vecMul μ a) f
theorem vec_lintegral_vecMul (μ : Measure (Fin n → Fv F v)) [μ.IsAddHaarMeasure]
    (a : GL (Fin n) (Fv F v)) (f : (Fin n → Fv F v) → ℝ≥0∞) :
    ∫⁻ x, f (x ᵥ* a.val) ∂μ = ENNReal.ofReal ‖a.val.det‖⁻¹ * ∫⁻ x, f x ∂μ :=
  lintegral_of_map (vecMulH a) (vec_map_vecMul μ a) f
def symmetricCoordEquiv (n : ℕ) (A : Type) [CommRing A] : (Sym2 (Fin n) → A) ≃+ Sym n A where
  toFun f := ⟨of fun i j => f s(i, j), IsSymm.ext fun i j => by simp [Sym2.eq_swap]⟩
  invFun b := Sym2.lift ⟨fun i j => b.1 i j, fun i j => (IsSymm.apply b.2 i j).symm⟩
  left_inv f := by funext p; induction p using Sym2.ind; rfl
  right_inv b := rfl
  map_add' _ _ := rfl
theorem symmetricCoordEquiv_apply {A : Type} [CommRing A] (f : Sym2 (Fin n) → A) (i j) :
    (symmetricCoordEquiv n A f).1 i j = f s(i, j) := rfl
theorem continuous_symmetricCoordEquiv {A : Type} [CommRing A] [TopologicalSpace A] : Continuous (symmetricCoordEquiv n A) :=
  Continuous.subtype_mk (continuous_matrix fun i j => continuous_apply s(i, j)) _
theorem continuous_symmetricCoordEquiv_symm {A : Type} [CommRing A] [TopologicalSpace A] : Continuous (symmetricCoordEquiv n A).symm :=
  continuous_pi fun p => by
    induction p using Sym2.ind with
    | h i j => exact continuous_subtype_val.matrix_elem i j
theorem map_symmetricCoordEquiv_pi_ball (k : ℤ) : (Measure.pi fun _ => localFieldHaar v).map (symmetricCoordEquiv n (Fv F v))
    {b | ∀ i j, ‖b.1 i j‖ ≤ qv v ^ k} = ENNReal.ofReal (qv v ^ ((n * (n + 1) / 2 : ℕ) * k)) := by
  have hm : MeasurableSet {b : Sym n (Fv F v) | ∀ i j, ‖b.1 i j‖ ≤ qv v ^ k} := by
    simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (continuous_subtype_val.matrix_elem i j).norm continuous_const).measurableSet
  have e : symmetricCoordEquiv n (Fv F v) ⁻¹' {b | ∀ i j, ‖b.1 i j‖ ≤ qv v ^ k} = {x | ∀ p, ‖x p‖ ≤ qv v ^ k} :=
    Set.ext fun x => ⟨fun h p => Sym2.ind (fun i j => h i j) p, fun h i j => h _⟩
  rw [map_apply continuous_symmetricCoordEquiv.measurable hm, e, pi_box fun _ => k]
  simp [Sym2.card, Nat.choose_two_right, mul_comm]
theorem symmetricVolume_eq_map_pi : volU n v = (Measure.pi fun _ => localFieldHaar v).map (symmetricCoordEquiv n (Fv F v)) := by
  have := (symmetricCoordEquiv n (Fv F v)).isAddHaarMeasure_map (Measure.pi fun _ => localFieldHaar v) continuous_symmetricCoordEquiv continuous_symmetricCoordEquiv_symm
  have h : (Measure.pi fun _ => localFieldHaar v).map (symmetricCoordEquiv n (Fv F v)) {b | IsIntegralMatrix₃ v b.1} = 1 := by
    have := map_symmetricCoordEquiv_pi_ball (n := n) (v := v) 0
    rwa [mul_zero, zpow_zero, ENNReal.ofReal_one] at this
  exact addHaar_unique _ _ (symmetricVolume_integral_eq_one.trans h.symm) (by simp [h]) (by simp [h])
theorem symmetricVolume_ball (k : ℤ) : volU n v {b | ∀ i j, ‖b.1 i j‖ ≤ qv v ^ k} =
    ENNReal.ofReal (qv v ^ ((n * (n + 1) / 2 : ℕ) * k)) := by rw [symmetricVolume_eq_map_pi, map_symmetricCoordEquiv_pi_ball]
theorem continuous_symmetricCongruence (a : Matrix (Fin n) (Fin n) (Fv F v)) : Continuous (symCongruence a) :=
  Continuous.subtype_mk ((continuous_const.matrix_mul continuous_subtype_val).matrix_mul
    continuous_const) _
theorem addHaar_map_symmetricCongruence (μ : Measure (Sym n (Fv F v))) [μ.IsAddHaarMeasure] (a : GL (Fin n) (Fv F v)) :
    μ.map (symCongruence a.val) = ENNReal.ofReal (‖a.val.det‖ ^ (n + 1))⁻¹ • μ := by
  have := gl_scale μ (fun g => AddMonoidHom.mk' (symCongruence g.val) fun b b' => Subtype.ext (by
      simp [Matrix.mul_add, Matrix.add_mul]))
    (fun g => continuous_symmetricCongruence _) (fun x => Subtype.ext (by simp))
    (fun g h x => by simp [symCongruence_symCongruence]) symInt_open.measurableSet
    (symInt_open.measure_ne_zero μ ⟨0, fun i j => by simp⟩) symInt_compact.measure_lt_top.ne
    (fun k hk x hx => ((mem_integralGLSubgroup.1 hk).1.mul hx).mul (mem_integralGLSubgroup.1 hk).1.transpose) (n + 1) (by
      obtain ⟨c, -, rfl⟩ := addHaar_eq_smul μ (volU n v)
      have e : symCongruence (tμ n v fun _ => 1).val ⁻¹' {b | IsIntegralMatrix₃ v b.1} =
          {b | ∀ i j, ‖b.1 i j‖ ≤ qv v ^ (2 : ℤ)} := by
        ext b
        refine forall₂_congr fun i j => ?_
        have q := residueCard_pos₃ v
        rw [symCongruence_val, tμ, diagonalGL_val, diagonal_transpose, mul_diagonal, diagonal_mul, norm_mul, norm_mul,
          norm_unif_zpow, mul_right_comm, ← zpow_add₀ q.ne', ← neg_add, _root_.zpow_neg,
          inv_mul_le_iff₀ (zpow_pos q _), mul_one, one_add_one_eq_two]
      have e2 : ((n * (n + 1) / 2 : ℕ) : ℤ) * 2 = n * (n + 1) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
      simp only [AddMonoidHom.mk'_apply, Measure.smul_apply, symmetricVolume_integral_eq_one]
      change c • volU n v (symCongruence _ ⁻¹' _) = _
      rw [e, symmetricVolume_ball, e2]; simp [ENNReal.smul_def, mul_comm]) a
  rw [← zpow_natCast]; push_cast; exact this
def symCongruenceHomeomorph (a : GL (Fin n) (Fv F v)) : Sym n (Fv F v) ≃ₜ Sym n (Fv F v) where
  toFun := symCongruence a.val
  invFun := symCongruence (a⁻¹).val
  left_inv b := by rw [symCongruence_symCongruence]; exact Subtype.ext (by simp)
  right_inv b := by rw [symCongruence_symCongruence]; exact Subtype.ext (by simp)
  continuous_toFun := continuous_symmetricCongruence _
  continuous_invFun := continuous_symmetricCongruence _
theorem integral_comp_symmetricCongruence (μ : Measure (Sym n (Fv F v))) [μ.IsAddHaarMeasure]
    (a : GL (Fin n) (Fv F v)) (f : Sym n (Fv F v) → ℂ) :
    ∫ b, f (symCongruence a.val b) ∂μ = ((‖a.val.det‖ ^ (n + 1))⁻¹ : ℝ) * ∫ b, f b ∂μ :=
  integral_of_map (symCongruenceHomeomorph a) (by positivity) (addHaar_map_symmetricCongruence μ a) f
theorem lintegral_comp_symmetricCongruence (μ : Measure (Sym n (Fv F v))) [μ.IsAddHaarMeasure]
    (a : GL (Fin n) (Fv F v)) (f : Sym n (Fv F v) → ℝ≥0∞) :
    ∫⁻ b, f (symCongruence a.val b) ∂μ = ENNReal.ofReal (‖a.val.det‖ ^ (n + 1))⁻¹ * ∫⁻ b, f b ∂μ :=
  lintegral_of_map (symCongruenceHomeomorph a) (addHaar_map_symmetricCongruence μ a) f
end SymplecticTransfer
end
end
