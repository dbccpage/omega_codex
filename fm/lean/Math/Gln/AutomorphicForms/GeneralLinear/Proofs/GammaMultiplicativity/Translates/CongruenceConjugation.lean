import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdentityCharacterSums
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Evaluation.TwistInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalCutoff.Superdiagonal

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.LocalRayVector (cont_act inv_act moderateGrowth_act₂)

namespace GeneralLinearForms.Proofs₂.TranslateCongruenceConjugation

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem unif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h : Valued.v (π : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  have h0 : (π : v.adicCompletion k) ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  exact ⟨Units.mk0 _ h0, h⟩

theorem small (hbas : AdelicAnalysis.St_bas) {k : Type} [Field k] [NumberField k] (v : Pl k) (δ : ℝ) (hδ : 0 < δ) : ∃ s : v.adicCompletion k, s ≠ 0 ∧ ‖s‖ ≤ δ := by
  obtain ⟨ϖ, hϖ⟩ := unif v
  have hn : ‖ϖ.val‖ = (q v)⁻¹ := by
    have := (((hbas k).nrm v ϖ.val).2.1 1).mp hϖ
    rw [this]; simp [_root_.zpow_neg]
  have hq := q_gt v
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hq)
  exact ⟨ϖ.val ^ N, pow_ne_zero _ ϖ.ne_zero, by rw [norm_pow, hn]; exact hN.le⟩

theorem norm_sum_le_of_forall_le_adic (hbas : AdelicAnalysis.St_bas) {k : Type} [Field k] [NumberField k] (v : Pl k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (((hbas k).nrm v (f a)).2.2 _).2 (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem one_norm {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ 1 := by
  by_cases h : a = b
  · subst h; rw [Matrix.one_apply_eq, norm_one]
  · rw [Matrix.one_apply_ne h, norm_zero]; exact zero_le_one

theorem tri (hbas : AdelicAnalysis.St_bas) {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (a x y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hX : ∀ i j, ‖X i j‖ ≤ x) (hY : ∀ i j, ‖Y i j‖ ≤ y) (i j : Fin n) : ‖(A * X * Y) i j‖ ≤ a * x * y := by
  rw [Matrix.mul_apply]
  apply norm_sum_le_of_forall_le_adic hbas v _ _ _ (by positivity)
  intro c _
  rw [norm_mul]
  apply mul_le_mul _ (hY c j) (norm_nonneg _) (by positivity)
  rw [Matrix.mul_apply]
  apply norm_sum_le_of_forall_le_adic hbas v _ _ _ (by positivity)
  intro d _
  rw [norm_mul]
  exact mul_le_mul (hA i d) (hX d c) (norm_nonneg _) ha

theorem conj (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (t : v.adicCompletion k) (ht : t ≠ 0) (y : GL (Fin n) (v.adicCompletion k)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ ∈ KO v n, (∀ a b, ‖(κ.val - 1) a b‖ ≤ δ) → y⁻¹ * κ * y ∈ KO v n ∧ ∀ a b, ‖((y⁻¹ * κ * y).val - 1) a b‖ ≤ ‖t‖ := by
  obtain ⟨C, hC1, hCv, hCi⟩ : ∃ C : ℝ, 1 ≤ C ∧ (∀ i j, ‖y.val i j‖ ≤ C) ∧ ∀ i j, ‖(y⁻¹).val i j‖ ≤ C := by
    refine ⟨1 + ∑ i, ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖), ?_, ?_, ?_⟩
    · have : 0 ≤ ∑ i, ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖) := by positivity
      linarith
    · intro i j
      have h1 : ‖y.val i j‖ + ‖(y⁻¹).val i j‖ ≤ ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖) := Finset.single_le_sum (f := fun j => ‖y.val i j‖ + ‖(y⁻¹).val i j‖) (fun _ _ => by positivity) (Finset.mem_univ j)
      have h2 : ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖) ≤ ∑ i, ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖) := Finset.single_le_sum (f := fun i => ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖)) (fun _ _ => by positivity) (Finset.mem_univ i)
      linarith [norm_nonneg ((y⁻¹).val i j)]
    · intro i j
      have h1 : ‖y.val i j‖ + ‖(y⁻¹).val i j‖ ≤ ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖) := Finset.single_le_sum (f := fun j => ‖y.val i j‖ + ‖(y⁻¹).val i j‖) (fun _ _ => by positivity) (Finset.mem_univ j)
      have h2 : ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖) ≤ ∑ i, ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖) := Finset.single_le_sum (f := fun i => ∑ j, (‖y.val i j‖ + ‖(y⁻¹).val i j‖)) (fun _ _ => by positivity) (Finset.mem_univ i)
      linarith [norm_nonneg (y.val i j)]
  have hC0 : 0 < C := by linarith
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht
  refine ⟨min 1 ‖t‖ / (C * C), div_pos (lt_min one_pos htp) (by positivity), fun κ hκ hk => ?_⟩
  have hko := (hcmp k n).ko v
  have bound : ∀ Z : Matrix (Fin n) (Fin n) (v.adicCompletion k), (∀ a b, ‖Z a b‖ ≤ min 1 ‖t‖ / (C * C)) → ∀ a b, ‖((y⁻¹).val * Z * y.val) a b‖ ≤ min 1 ‖t‖ := by
    intro Z hZ a b
    have := tri hbas v (y⁻¹).val Z y.val C (min 1 ‖t‖ / (C * C)) C hC0.le (by positivity) hC0.le hCi hZ hCv a b
    calc _ ≤ C * (min 1 ‖t‖ / (C * C)) * C := this
      _ = min 1 ‖t‖ := by field_simp
  have e1 : (y⁻¹ * κ * y).val - 1 = (y⁻¹).val * (κ.val - 1) * y.val := by
    have : (y⁻¹).val * y.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, this]
  have hki : ∀ a b, ‖((κ⁻¹).val - 1) a b‖ ≤ min 1 ‖t‖ / (C * C) := by
    intro a b
    have e : (κ⁻¹).val - 1 = (κ⁻¹).val * (1 - κ.val) * 1 := by
      have : (κ⁻¹).val * κ.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, this]
    rw [e]
    have := tri hbas v (κ⁻¹).val (1 - κ.val) 1 1 (min 1 ‖t‖ / (C * C)) 1 zero_le_one (by positivity) zero_le_one (fun i j => ((hko κ).mp hκ i j).2)
      (fun i j => by rw [← norm_neg]; simpa using hk i j) (fun i j => one_norm v i j) a b
    simpa using this
  have e2 : ((y⁻¹ * κ * y)⁻¹).val - 1 = (y⁻¹).val * ((κ⁻¹).val - 1) * y.val := by
    have : (y⁻¹).val * y.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have e3 : (y⁻¹ * κ * y)⁻¹ = y⁻¹ * κ⁻¹ * y := by group
    rw [e3]
    simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, this]
  have one_le : ∀ (Z : Matrix (Fin n) (Fin n) (v.adicCompletion k)), (∀ a b, ‖(Z - 1) a b‖ ≤ min 1 ‖t‖) → ∀ a b, ‖Z a b‖ ≤ 1 := by
    intro Z hZ a b
    have : Z a b = (Z - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
    rw [this]
    refine le_trans (((hbas k).nrm v _).2.2 _).2 (max_le (le_trans (hZ a b) (min_le_left _ _)) (one_norm v a b))
  have b1 : ∀ a b, ‖((y⁻¹ * κ * y).val - 1) a b‖ ≤ min 1 ‖t‖ := fun a b => by rw [e1]; exact bound _ hk a b
  have b2 : ∀ a b, ‖(((y⁻¹ * κ * y)⁻¹).val - 1) a b‖ ≤ min 1 ‖t‖ := fun a b => by rw [e2]; exact bound _ hki a b
  exact ⟨(hko _).mpr fun a b => ⟨one_le _ b1 a b, one_le _ b2 a b⟩, fun a b => le_trans (b1 a b) (min_le_right _ _)⟩

theorem main : SymmetricFunctions.St_cos → AdelicAnalysis.St_cmp → RecurrencesAndSeparation.CoefficientTranslationLinearity → AdelicAnalysis.St_bas → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → EisensteinSums.MirabolicCoefficientProperties → LocalOperatorPreservesFactorisation := by
  intro hcos hcmp hcoL hbas _ hmat _ hht _ k _ _ _ v n c S a Φ w κ μ hv hAA hFk hne
  have hC := hcmp k n
  obtain ⟨r, hMG⟩ := hAA.mg
  have a1 : ∀ (A : G k n → ℂ) h, act (μ.mapDomain (finitePlaceEmbedding v)) A h = μ.sum fun x cx => cx * A (h * finitePlaceEmbedding v x) := by
    intro A h; unfold act; rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  have hW : ∀ h, co c 0 (act (μ.mapDomain (finitePlaceEmbedding v)) Φ) h = act μ w (gv v h) * κ h := by
    intro h
    rw [hcoL k n c 0 _ _ hMG.1, a1]
    show _ = (μ.sum fun x cx => cx * w (gv v h * x)) * κ h
    unfold Finsupp.sum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    beta_reduce
    rw [hFk.1, hFk.2, map_mul, (hC.jF v x).2.1]; ring
  have hk1 : κ 1 ≠ 0 := by
    have h0 := hFk.1 1
    intro h
    rw [h, mul_zero] at h0
    exact hAA.one h0
  refine ⟨⟨⟨r, moderateGrowth_act₂ (hht k n) _ hMG⟩, inv_act _ hAA.inv, fun z => ?_, ?_, fun u hu => ⟨?_, (hAA.sat u hu).2⟩, ?_⟩, hW, hFk.2⟩
  · obtain ⟨e, he⟩ := hAA.cen z
    refine ⟨e, fun g => ?_⟩
    rw [a1, a1]
    unfold Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    beta_reduce
    rw [mul_assoc (blockScalarDiagonal n z), he]; ring
  · obtain ⟨M, hMd, hLev⟩ := hAA.lev
    have hMv : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
    choose δ hδ hcj using fun y => conj hbas hcmp v (pv v M.val) hMv y
    obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ y ∈ μ.support, δ₀ ≤ δ y := by
      by_cases hne : μ.support.Nonempty
      · exact ⟨μ.support.inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun y _ => hδ y, fun y hy => Finset.inf'_le _ hy⟩
      · exact ⟨1, one_pos, fun y hy => absurd ⟨y, hy⟩ hne⟩
    have hMp : 0 < ‖pv v M.val‖ := norm_pos_iff.mpr hMv
    obtain ⟨s, hs0, hs⟩ := small hbas v (min 1 (δ₀ / ‖pv v M.val‖)) (lt_min one_pos (div_pos hδ₀ hMp))
    obtain ⟨I, hI1, hI2, hI3⟩ := GeneralLinearForms.Proofs₂.CutoffVectorConstruction.exists_idele_supported_at hcmp hmat v (Units.mk0 s hs0)
    have hs1 : ‖s‖ ≤ 1 := le_trans hs (min_le_left _ _)
    have hpv : ∀ u, ‖pv u (M * I).val‖ ≤ ‖pv u M.val‖ := by
      intro u
      rw [Units.val_mul, map_mul, norm_mul]
      by_cases hu : u = v
      · subst hu; rw [hI2]; exact mul_le_of_le_one_right (norm_nonneg _) hs1
      · rw [hI3 u hu, norm_one, mul_one]
    refine ⟨M * I, ⟨by rw [Units.val_mul, map_mul, hMd.1, hI1, mul_one], fun u => le_trans (hpv u) (hMd.2.1 u), fun u hu => ?_⟩, fun y g hy => ?_⟩
    · have huv : u ≠ v := fun e => hu (by rw [e]; exact_mod_cast hv)
      rw [Units.val_mul, map_mul, hI3 u huv, mul_one]; exact hMd.2.2 u hu
    · rw [a1, a1]
      refine Finsupp.sum_congr fun x hx => ?_
      have e : g * y * finitePlaceEmbedding v x = g * finitePlaceEmbedding v x * ((finitePlaceEmbedding v x)⁻¹ * y * finitePlaceEmbedding v x) := by group
      rw [e, hLev]
      refine ⟨?_, fun u hu => absurd (Set.mem_univ u) hu, fun u => ?_⟩
      · rw [map_mul, map_mul, map_inv, (hC.jF v x).1, inv_one, one_mul, mul_one]; exact hy.1
      · rw [map_mul, map_mul, map_inv]
        by_cases hu : u = v
        · subst hu
          rw [(hC.jF u x).2.1]
          refine hcj x _ (hy.2.2 u).1 fun a b => le_trans ((hy.2.2 u).2 a b) ?_
          rw [Units.val_mul, map_mul, norm_mul, hI2]
          have h1 : ‖s‖ ≤ δ₀ / ‖pv u M.val‖ := le_trans hs (min_le_right _ _)
          rw [le_div_iff₀ hMp] at h1
          show ‖pv u M.val‖ * ‖s‖ ≤ _
          linarith [hle x hx, mul_comm ‖s‖ ‖pv u M.val‖]
        · rw [(hC.jF v x).2.2 u hu, inv_one, one_mul, mul_one]
          exact ⟨(hy.2.2 u).1, fun a b => le_trans ((hy.2.2 u).2 a b) (hpv u)⟩
  · refine GeneralLinearForms.Proofs₂.GammaGlobalIntegralEvaluation.sat_act hcmp hcos _ (fun y hy => ?_) (hAA.sat u hu).1
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    exact (hC.jF v x).2.2 u fun e => hu (by rw [e]; exact hv)
  · rw [hW, map_one]
    exact mul_ne_zero hne hk1

end GeneralLinearForms.Proofs₂.TranslateCongruenceConjugation
