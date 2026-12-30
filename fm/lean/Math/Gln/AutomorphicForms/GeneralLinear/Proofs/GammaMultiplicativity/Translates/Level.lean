import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.TranslatesLocalWhittaker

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
    rw [this]; simp [zpow_neg]
  have hq := q_gt v
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hq)
  exact ⟨ϖ.val ^ N, pow_ne_zero _ ϖ.ne_zero, by rw [norm_pow, hn]; exact hN.le⟩

theorem adic_norm_sum_le_of_le (hbas : AdelicAnalysis.St_bas) {k : Type} [Field k] [NumberField k] (v : Pl k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖f i‖ ≤ B) :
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
  apply adic_norm_sum_le_of_le hbas v _ _ _ (by positivity)
  intro c _
  rw [norm_mul]
  apply mul_le_mul _ (hY c j) (norm_nonneg _) (by positivity)
  rw [Matrix.mul_apply]
  apply adic_norm_sum_le_of_le hbas v _ _ _ (by positivity)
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

theorem level (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (t : v.adicCompletion k) (ht : t ≠ 0) (μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ) :
    ∃ t', t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ ∀ w, IsCongruenceRightInvariant v t w → IsCongruenceRightInvariant v t' (act μ w) := by
  choose δ hδ hc using fun y => conj hbas hcmp v t ht y
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ y ∈ μ.support, δ₀ ≤ δ y := by
    by_cases hne : μ.support.Nonempty
    · exact ⟨μ.support.inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun y _ => hδ y, fun y hy => Finset.inf'_le _ hy⟩
    · exact ⟨1, one_pos, fun y hy => absurd ⟨y, hy⟩ hne⟩
  obtain ⟨s, hs0, hs⟩ := small hbas v (min δ₀ ‖t‖) (lt_min hδ₀ (norm_pos_iff.mpr ht))
  refine ⟨s, hs0, le_trans hs (min_le_right _ _), fun w hw κ hκ hk g => ?_⟩
  unfold act
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨h1, h2⟩ := hc y κ hκ fun a b => le_trans (hk a b) (le_trans hs (le_trans (min_le_left _ _) (hle y hy)))
  have e : g * κ * y = g * y * (y⁻¹ * κ * y) := by group
  simp only
  rw [e, hw _ h1 h2]

theorem one_le_localMatrixSize {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) : 1 ≤ localMatrixSize v x := le_max_left _ _

theorem norm_val_le_localMatrixSize {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (a b : Fin n) : ‖x.val a b‖ ≤ localMatrixSize v x :=
  le_trans (norm_le_pi_norm (fun p : Fin n × Fin n => x.val p.1 p.2) (a, b)) (le_trans (le_max_left _ _) (le_max_right _ _))

theorem norm_inv_le_localMatrixSize {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (a b : Fin n) : ‖x.inv a b‖ ≤ localMatrixSize v x :=
  le_trans (norm_le_pi_norm (fun p : Fin n × Fin n => x.inv p.1 p.2) (a, b)) (le_trans (le_max_right _ _) (le_max_right _ _))

theorem localMatrixSize_mul_le (hbas : AdelicAnalysis.St_bas) {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (g x : GL (Fin n) (v.adicCompletion k)) : localMatrixSize v (g * x) ≤ localMatrixSize v g * localMatrixSize v x := by
  have h1 := one_le_localMatrixSize v g
  have h2 := one_le_localMatrixSize v x
  have hp : 0 ≤ localMatrixSize v g * localMatrixSize v x := by positivity
  conv_lhs => unfold localMatrixSize
  refine max_le (by nlinarith) (max_le ?_ ?_)
  · rw [pi_norm_le_iff_of_nonneg hp]
    rintro ⟨a, b⟩
    show ‖(g.val * x.val) a b‖ ≤ _
    rw [Matrix.mul_apply]
    apply adic_norm_sum_le_of_le hbas v _ _ _ hp
    intro c _
    rw [norm_mul]
    exact mul_le_mul (norm_val_le_localMatrixSize v g a c) (norm_val_le_localMatrixSize v x c b) (norm_nonneg _) (by linarith)
  · rw [pi_norm_le_iff_of_nonneg hp]
    rintro ⟨a, b⟩
    show ‖(x.inv * g.inv) a b‖ ≤ _
    rw [Matrix.mul_apply]
    apply adic_norm_sum_le_of_le hbas v _ _ _ hp
    intro c _
    rw [norm_mul, mul_comm (localMatrixSize v g)]
    exact mul_le_mul (norm_inv_le_localMatrixSize v x a c) (norm_inv_le_localMatrixSize v g c b) (norm_nonneg _) (by linarith)

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → ReductionTheory.St_mat → TranslatesPreserveLocalWhittaker := by
  intro hcmp hbas _ k _ _ u n c t w μ ht
  refine ⟨fun hW y g hy => ?_, fun hM => ?_, fun hS => ?_⟩
  · unfold act Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    show μ x * w (y * g * x) = _ * (μ x * w (g * x))
    rw [mul_assoc y g x, hW y _ hy]; ring
  · obtain ⟨C, r, hC⟩ := hM
    refine ⟨∑ x ∈ μ.support, ‖μ x‖ * (|C| * localMatrixSize u x ^ r), r, fun g => ?_⟩
    unfold act Finsupp.sum
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h0 : 0 ≤ localMatrixSize u (g * x) := le_trans zero_le_one (one_le_localMatrixSize u _)
    calc ‖w (g * x)‖ ≤ C * localMatrixSize u (g * x) ^ r := hC _
      _ ≤ |C| * localMatrixSize u (g * x) ^ r := by gcongr; exact le_abs_self C
      _ ≤ |C| * (localMatrixSize u g * localMatrixSize u x) ^ r := by gcongr; exact localMatrixSize_mul_le hbas u g x
      _ = |C| * localMatrixSize u x ^ r * localMatrixSize u g ^ r := by rw [mul_pow]; ring
  · obtain ⟨t', h1, h2, h3⟩ := level hbas hcmp u t ht μ
    exact ⟨t', h1, h2, h3 w hS⟩

end GeneralLinearForms.Proofs₂.TranslatesLocalWhittaker
