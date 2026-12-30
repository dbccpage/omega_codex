import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GaugeBounds.IdeleSize

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DiagonalHeightBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.IdeleLogNorm

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

open scoped Matrix.Norms.Operator
open GeneralLinearForms.GodementJacquet.AdelicHeight

theorem diagonalUnits_mul₄ {R : Type} [CommRing R] (s t : Fin m → Rˣ) : dg (s * t) = dg s * dg t := by
  ext a b; simp only [dg, Units.val_mul, Matrix.diagonal_mul_diagonal]; rfl

theorem diagonalUnits_one {R : Type} [CommRing R] : dg (1 : Fin m → Rˣ) = 1 := Units.ext (by simp [dg])

theorem szv_localComponent_diagonal_le_sz (v : Pl k) (β : (Ad k)ˣ) (s : Fin m → (Ad k)ˣ) (hs : ∀ i, s i = β ∨ s i = 1) : localMatrixSize v (gv v (dg s)) ≤ sz v β := by
  have h0 : 0 ≤ sz v β := zero_le_one.trans (one_le_sz v β)
  rw [localMatrixSize_eq_max]
  refine max_le (one_le_sz v β) (max_le ((entrySupNorm_le_iff h0).2 fun a b => ?_) ((entrySupNorm_le_iff h0).2 fun a b => ?_))
  · show ‖pv v (diagonal (fun i => (s i : Ad k)) a b)‖ ≤ _
    by_cases h : a = b
    · subst h
      rw [diagonal_apply_eq]
      rcases hs a with e | e <;> rw [e]
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · rw [Units.val_one, map_one, norm_one]; exact one_le_sz v β
    · rw [diagonal_apply_ne _ h, map_zero, norm_zero]; exact h0
  · show ‖pv v (diagonal (fun i => ((s i)⁻¹ : (Ad k)ˣ).val) a b)‖ ≤ _
    by_cases h : a = b
    · subst h
      rw [diagonal_apply_eq]
      rcases hs a with e | e <;> rw [e]
      · exact (le_max_right _ _).trans (le_max_right _ _)
      · rw [inv_one, Units.val_one, map_one, norm_one]; exact one_le_sz v β
    · rw [diagonal_apply_ne _ h, map_zero, norm_zero]; exact h0

theorem one_step (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hl : IdeleLogNormProperties k) (M β : (Ad k)ˣ) (hM : IsIntegralAdele₂ (M.val * β.val)) (s : Fin m → (Ad k)ˣ) (hs : ∀ i, s i = β ∨ s i = 1) :
    hh (dg s : G k m) ≤ 3 * (∏ᶠ v, sz v M) * (∏ᶠ v, sz v M ^ 2) *
      ((1 + ‖pinf β.val‖) ^ (2 * Module.finrank ℚ k + 1) * Real.exp (-((2 : ℕ) : ℝ) * ln β)) := by
  obtain ⟨i1, i2, i3⟩ := idele_size_le hb hl M β hM
  have hE : Real.exp (-((2 : ℕ) : ℝ) * ln β) = Real.exp (-ln β) * Real.exp (-ln β) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (∏ᶠ v, sz v M) * (1 + ‖pinf β.val‖) ^ Module.finrank ℚ k * Real.exp (-ln β) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + ‖pinf β.val‖ := ⟨_, rfl⟩
  have X1 : 1 ≤ X := by rw [hX]; linarith [norm_nonneg (pinf β.val)]
  rw [← hZ] at i1 i2
  have hnm : ConverseTheoremPreliminaries.nm (glInfiniteComponent (dg s : G k m)) ≤ X + Z := by
    show ‖(glInfiniteComponent (dg s : G k m)).val‖ + ‖(glInfiniteComponent (dg s : G k m)).inv‖ ≤ _
    rw [ginf_dg_val_eq_diagonal, ginf_dg_inv_eq_diagonal]
    refine add_le_add (op_diag _ X (by linarith) fun i => ?_) (op_diag _ Z (by linarith) fun i => ?_)
    · rcases hs i with e | e <;> rw [e]
      · rw [hX]; linarith
      · rw [Units.val_one, map_one]; exact norm_one_mixedSpace_le.trans X1
    · rcases hs i with e | e <;> rw [e]
      · exact i1
      · rw [inv_one, Units.val_one, map_one]; exact norm_one_mixedSpace_le.trans i2
  have hP : FiniteHeight₃ (dg s : G k m) ≤ ∏ᶠ v, sz v β := by
    have := fp_le (GeneralLinearForms.GodementJacquet.AdelicHeight.fin_supp hc (dg s : G k m)) (Filter.eventually_cofinite.mp (sz_ae hb β)) (h := fun _ => 1) (by simp)
      (fun v => zero_le_one.trans (one_le_localMatrixSize₂ v _)) fun v => by rw [mul_one]; exact szv_localComponent_diagonal_le_sz v β s hs
    rwa [finprod_one, mul_one] at this
  have h3 : 1 + (X + Z) ≤ 3 * (X * Z) := by nlinarith [mul_nonneg (sub_nonneg.2 X1) (sub_nonneg.2 i2)]
  rw [adelicHeight_eq_mul_finiteHeight, hE]
  calc (1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent (dg s : G k m))) * FiniteHeight₃ (dg s : G k m)
      ≤ (3 * (X * Z)) * ((∏ᶠ v, sz v M ^ 2) * (1 + ‖pinf β.val‖) ^ Module.finrank ℚ k * Real.exp (-ln β)) :=
        mul_le_mul ((add_le_add_right hnm 1).trans h3) (hP.trans i3) (GeneralLinearForms.GodementJacquet.AdelicHeight.P_nonneg hc _) (by positivity)
    _ = _ := by rw [hZ, hX]; ring

theorem prod_telescope_ite {U : Type} [CommGroup U] (τ : ℕ → U) (i n : ℕ) :
    ∏ j ∈ Finset.range n, (if i ≤ j then τ j * (τ (j + 1))⁻¹ else 1) = if i < n then τ i * (τ n)⁻¹ else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    rcases lt_trichotomy i n with h | h | h
    · rw [if_pos h, if_pos h.le, if_pos (h.trans (Nat.lt_succ_self n))]
      group
    · subst h
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), one_mul]

theorem torus_entry_eq_prod_roots (t : Fin m → (Ad k)ˣ) (i : Fin m) : t i = ∏ j : Fin m, (if i ≤ j then rt t j else 1) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → (Ad k)ˣ, τ = fun n => if h : n < m then t ⟨n, h⟩ else 1 := ⟨_, rfl⟩
  have h1 : ∀ j : Fin m, (if i ≤ j then rt t j else 1) = (fun j : ℕ => if i.val ≤ j then τ j * (τ (j + 1))⁻¹ else 1) j.val := by
    intro j
    have e : rt t j = τ j.val * (τ (j.val + 1))⁻¹ := by
      rw [hτ]; unfold rt; simp [j.2]
    rw [e]; rfl
  rw [Finset.prod_congr rfl fun j _ => h1 j, Fin.prod_univ_eq_prod_range (fun j : ℕ => if i.val ≤ j then τ j * (τ (j + 1))⁻¹ else 1) m, prod_telescope_ite, if_pos i.2, hτ]
  simp [i.2]

theorem hprod (ht : AdelicHeightRules k m) {ι : Type} (S : Finset ι) (s : ι → Fin m → (Ad k)ˣ) :
    hh (dg (∏ j ∈ S, s j) : G k m) ≤ hh (1 : G k m) * ∏ j ∈ S, hh (dg (s j) : G k m) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, diagonalUnits_one, mul_one]
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, diagonalUnits_mul₄]
    refine ((ht.one _).2.2.2 _).trans ((mul_le_mul_of_nonneg_left ih (zero_le_one.trans (ht.one _).1)).trans (le_of_eq ?_))
    ring

theorem main : AdelicAnalysis.St_cmp → ReductionTheory.St_mat → AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → GodementJacquet.St_ht → DiagonalElementHeightBound := by
  intro hc _ hb hl ht k _ _ m
  refine ⟨2 * Module.finrank ℚ k + 1, 2, fun M => ⟨hh (1 : G k m) * (3 * (∏ᶠ v, sz v M) * (∏ᶠ v, sz v M ^ 2)) ^ m, fun t hM => ?_⟩⟩
  have e : t = ∏ j : Fin m, (fun i : Fin m => if i ≤ j then rt t j else 1) := by
    funext i
    rw [Finset.prod_apply]
    exact torus_entry_eq_prod_roots t i
  have h1 := hprod (ht k m) Finset.univ (fun j : Fin m => fun i : Fin m => if i ≤ j then rt t j else 1)
  rw [← e] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans ((ht k m).one _).1)
  have h2 : (3 * (∏ᶠ v, sz v M) * (∏ᶠ v, sz v M ^ 2)) ^ m = ∏ _j : Fin m, (3 * (∏ᶠ v, sz v M) * (∏ᶠ v, sz v M ^ 2)) := by simp
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => zero_le_one.trans ((ht k m).one _).1) fun j _ => ?_
  exact one_step (hb k) (hc k m) (hl k) M (rt t j) (hM j) _ fun i => by
    by_cases h : i ≤ j
    · left; simp [h]
    · right; simp [h]

end GeneralLinearForms.Proofs₂.DiagonalHeightBound
