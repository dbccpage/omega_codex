import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LogNormFinite

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.IdeleLogNorm

theorem norm_perm_sign_smul {R : Type} [NormedCommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : R) :
    ‖Equiv.Perm.sign σ • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem det_le_gen {R : Type} [NormedCommRing R] {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) R) (C : ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ C) : ‖M.det‖ ≤ n.factorial * C ^ n := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hσ : ∀ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ C ^ n := by
    intro σ
    rw [norm_perm_sign_smul]
    refine (Finset.norm_prod_le' _ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _).trans ?_
    calc ∏ i, ‖M (σ i) i‖ ≤ ∏ _i : Fin n, C := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = C ^ n := by simp
  calc ∑ σ, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ ∑ _σ : Equiv.Perm (Fin n), C ^ n :=
        Finset.sum_le_sum fun σ _ => hσ σ
    _ = n.factorial * C ^ n := by simp [Finset.card_univ, Fintype.card_perm]

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_sum_adicCompletion_le (hb : AdeleComponentProperties k) (v : Pl k) {ι : Type} (t : Finset ι) (f : ι → v.adicCompletion k) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i ∈ t, ‖f i‖ ≤ C) : ‖∑ i ∈ t, f i‖ ≤ C := by
  induction t using Finset.induction_on with
  | empty => simpa using hC
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hb.nrm v (f a)).2.2 _).2.trans (max_le (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem det_le_fin (hb : AdeleComponentProperties k) (v : Pl k) (x : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i j, ‖x i j‖ ≤ C) : ‖x.det‖ ≤ C ^ n := by
  rw [Matrix.det_apply]
  apply norm_sum_adicCompletion_le hb v _ _ _ (pow_nonneg hC n)
  intro σ _
  rw [norm_perm_sign_smul, norm_prod]
  calc ∏ i, ‖x (σ i) i‖ ≤ ∏ _i : Fin n, C := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
    _ = C ^ n := by simp

theorem entry_le (A : Matrix (Fin n) (Fin n) (EE k)) (i j : Fin n) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ j', ‖A i j'‖₊ :=
    Finset.single_le_sum (f := fun j' => ‖A i j'‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ j', ‖A i j'‖₊ ≤ Finset.univ.sup (fun i => ∑ j', ‖A i j'‖₊) :=
    Finset.le_sup (f := fun i => ∑ j', ‖A i j'‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

theorem localMatrixSize_ge_one (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : 1 ≤ localMatrixSize v x := le_max_left _ _

theorem norm_entry_le_localMatrixSize₃ (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) (i j : Fin n) : ‖x.val i j‖ ≤ localMatrixSize v x :=
  (norm_le_pi_norm (fun p : Fin n × Fin n => x.val p.1 p.2) (i, j)).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem norm_inv_entry_le_localMatrixSize₃ (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) (i j : Fin n) : ‖x.inv i j‖ ≤ localMatrixSize v x :=
  (norm_le_pi_norm (fun p : Fin n × Fin n => x.inv p.1 p.2) (i, j)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem hasFiniteMulSupport_localMatrixSize (hb : AdeleComponentProperties k) (g : G k n) : Function.HasFiniteMulSupport fun v : Pl k => localMatrixSize v (gv v g) := by
  have h : ∀ᶠ v in cofinite, ∀ p : Fin n × Fin n, ‖pv v (g.val p.1 p.2)‖ ≤ 1 ∧ ‖pv v (g.inv p.1 p.2)‖ ≤ 1 := by
    rw [Filter.eventually_all]
    intro p
    exact (hb.ae _).and (hb.ae _)
  apply Filter.eventually_cofinite.mp
  filter_upwards [h] with v hv
  unfold localMatrixSize
  have h1 : ‖fun p : Fin n × Fin n => (gv v g).val p.1 p.2‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => (hv p).1
  have h2 : ‖fun p : Fin n × Fin n => (gv v g).inv p.1 p.2‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => (hv p).2
  exact le_antisymm (max_le le_rfl (max_le h1 h2)) (le_max_left _ _)

theorem ln_le_log_of_local_bounds (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) (B : ℝ) (s : Pl k → ℝ) (hs : Function.HasFiniteMulSupport s)
    (hB : ‖pinf a.val‖ ≤ B) (hv : ∀ v, ‖pv v a.val‖ ≤ s v) :
    ln a ≤ Real.log (B ^ Module.finrank ℚ k * ∏ᶠ v, s v) := by
  unfold ln
  apply Real.log_le_log (mul_pos (nrm_pos a) (fp_pos hb a))
  have hS1 : Function.mulSupport (fun v : Pl k => ‖pv v a.val‖) ⊆
      ↑((fin_supp hb a).toFinset ∪ Set.Finite.toFinset (s := Function.mulSupport s) hs) := fun v hv' =>
    Finset.mem_coe.2 (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hv'))
  have hS2 : Function.mulSupport s ⊆
      ↑((fin_supp hb a).toFinset ∪ Set.Finite.toFinset (s := Function.mulSupport s) hs) := fun v hv' =>
    Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hv'))
  apply mul_le_mul
  · exact (nrm_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hB _)
  · rw [finprod_eq_prod_of_mulSupport_subset _ hS1, finprod_eq_prod_of_mulSupport_subset _ hS2]
    exact Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => hv v
  · exact (fp_pos hb a).le
  · exact pow_nonneg ((norm_nonneg _).trans hB) _

theorem ideleLogNorm_one₂ (L : IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have := L.mul 1 1
  rw [mul_one] at this
  linarith

theorem ideleLogNorm_inv₂ (L : IdeleLogNormProperties k) (a : (Ad k)ˣ) : ln a⁻¹ = - ln a := by
  have := L.mul a a⁻¹
  rw [mul_inv_cancel, ideleLogNorm_one₂ L] at this
  linarith

end GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant
