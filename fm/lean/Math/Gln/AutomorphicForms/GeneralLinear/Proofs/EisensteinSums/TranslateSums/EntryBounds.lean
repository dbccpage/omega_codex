import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffFiniteExpansion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastEntryBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem entry_le (A : Matrix (Fin n) (Fin n) (EE k)) (a b : Fin n) : ‖A a b‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A a b‖₊ ≤ ∑ j, ‖A a j‖₊ := Finset.single_le_sum (f := fun j => ‖A a j‖₊) (fun _ _ => zero_le) (Finset.mem_univ b)
  have h2 : ∑ j, ‖A a j‖₊ ≤ (Finset.univ).sup fun i => ∑ j, ‖A i j‖₊ :=
    Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ a)
  exact_mod_cast h1.trans h2

theorem inv_bd (p : GL (Fin n) (EE k)) (hp : ‖p.val - 1‖ ≤ 1 / 2) :
    ‖(p⁻¹).val‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ := by
  have e : (p⁻¹).val = 1 - (p.val - 1) * (p⁻¹).val := by
    rw [Matrix.sub_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]; abel
  have h1 : ‖(p⁻¹).val‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2 * ‖(p⁻¹).val‖ := by
    calc ‖(p⁻¹).val‖ = ‖1 - (p.val - 1) * (p⁻¹).val‖ := by rw [← e]
      _ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + ‖(p.val - 1) * (p⁻¹).val‖ := norm_sub_le _ _
      _ ≤ _ := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  linarith

theorem val_bd (p : GL (Fin n) (EE k)) (hp : ‖p.val - 1‖ ≤ 1 / 2) : ‖p.val‖ ≤ 1 / 2 + ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ := by
  have := norm_add_le (p.val - 1) 1
  rw [sub_add_cancel] at this
  linarith

theorem norm_sum_le_of_entry_bound (hb : AdeleComponentProperties k) (v : Pl k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (((hb.nrm v (f a)).2.2 _).2) (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem integralAdele_mul {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x * y) := fun v => by
  rw [map_mul, norm_mul]; exact mul_le_one₀ (hx v) (norm_nonneg _) (hy v)

theorem integralAdele_natCast (hb : AdeleComponentProperties k) (N : ℕ) : IsIntegralAdele₂ (N : Ad k) := fun v => by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, map_add, map_one]
    exact (((hb.nrm v _).2.2 _).2).trans (max_le ih (by simp))

theorem den_fin (hb : AdeleComponentProperties k) {ι : Type} (s : Finset ι) (f : ι → Ad k) : ∃ N : ℕ, N ≠ 0 ∧ ∀ i ∈ s, IsIntegralAdele₂ ((N : Ad k) * f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨N, N0, hN⟩ := ih
    obtain ⟨N', N0', hN'⟩ := hb.den (f a)
    refine ⟨N * N', mul_ne_zero N0 N0', fun i hi => ?_⟩
    rw [Nat.cast_mul]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_assoc]; exact integralAdele_mul (integralAdele_natCast hb N) hN'
    · rw [mul_comm (N : Ad k), mul_assoc]; exact integralAdele_mul (integralAdele_natCast hb N') (hN i hi)

theorem mod_ex (hb : AdeleComponentProperties k) {ι : Type} [Fintype ι] (f : ι → Ad k) : ∃ M : (Ad k)ˣ, IsIntegralAdele₂ M.val ∧ ∀ i, IsIntegralAdele₂ (M.val * f i) := by
  obtain ⟨N, N0, hN⟩ := den_fin hb Finset.univ f
  have e : (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 (N : k) (by exact_mod_cast N0))).val = (N : Ad k) := by
    simp
  exact ⟨_, by rw [e]; exact integralAdele_natCast hb N, fun i => by rw [e]; exact hN i (Finset.mem_univ i)⟩

theorem exists_idele_of_local_units (hb : AdeleComponentProperties k) (f : ∀ v : Pl k, (v.adicCompletion k)ˣ) (h : ∀ᶠ v in cofinite, ‖(f v).val‖ ≤ 1 ∧ ‖((f v)⁻¹).val‖ ≤ 1) :
    ∃ t : (Ad k)ˣ, Units.map pinf.toMonoidHom t = 1 ∧ ∀ v, Units.map (pv v).toMonoidHom t = f v := by
  obtain ⟨τ, τ0, τ1⟩ := hb.ex 1 (fun v => (f v).val) (h.mono fun v hv => hv.1)
  obtain ⟨σ, σ0, σ1⟩ := hb.ex 1 (fun v => ((f v)⁻¹).val) (h.mono fun v hv => hv.2)
  exact ⟨⟨τ, σ, hb.ext _ _ (by simp [τ0, σ0]) fun v => by rw [map_mul, τ1, σ1, map_one, Units.mul_inv],
    hb.ext _ _ (by simp [τ0, σ0]) fun v => by rw [map_mul, τ1, σ1, map_one, Units.inv_mul]⟩, Units.ext τ0, fun v => Units.ext (τ1 v)⟩

theorem map_root₃ {R R' : Type} [CommRing R] [CommRing R'] (f : Rˣ →* R'ˣ) (t : Fin n → Rˣ) (i : Fin n) : f (rt t i) = rt (fun j => f (t j)) i := by
  unfold rt
  split_ifs <;> simp

theorem root_one₂ {R : Type} [CommRing R] (i : Fin n) : rt (fun _ : Fin n => (1 : Rˣ)) i = 1 := by
  unfold rt; simp

theorem diagonal_one₂ {R : Type} [CommRing R] : (dg (fun _ : Fin n => (1 : Rˣ)) : GL (Fin n) R) = 1 := by
  apply Units.ext; simp [dg]

theorem last_entry {R : Type} [CommRing R] (A x y κ : GL (Fin (m + 1)) R) (t : Fin (m + 1) → Rˣ)
    (hA : ∀ j, A.val (Fin.last m) j = if Fin.last m = j then 1 else 0) (uy : Uni y) (e : A * x = y * dg t * κ) :
    (t (Fin.last m)).val = ∑ j, x.val (Fin.last m) j * κ.inv j (Fin.last m) := by
  have e2 : A * x * κ⁻¹ = y * dg t := by rw [e]; group
  have e3 := congrArg (fun g : GL (Fin (m + 1)) R => g.val (Fin.last m) (Fin.last m)) e2
  simp only [Units.val_mul] at e3
  rw [Matrix.mul_apply] at e3
  have r : (y.val * (dg t).val) (Fin.last m) (Fin.last m) = (t (Fin.last m)).val := by
    show (y.val * Matrix.diagonal fun i => (t i).val) _ _ = _
    rw [Matrix.mul_diagonal, uy _ _ le_rfl, if_pos rfl, one_mul]
  rw [r] at e3
  rw [← e3]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Matrix.mul_apply]
  simp [hA]

end GeneralLinearForms.Proofs₂.LastEntryBound
