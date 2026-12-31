import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalCompactOpenSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem sq_add (a b : kv v) (c : ℝ) (ha : ‖a‖ ^ 2 ≤ c) (hb : ‖b‖ ^ 2 ≤ c) : ‖a + b‖ ^ 2 ≤ c := by
  rcases le_max_iff.1 (IsUltrametricDist.norm_add_le_max a b) with h | h
  · exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ha
  · exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hb

theorem sq_sum {ι : Type*} (s : Finset ι) (f : ι → kv v) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ^ 2 ≤ c) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact sq_add _ _ c (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable (hq : 1 < q v) {θ r r' : ℤ} {A B : SpinorMatrix (kv v) n}
include hq

theorem qp (e : ℤ) : 0 < q v ^ e := zpow_pos (by linarith) e
theorem qmono {a b : ℤ} (h : a ≤ b) : q v ^ a ≤ q v ^ b := zpow_le_zpow_right₀ hq.le h
theorem residueCard_zpow_add (a b : ℤ) : q v ^ (a + b) = q v ^ a * q v ^ b := zpow_add₀ (by linarith) a b
theorem qle {a b : ℤ} (h : q v ^ a ≤ q v ^ b) : a ≤ b := (zpow_le_zpow_iff_right₀ hq).1 h

theorem bd_zero : bd θ r (0 : SpinorMatrix (kv v) n) := fun I J => by simpa using (qp hq _).le
theorem bd_add (hA : bd θ r A) (hB : bd θ r B) : bd θ r (A + B) := fun I J => sq_add _ _ _ (hA I J) (hB I J)
omit hq in
theorem bd_neg (hA : bd θ r A) : bd θ r (-A) := fun I J => by simpa using hA I J
theorem bd_sub (hA : bd θ r A) (hB : bd θ r B) : bd θ r (A - B) := by
  rw [sub_eq_add_neg]; exact bd_add hq hA (bd_neg hB)
theorem bd_sum {ι : Type*} (s : Finset ι) (f : ι → SpinorMatrix (kv v) n) (h : ∀ i ∈ s, bd θ r (f i)) : bd θ r (∑ i ∈ s, f i) := fun I J => by
  rw [Matrix.sum_apply]
  exact sq_sum s _ _ (qp hq _).le fun i hi => h i hi I J
theorem bd_mul (hA : bd θ r A) (hB : bd θ r' B) : bd θ (r + r') (A * B) := fun I J => by
  rw [Matrix.mul_apply]
  refine sq_sum _ _ _ (qp hq _).le fun c _ => ?_
  obtain ⟨K, rfl⟩ := (ix n).surjective c
  rw [norm_mul, mul_pow]
  calc _ ≤ q v ^ (θ * ((K.card : ℤ) - I.card) - r) * q v ^ (θ * ((J.card : ℤ) - K.card) - r') :=
        mul_le_mul (hA I K) (hB K J) (by positivity) (qp hq _).le
    _ = _ := by rw [← residueCard_zpow_add hq]; congr 1; ring
theorem bd_one : bd θ 0 (1 : SpinorMatrix (kv v) n) := fun I J => by
  by_cases h : I = J
  · subst h; simp
  · rw [Matrix.one_apply_ne (fun e => h ((ix n).injective e))]; simpa using (qp hq _).le
theorem bd_smul (c : kv v) (s : ℤ) (hc : ‖c‖ ^ 2 ≤ q v ^ (-s)) (hA : bd θ r A) : bd θ (r + s) (c • A) := fun I J => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  calc _ ≤ q v ^ (-s) * q v ^ (θ * ((J.card : ℤ) - I.card) - r) := mul_le_mul hc (hA I J) (by positivity) (qp hq _).le
    _ = _ := by rw [← residueCard_zpow_add hq]; congr 1; ring
theorem bd_f (i : Fin n) : bd θ θ (fM (kv v) i) := fun I J => by
  simp only [fM, of_apply, Equiv.symm_apply_apply]
  split_ifs with h
  · rw [h.2, Finset.card_insert_of_notMem h.1]
    simp
  · simpa using (qp hq _).le
theorem bd_e (i : Fin n) : bd θ (-θ) (eM (kv v) i) := fun I J => by
  have := bd_f hq (θ := θ) i J I
  rw [eM, Matrix.transpose_apply]
  simp only [fM, of_apply, Equiv.symm_apply_apply]
  split_ifs with h
  · rw [h.2, Finset.card_insert_of_notMem h.1]
    simp
  · simpa using (qp hq _).le
theorem bd_p : bd θ 0 (pM (kv v) n) := fun I J => by
  by_cases h : I = J
  · subst h; simp [pM]
  · rw [pM, Matrix.diagonal_apply_ne _ (fun e => h ((ix n).injective e))]; simpa using (qp hq _).le
theorem bd_list (L : List (SpinorMatrix (kv v) n)) (h : ∀ A ∈ L, bd θ 0 A) : bd θ 0 L.prod := by
  induction L with
  | nil => exact bd_one hq
  | cons a L ih =>
    rw [List.prod_cons]
    have := bd_mul hq (h a (List.mem_cons_self)) (ih fun A hA => h A (List.mem_cons_of_mem _ hA))
    simpa using this

end GeneralLinearForms.Proofs₂.SphericalCompactOpenSets
