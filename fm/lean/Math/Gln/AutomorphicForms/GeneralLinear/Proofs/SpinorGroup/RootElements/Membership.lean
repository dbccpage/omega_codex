import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.RootElements.Algebra

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

set_option linter.unusedSimpArgs false
noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorCoroots
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem un_val_of_isUnit {A : SpinorMatrix R n} (h : IsUnit A) : (un A).val = A := by simp [un, h]

theorem lc_add (γ : Fin n → SpinorMatrix R n) (x x' : Fin n → R) : lc γ (x + x') = lc γ x + lc γ x' := by
  simp [lc, add_smul, Finset.sum_add_distrib]

theorem lc_zero (γ : Fin n → SpinorMatrix R n) : lc γ (0 : Fin n → R) = 0 := by simp [lc]

theorem lc_single (γ : Fin n → SpinorMatrix R n) (i : Fin n) (r : R) : lc γ (Pi.single i r) = r • γ i := by
  simp [lc, Pi.single_apply, ite_smul, Finset.sum_ite_eq]

theorem lc_anti (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) (g : SpinorMatrix R n) (c : Fin n → R)
    (h : ∀ i, γ i * g + g * γ i = c i • 1) : lc γ x * g + g * lc γ x = (∑ i, x i * c i) • 1 := by
  simp only [lc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← smul_add, h,
    smul_smul, Finset.sum_smul]

theorem ga_mul_self_eq_zero (hR : Rel R n) (a : Fin n × Bool) : ga R a * ga R a = 0 := by
  obtain ⟨i, b⟩ := a
  cases b
  · simpa [ga] using (hR.ee i i).2
  · simpa [ga] using (hR.ff i i).2

theorem generator_anticomm (hR : Rel R n) (a c : Fin n × Bool) (h : c.1 ≠ a.1) : ga R a * ga R c + ga R c * ga R a = 0 := by
  obtain ⟨i, b⟩ := a
  obtain ⟨j, b'⟩ := c
  have h' : j ≠ i := h
  cases b <;> cases b'
  · simpa [ga] using (hR.ee i j).1
  · simpa [ga, h'.symm] using hR.ef i j
  · have := hR.ef j i
    rw [add_comm] at this
    simpa [ga, h'] using this
  · simpa [ga] using (hR.ff i j).1

theorem ga_anticomm_pM (hR : Rel R n) (a : Fin n × Bool) : ga R a * pM R n + pM R n * ga R a = 0 := by
  obtain ⟨i, b⟩ := a
  cases b
  · simp [ga, (hR.pm.2 i).1]
  · simp [ga, (hR.pm.2 i).2]

theorem anti (hR : Rel R n) (x y : Fin n → R) (t : R) (a : Fin n × Bool) :
    (lc (eM R) x + lc (fM R) y + t • pM R n) * ga R a + ga R a * (lc (eM R) x + lc (fM R) y + t • pM R n) =
      (if a.2 then x a.1 else y a.1) • 1 := by
  have h3 := ga_anticomm_pM hR a
  obtain ⟨i, b⟩ := a
  cases b
  · have h1 := lc_anti (eM R) x (eM R i) (fun _ => 0) (fun k => by simp [(hR.ee k i).1])
    have h2 := lc_anti (fM R) y (eM R i) (fun k => if k = i then 1 else 0) (fun k => by
      rw [add_comm, hR.ef]; simp only [eq_comm]; split_ifs <;> simp)
    simp only [mul_zero, Finset.sum_const_zero, zero_smul, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h1 h2
    simp only [ga, Bool.false_eq_true, if_false] at h3 ⊢
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) h1 + h2 + t • h3
  · have h1 := lc_anti (eM R) x (fM R i) (fun k => if k = i then 1 else 0) (fun k => by
      rw [hR.ef]; split_ifs <;> simp)
    have h2 := lc_anti (fM R) y (fM R i) (fun _ => 0) (fun k => by simp [(hR.ff k i).1])
    simp only [mul_zero, Finset.sum_const_zero, zero_smul, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h1 h2
    simp only [ga, if_true] at h3 ⊢
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) h1 + h2 + t • h3

theorem antiP (hR : Rel R n) (x y : Fin n → R) (t : R) :
    (lc (eM R) x + lc (fM R) y + t • pM R n) * pM R n + pM R n * (lc (eM R) x + lc (fM R) y + t • pM R n) =
      (2 * t) • 1 := by
  have h1 := lc_anti (eM R) x (pM R n) (fun _ => 0) (fun k => by simp [(hR.pm.2 k).1])
  have h2 := lc_anti (fM R) y (pM R n) (fun _ => 0) (fun k => by simp [(hR.pm.2 k).2])
  simp only [mul_zero, Finset.sum_const_zero, zero_smul] at h1 h2
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hR.pm.1]
  linear_combination (norm := module) h1 + h2

theorem inV_add_smul_generator {A : SpinorMatrix R n} (h : InV d A) (a : Fin n × Bool) (r : R) : InV d (A + r • ga R a) := by
  obtain ⟨x, y, t, rfl, ht⟩ := h
  obtain ⟨i, b⟩ := a
  cases b
  · refine ⟨x + Pi.single i r, y, t, ?_, ht⟩
    rw [lc_add, lc_single]; simp only [ga, Bool.false_eq_true, if_false]; abel
  · refine ⟨x, y + Pi.single i r, t, ?_, ht⟩
    rw [lc_add, lc_single]; simp only [ga, if_true]; abel

theorem inV_add_smul_pM {A : SpinorMatrix R n} (h : InV d A) (hd : d = true) (r : R) : InV d (A + r • pM R n) := by
  obtain ⟨x, y, t, rfl, _⟩ := h
  exact ⟨x, y, t + r, by rw [add_smul]; abel, fun h => by simp [hd] at h⟩

theorem sq0 (hR : Rel R n) (a : Fin n × Bool) (b : Option (Fin n × Bool)) (h : IsRoot₂ d a b) :
    (ga R a * gb R b) * (ga R a * gb R b) = 0 := by
  cases b with
  | none => exact sqL _ _ (ga_mul_self_eq_zero hR a) (ga_anticomm_pM hR a)
  | some c => exact sqL _ _ (ga_mul_self_eq_zero hR a) (generator_anticomm hR a c h)

theorem ro_val_and_inv_val_eq_one_add_smul (hR : Rel R n) (a : Fin n × Bool) (b : Option (Fin n × Bool)) (h : IsRoot₂ d a b) (y : R) :
    (ro a b y).val = 1 + y • (ga R a * gb R b) ∧ ((ro a b y)⁻¹).val = 1 + (-y) • (ga R a * gb R b) := by
  have h0 := sq0 hR a b h
  have h1 := one_add_smul_mul_one_add_neg_smul _ y h0
  have h2 := one_add_smul_mul_one_add_neg_smul _ (-y) h0
  rw [neg_neg] at h2
  have hv : (ro a b y).val = 1 + y • (ga R a * gb R b) := un_val_of_isUnit ⟨⟨_, _, h1, h2⟩, rfl⟩
  exact ⟨hv, Units.inv_eq_of_mul_eq_one_right (by rw [hv, h1])⟩

theorem inV_conj_rootElement (hR : Rel R n) (a : Fin n × Bool) (b : Option (Fin n × Bool)) (h : IsRoot₂ d a b) (y : R) (A : SpinorMatrix R n)
    (hA : InV d A) : InV d ((1 + (-y) • (ga R a * gb R b)) * A * (1 + y • (ga R a * gb R b))) := by
  have hA' := hA
  obtain ⟨x, z, t, rfl, ht⟩ := hA
  cases b with
  | none =>
    have := cjS _ _ _ _ _ y (anti hR x z t a) (antiP hR x z t) (ga_mul_self_eq_zero hR a) hR.pm.1 (ga_anticomm_pM hR a)
    simp only [gb, Option.elim]
    rw [this, sub_eq_add_neg, ← neg_smul]
    exact inV_add_smul_generator (inV_add_smul_pM hA' h _) _ _
  | some c =>
    have := cjL _ _ _ _ _ y (anti hR x z t a) (anti hR x z t c) (ga_mul_self_eq_zero hR a) (ga_mul_self_eq_zero hR c) (generator_anticomm hR a c h)
    simp only [gb, Option.elim]
    rw [this, sub_eq_add_neg, ← neg_smul]
    exact inV_add_smul_generator (inV_add_smul_generator hA' _ _) _ _

theorem rootElement_mem_spinorGroup (hR : Rel R n) (a : Fin n × Bool) (b : Option (Fin n × Bool)) (h : IsRoot₂ d a b) (y : R) :
    ro a b y ∈ SpinorNormaliser R n d := by
  intro A
  obtain ⟨h1, h2⟩ := ro_val_and_inv_val_eq_one_add_smul hR a b h y
  constructor
  · intro hA
    rw [h1, h2]
    exact inV_conj_rootElement hR a b h y A hA
  · intro hA
    have := inV_conj_rootElement hR a b h (-y) _ hA
    rw [neg_neg, ← h1, ← h2] at this
    simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using this

theorem ro_some_swap_eq_ro_neg (hR : Rel R n) (a c : Fin n × Bool) (y : R) (h : c.1 ≠ a.1) : ro a (some c) y = ro c (some a) (-y) := by
  have : ga R a * ga R c = -(ga R c * ga R a) := eq_neg_of_add_eq_zero_left (generator_anticomm hR a c h)
  simp only [ro, gb, Option.elim, this, smul_neg, neg_smul]

end GeneralLinearForms.Proofs₂.SpinorCoroots
