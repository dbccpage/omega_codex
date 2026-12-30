import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.RootCoordinates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.TorusIntegralRootProduct

theorem pieri_lin {n : ℕ} {a : Multiset ℂ} {s s' : (Fin n → ℤ) → ℂ} (h : Pieri a s) (h' : Pieri a s') (x y : ℂ) :
    Pieri a (fun l => x * s l + y * s' l) where
  card := h.card
  ne := h.ne
  zero l hl := by simp [h.zero l hl, h'.zero l hl]
  rule l hl i hi := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h.rule l hl i hi, h'.rule l hl i hi]; ring

def sel (n : ℕ) (a : Multiset ℂ) : (Fin n → ℤ) → ℂ :=
  if h : ∃ s : (Fin n → ℤ) → ℂ, Pieri a s ∧ s 0 = 1 then h.choose else 0

theorem pieri_normalised_spec (huq : PieriFunctionUniqueness) {n : ℕ} {a : Multiset ℂ} {s : (Fin n → ℤ) → ℂ} (h : Pieri a s) :
    (s 0 ≠ 0 → Pieri a (sel n a) ∧ sel n a 0 = 1) ∧ ∀ l, s l = s 0 * sel n a l := by
  by_cases h0 : s 0 = 0
  · have := huq n a s h h0
    simp [this]
  · have ex : ∃ s : (Fin n → ℤ) → ℂ, Pieri a s ∧ s 0 = 1 :=
      ⟨fun l => (s 0)⁻¹ * s l + 0 * s l, pieri_lin h h _ _, by simp [h0]⟩
    have hs : Pieri a (sel n a) ∧ sel n a 0 = 1 := by unfold sel; rw [dif_pos ex]; exact ex.choose_spec
    refine ⟨fun _ => hs, fun l => ?_⟩
    have := huq n a _ (pieri_lin h hs.1 1 (-(s 0))) (by simp [hs.2])
    have := congrFun this l
    simp only [Pi.zero_apply] at this; linear_combination this

section mat
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
theorem emb_val (ι : A →ₙ+* B) (g : GL (Fin n) A) (a b : Fin n) :
    (emb ι g).val a b = (1 : Matrix (Fin n) (Fin n) B) a b + ι (g.val a b - (1 : Matrix (Fin n) (Fin n) A) a b) := rfl
theorem emb_uni (ι : A →ₙ+* B) (u : GL (Fin n) A) (h : Uni u) : Uni (emb ι u) := by
  intro a b hab
  rw [emb_val, h a b hab]; simp [Matrix.one_apply]
theorem emb_sup (ι : A →ₙ+* B) (p : ℕ) (u : GL (Fin n) A) : sup p (emb ι u) = ι (sup p u) := by
  unfold sup; simp only [map_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · have : a ≠ b := by rintro rfl; omega
    rw [emb_val]; simp [this]
  · simp
theorem conj_val (s : Fin n → Aˣ) (u : GL (Fin n) A) (a b : Fin n) :
    (dg s * u * (dg s)⁻¹).val a b = s a * u.val a b * ((s b)⁻¹ : Aˣ) := by
  simp [Units.val_mul, dg, Matrix.mul_diagonal, Matrix.diagonal_mul]
theorem conj_uni (s : Fin n → Aˣ) (u : GL (Fin n) A) (h : Uni u) : Uni (dg s * u * (dg s)⁻¹) := by
  intro a b hab; rw [conj_val, h a b hab]; split_ifs with e
  · subst e; simp
  · simp
theorem conj_sup (s : Fin n → Aˣ) (u : GL (Fin n) A) (x d : A) (hs : ∀ i : Fin n, i.val + 1 < n → x * (rt s i).val = d) :
    x * sup 0 (dg s * u * (dg s)⁻¹) = d * sup 0 u := by
  unfold sup; simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · have hb : a.val + 1 < n := by have := b.2; omega
    have e : b = ⟨a.val + 1, hb⟩ := Fin.ext h.2.symm
    have := hs a hb
    simp only [rt, hb, dite_true, ← e, Units.val_mul] at this
    rw [conj_val]; linear_combination (u.val a b) * this
  · simp
theorem unitsMap_root (f : A →+* B) (t : Fin n → Aˣ) (i : Fin n) :
    Units.map f.toMonoidHom (rt t i) = rt (fun j => Units.map f.toMonoidHom (t j)) i := by
  unfold rt; split <;> simp
theorem diagonalUnits_mul₇ (s t : Fin n → Aˣ) : dg (s * t) = dg s * dg t := by
  ext a b; simp only [dg, Units.val_mul, Matrix.diagonal_mul_diagonal]; rfl
theorem diagonalUnits_comm₂ (s t : Fin n → Aˣ) : dg s * dg t = dg t * dg s := by
  rw [← diagonalUnits_mul₇, ← diagonalUnits_mul₇, mul_comm]
theorem diagonalUnits_one₃ : dg (1 : Fin n → Aˣ) = 1 := by
  ext a b; simp [dg]
theorem map_diagonalUnits₂ (f : A →+* B) (t : Fin n → Aˣ) :
    GeneralLinearGroup.map f (dg t) = dg fun i => Units.map f.toMonoidHom (t i) := by
  ext a b; simp [dg, Matrix.diagonal_apply]; split_ifs <;> simp
end mat

theorem ex_e {K : Type} [NormedField K] {n : ℕ} (τ : Fin n → Kˣ) (x d : K) (hd : d ≠ 0)
    (h : ∀ i : Fin n, i.val + 1 < n → ‖x * (rt τ i).val‖ = ‖d‖) :
    ∃ e : Fin n → Kˣ, (∀ i, ‖(e i).val‖ = 1) ∧ ∀ i : Fin n, i.val + 1 < n → x * (rt (τ * e) i).val = d := by
  have h1 : ∀ i : Fin n, ∃ ε : Kˣ, ‖ε.val‖ = 1 ∧ (i.val + 1 < n → x * (rt τ i).val * ε.val = d) := by
    intro i
    by_cases hi : i.val + 1 < n
    · have h2 := h i hi
      have h3 : x * (rt τ i).val ≠ 0 := by
        intro e; rw [e, norm_zero] at h2; exact hd (norm_eq_zero.1 h2.symm)
      refine ⟨Units.mk0 (d / (x * (rt τ i).val)) (div_ne_zero hd h3), ?_, fun _ => ?_⟩
      · simp only [Units.val_mk0, norm_div, h2]; exact div_self (norm_ne_zero_iff.2 hd)
      · simp only [Units.val_mk0]; exact mul_div_cancel₀ d h3
    · exact ⟨1, by simp, fun h => absurd h hi⟩
  choose ε hε using h1
  have r1 : rt' (fun i : Fin n => P ε i.val) = ε := (eqv (H := Kˣ) (n := n)).right_inv ε
  have r2 : rt' (τ * fun i : Fin n => P ε i.val) = rt' τ * rt' (fun i : Fin n => P ε i.val) :=
    (eqv (H := Kˣ) (n := n)).map_mul' τ _
  refine ⟨fun i => P ε i.val, fun i => ?_, fun i hi => ?_⟩
  · unfold P; rw [Units.coe_prod, norm_prod]; exact Finset.prod_eq_one fun j _ => (hε j).1
  · have : rt (τ * fun i : Fin n => P ε i.val) i = rt τ i * ε i := by
      change rt' (τ * fun i : Fin n => P ε i.val) i = rt' τ i * ε i
      rw [r2, r1]; rfl
    rw [this, Units.val_mul, ← mul_assoc]; exact (hε i).2 hi

end GeneralLinearForms.Proofs₂.MirabolicFactorization
