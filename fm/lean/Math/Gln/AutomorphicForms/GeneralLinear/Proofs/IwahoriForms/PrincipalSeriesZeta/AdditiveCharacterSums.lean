import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesZeta.TriangularFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem norm_sum_le_adicCompletion (Bs : AdeleComponentProperties k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using c0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (((Bs.nrm v (f i)).2.2 _).2).trans (max_le (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem mul_bd (Bs : AdeleComponentProperties k) {R : ℝ} (R0 : 0 ≤ R) (A B : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (hA : ∀ a c, ‖A a c‖ ≤ R) (hB : ∀ a c, ‖B a c‖ ≤ 1) (a c : Fin n) :
    ‖(A * B) a c‖ ≤ R := by
  rw [Matrix.mul_apply]
  refine norm_sum_le_adicCompletion Bs _ _ R0 fun d _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hA a d) (hB d c) (norm_nonneg _) R0).trans (mul_one R).le

theorem nrm_iff (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) (b : Tri n → v.adicCompletion k) {R : ℝ} (R0 : 0 ≤ R) :
    ‖(of.symm (tri b * κ.val) : Mx n (v.adicCompletion k))‖ ≤ R ↔ ∀ p, ‖b p‖ ≤ R := by
  have kk := (C.ko v κ).1 hκ
  have e1 : ‖(of.symm (tri b * κ.val) : Mx n (v.adicCompletion k))‖ ≤ R ↔ ∀ a c, ‖(tri b * κ.val) a c‖ ≤ R := by
    rw [pi_norm_le_iff_of_nonneg R0]
    exact forall_congr' fun a => pi_norm_le_iff_of_nonneg R0
  rw [e1]
  constructor
  · intro h p
    have := mul_bd Bs R0 _ κ.inv h (fun a c => (kk a c).2) p.1.1 p.1.2
    rw [Matrix.mul_assoc, κ.val_inv, Matrix.mul_one] at this
    simpa [tri, p.2] using this
  · intro h
    refine mul_bd Bs R0 _ _ (fun a c => ?_) fun a c => (kk a c).1
    simp only [tri, of_apply]
    split_ifs
    · exact h _
    · simpa using R0

theorem sc (α : List ℂ) (s : ℂ) (i : ℕ) (x : v.adicCompletion k) (hx : x ≠ 0) :
    chU v α i (Units.mk0 x hx) * ((‖x‖ ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) * exp ((s - (n + 1) / 2) * Real.log ‖x‖) * ((‖x‖ ^ i : ℝ) : ℂ) = dE v (α.getD i 1) s x := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [IwahoriForms.dE, if_neg hx, chU, Units.val_mk0, mul_assoc, mul_assoc]
  congr 1
  have e1 : ((‖x‖ ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) = exp ((((n : ℂ) - 1) / 2 - i) * Real.log ‖x‖) := by
    rw [Real.rpow_def_of_pos h0]; push_cast; congr 1; ring
  have e2 : ((‖x‖ ^ i : ℝ) : ℂ) = exp ((i : ℂ) * Real.log ‖x‖) := by
    rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log h0]; push_cast; rfl
  rw [e1, e2, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

theorem chi_sum {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (hχ : Chr χ ρ) {ι : Type} (s : Finset ι) (g : ι → v.adicCompletion k) : χ (∑ i ∈ s, g i) = ∏ i ∈ s, χ (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hχ.one 0 (by simpa using hχ.pos.le)
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, hχ.add, ih]

def ph (χ : v.adicCompletion k → ℂ) (α : List ℂ) (R : ℝ) (s : ℂ) (κ : GL (Fin n) (v.adicCompletion k)) (p : Tri n) (y : v.adicCompletion k) : ℂ :=
  if ‖y‖ ≤ R then χ (y * κ.val p.1.2 p.1.1) * (if p.1.1 = p.1.2 then dE v (α.getD p.1.1.val 1) s y else 1) else 0

end GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
