import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceCasimirInvariance
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section alg
variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ}

theorem contr (A B : Fin n → Fin n → ℂ) (h : ∀ c f, ∑ a, A a c * B a f = if c = f then 1 else 0) (u v : Fin n → R) :
    ∑ a, (∑ c, A a c • u c) * (∑ f, B a f • v f) = ∑ c, u c * v c := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h]
  simp

theorem casimir_sum_conj_invariant (E : Fin n → Fin n → R) (P Q : Fin n → Fin n → ℂ) (hd : ∀ c f, ∑ a, P c a * Q a f = if c = f then 1 else 0) :
    ∑ a, ∑ b, (∑ c, ∑ d, (P c a * Q b d) • E c d) * (∑ c, ∑ d, (P c b * Q a d) • E c d) = ∑ a, ∑ b, E a b * E b a := by
  have e1 : ∀ a b, (∑ c, ∑ d, (P c a * Q b d) • E c d) = ∑ c, P c a • ∑ d, Q b d • E c d := fun a b => by
    simp_rw [Finset.smul_sum, smul_smul]
  have e2 : ∀ a b, (∑ c, ∑ d, (P c b * Q a d) • E c d) = ∑ d, Q a d • ∑ c, P c b • E c d := fun a b => by
    rw [Finset.sum_comm]
    simp_rw [Finset.smul_sum, smul_smul, mul_comm]
  have e3 : ∀ a b, (∑ c, ∑ d, (P c a * Q b d) • E c d) * (∑ c, ∑ d, (P c b * Q a d) • E c d) =
      (∑ c, P c a • ∑ d, Q b d • E c d) * ∑ d, Q a d • ∑ c, P c b • E c d := fun a b => by rw [e1 a b, e2 a b]
  simp_rw [e3]
  rw [Finset.sum_comm]
  simp_rw [contr (fun a c => P c a) (fun a f => Q a f) hd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact contr (fun b d => Q b d) (fun b e => P e b) (fun d e => by
    rw [show (if d = e then (1:ℂ) else 0) = if e = d then 1 else 0 from by simp only [eq_comm], ← hd e d]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _) (fun d => E c d) (fun e => E e c)
end alg

theorem smooth_zero_function_real {n : ℕ} : IsSmoothOnRealGroup (0 : GL (Fin n) ℝ → ℂ) := fun _ => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩

section sm
variable (h1 : ConverseTheoremPreliminaries.St_r1) (n : ℕ)

def SmoothFunctionSubmoduleRealGL : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := {f | IsSmoothOnRealGroup f}
  zero_mem' := smooth_zero_function_real
  add_mem' := fun {f g} hf hg => by
    have := ((h1 n f hf).2.2.1 g 1 hg).1
    rw [one_smul] at this
    exact this
  smul_mem' := fun c f hf => by
    have := ((h1 n f hf).2.2.1 0 c smooth_zero_function_real).1
    rw [add_zero] at this
    exact this

include h1 in
theorem wd_zero (w : List (Fin n × Fin n)) : wd w (0 : GL (Fin n) ℝ → ℂ) = 0 := by
  have := ((h1 n 0 smooth_zero_function_real).2.2.1 0 (-1) smooth_zero_function_real).2 w
  rw [smul_zero, add_zero, neg_one_smul, neg_add_cancel] at this
  exact this

def ElementaryLieOperator (a b : Fin n) : Module.End ℂ (SmoothFunctionSubmoduleRealGL h1 n) where
  toFun f := ⟨wd [(a, b)] f.1, ((h1 n f.1 f.2).2.2.2.1 (a, b)).1⟩
  map_add' f g := Subtype.ext (by
    have := ((h1 n f.1 f.2).2.2.1 g.1 1 g.2).2 [(a, b)]
    rw [one_smul, one_smul] at this
    exact this)
  map_smul' c f := Subtype.ext (by
    have := ((h1 n f.1 f.2).2.2.1 0 c smooth_zero_function_real).2 [(a, b)]
    rw [add_zero, wd_zero h1 n, add_zero] at this
    exact this)

def Tr (y : GL (Fin n) ℝ) : Module.End ℂ (SmoothFunctionSubmoduleRealGL h1 n) where
  toFun f := ⟨fun x => f.1 (x * y), (h1 n f.1 f.2).2.1 y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem elementaryLieOperator_val (a b : Fin n) (f : SmoothFunctionSubmoduleRealGL h1 n) : (ElementaryLieOperator h1 n a b f).1 = wd [(a, b)] f.1 := rfl

def ev (f : SmoothFunctionSubmoduleRealGL h1 n) (x : GL (Fin n) ℝ) : Module.End ℂ (SmoothFunctionSubmoduleRealGL h1 n) →+ ℂ :=
  AddMonoidHom.mk' (fun A => (A f).1 x) (fun _ _ => rfl)

theorem ev_apply (f : SmoothFunctionSubmoduleRealGL h1 n) (x : GL (Fin n) ℝ) (A : Module.End ℂ (SmoothFunctionSubmoduleRealGL h1 n)) : ev h1 n f x A = (A f).1 x := rfl

def ComplexifiedInverse (y : GL (Fin n) ℝ) : Fin n → Fin n → ℂ := fun c a => ((y.inv c a : ℝ) : ℂ)
def ComplexifiedMatrix (y : GL (Fin n) ℝ) : Fin n → Fin n → ℂ := fun c a => ((y.val c a : ℝ) : ℂ)

theorem sum_complexifiedInverse_mul_complexifiedMatrix (y : GL (Fin n) ℝ) (c f : Fin n) : ∑ a, ComplexifiedInverse n y c a * ComplexifiedMatrix n y a f = if c = f then 1 else 0 := by
  have := congrFun (congrFun y.inv_val c) f
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [ComplexifiedInverse, ComplexifiedMatrix]
  rw [← Complex.ofReal_one, ← Complex.ofReal_zero, ← apply_ite Complex.ofReal, ← this]
  push_cast
  rfl

theorem capelli_intertwining_aux (y : GL (Fin n) ℝ) (a b : Fin n) :
    ElementaryLieOperator h1 n a b * Tr h1 n y = Tr h1 n y * ∑ c, ∑ d, (ComplexifiedInverse n y c a * ComplexifiedMatrix n y b d) • ElementaryLieOperator h1 n c d := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  have key := ((h1 n f.1 f.2).2.2.2.1 (a, b)).2.2 y x
  rw [Module.End.mul_apply, Module.End.mul_apply]
  show wd [(a, b)] (fun z => f.1 (z * y)) x = ev h1 n f (x * y) (∑ c, ∑ d, _)
  rw [key, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ev_apply, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ComplexifiedInverse, ComplexifiedMatrix, elementaryLieOperator_val, Complex.ofReal_mul]

theorem casimir_eq_sum_elementaryLieOperator (f : SmoothFunctionSubmoduleRealGL h1 n) (x : GL (Fin n) ℝ) : om f.1 x = ((∑ a, ∑ b, ElementaryLieOperator h1 n a b * ElementaryLieOperator h1 n b a) f).1 x := by
  show ∑ a, ∑ b, wd [(a, b), (b, a)] f.1 x = _
  rw [← ev_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  rfl

theorem casimir_sum_mul_Tr_comm (y : GL (Fin n) ℝ) :
    (∑ a, ∑ b, ElementaryLieOperator h1 n a b * ElementaryLieOperator h1 n b a) * Tr h1 n y = Tr h1 n y * ∑ a, ∑ b, ElementaryLieOperator h1 n a b * ElementaryLieOperator h1 n b a := by
  conv_rhs => rw [← casimir_sum_conj_invariant (ElementaryLieOperator h1 n) (ComplexifiedInverse n y) (ComplexifiedMatrix n y) (sum_complexifiedInverse_mul_complexifiedMatrix n y)]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, capelli_intertwining_aux, ← mul_assoc, capelli_intertwining_aux, mul_assoc]
end sm

theorem main : ConverseTheoremPreliminaries.St_r1 → CasimirCommutesRightTranslation := by
  intro h1 n f x y hf
  have := congrArg (fun A => (A ⟨f, hf⟩).1 x) (casimir_sum_mul_Tr_comm h1 n y)
  simp only [Module.End.mul_apply] at this
  exact (casimir_eq_sum_elementaryLieOperator h1 n (Tr h1 n y ⟨f, hf⟩) x).trans (this.trans (casimir_eq_sum_elementaryLieOperator h1 n ⟨f, hf⟩ (x * y)).symm)

end GeneralLinearForms.Proofs₂.LaplaceCasimirInvariance
