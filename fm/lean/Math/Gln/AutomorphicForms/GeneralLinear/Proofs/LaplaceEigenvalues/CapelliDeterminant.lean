import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CapelliOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceCasimirEigenvalue
open GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section alg
variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ}

end alg

theorem smooth_zero_real_gl {n : ℕ} : IsSmoothOnRealGroup (0 : GL (Fin n) ℝ → ℂ) := fun _ => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩

section sm
variable (h1 : ConverseTheoremPreliminaries.St_r1) (n : ℕ)

def SmoothRealGLSubmodule : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := {f | IsSmoothOnRealGroup f}
  zero_mem' := smooth_zero_real_gl
  add_mem' := fun {f g} hf hg => by
    have := ((h1 n f hf).2.2.1 g 1 hg).1
    rw [one_smul] at this
    exact this
  smul_mem' := fun c f hf => by
    have := ((h1 n f hf).2.2.1 0 c smooth_zero_real_gl).1
    rw [add_zero] at this
    exact this

include h1 in
theorem wd_zero (w : List (Fin n × Fin n)) : wd w (0 : GL (Fin n) ℝ → ℂ) = 0 := by
  have := ((h1 n 0 smooth_zero_real_gl).2.2.1 0 (-1) smooth_zero_real_gl).2 w
  rw [smul_zero, add_zero, neg_one_smul, neg_add_cancel] at this
  exact this

def ElementaryDerivation (a b : Fin n) : Module.End ℂ (SmoothRealGLSubmodule h1 n) where
  toFun f := ⟨wd [(a, b)] f.1, ((h1 n f.1 f.2).2.2.2.1 (a, b)).1⟩
  map_add' f g := Subtype.ext (by
    have := ((h1 n f.1 f.2).2.2.1 g.1 1 g.2).2 [(a, b)]
    rw [one_smul, one_smul] at this
    exact this)
  map_smul' c f := Subtype.ext (by
    have := ((h1 n f.1 f.2).2.2.1 0 c smooth_zero_real_gl).2 [(a, b)]
    rw [add_zero, wd_zero h1 n, add_zero] at this
    exact this)

theorem elementaryDerivation_val (a b : Fin n) (f : SmoothRealGLSubmodule h1 n) : (ElementaryDerivation h1 n a b f).1 = wd [(a, b)] f.1 := rfl

def ev (f : SmoothRealGLSubmodule h1 n) (x : GL (Fin n) ℝ) : Module.End ℂ (SmoothRealGLSubmodule h1 n) →+ ℂ :=
  AddMonoidHom.mk' (fun A => (A f).1 x) (fun _ _ => rfl)

theorem ev_apply (f : SmoothRealGLSubmodule h1 n) (x : GL (Fin n) ℝ) (A : Module.End ℂ (SmoothRealGLSubmodule h1 n)) : ev h1 n f x A = (A f).1 x := rfl

theorem prod_eval (σ : Equiv.Perm (Fin n)) (u : ℂ) (l : List (Fin n)) (f : SmoothRealGLSubmodule h1 n) :
    (((l.map fun b => ElementaryDerivation h1 n (σ b) b + if σ b = b then
        algebraMap ℂ (Module.End ℂ (SmoothRealGLSubmodule h1 n)) (u + ((n : ℂ) - 1) / 2 - b.val) else 0).prod) f).1 =
      l.foldr (fun b f x => elementaryLieDerivative (MonoidHom.id _) (σ b) b f x +
        if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) f.1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.foldr_cons, ← ih]
    funext x
    split_ifs with h
    · simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, elementaryDerivation_val, Module.algebraMap_end_apply,
        Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    · simp only [add_zero, elementaryDerivation_val]
      rfl

theorem cap_eq (u : ℂ) (f : SmoothRealGLSubmodule h1 n) (x : GL (Fin n) ℝ) :
    capelli (MonoidHom.id _) u f.1 x = (capelliDeterminant (ElementaryDerivation h1 n) u f).1 x := by
  rw [← ev_apply, capelliDeterminant, map_sum, capelli]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, zsmul_eq_mul, ev_apply, prod_eval]
end sm

end GeneralLinearForms.Proofs₂.LaplaceCasimirEigenvalue
