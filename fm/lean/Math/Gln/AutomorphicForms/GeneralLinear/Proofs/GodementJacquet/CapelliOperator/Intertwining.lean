import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CapelliOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CapelliIntertwining
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section alg
variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ}

theorem cdet_mul_eq_mul_cdet_of_intertwining (E E' : Fin n → Fin n → R) (T : R) (h : ∀ a b, E a b * T = T * E' a b) (u : ℂ) :
    capelliDeterminant E u * T = T * capelliDeterminant E' u := by
  unfold capelliDeterminant
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  have hF : ∀ b : Fin n, (E (σ b) b + if σ b = b then algebraMap ℂ R (u + ((n : ℂ) - 1) / 2 - b.val) else 0) * T
      = T * (E' (σ b) b + if σ b = b then algebraMap ℂ R (u + ((n : ℂ) - 1) / 2 - b.val) else 0) := by
    intro b
    rw [add_mul, mul_add, h]
    split_ifs
    · rw [Algebra.commutes]
    · rw [zero_mul, mul_zero]
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc, hF, mul_assoc]
end alg

theorem smooth_zero_fun {n : ℕ} : IsSmoothOnRealGroup (0 : GL (Fin n) ℝ → ℂ) := fun _ => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩

section sm
variable (h1 : ConverseTheoremPreliminaries.St_r1) (n : ℕ)

def SmoothFunctionSubmodule₂ : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := {f | IsSmoothOnRealGroup f}
  zero_mem' := smooth_zero_fun
  add_mem' := fun {f g} hf hg => by
    have := ((h1 n f hf).2.2.1 g 1 hg).1
    rw [one_smul] at this
    exact this
  smul_mem' := fun c f hf => by
    have := ((h1 n f hf).2.2.1 0 c smooth_zero_fun).1
    rw [add_zero] at this
    exact this

include h1 in
theorem wd_zero (w : List (Fin n × Fin n)) : wd w (0 : GL (Fin n) ℝ → ℂ) = 0 := by
  have := ((h1 n 0 smooth_zero_fun).2.2.1 0 (-1) smooth_zero_fun).2 w
  rw [smul_zero, add_zero, neg_one_smul, neg_add_cancel] at this
  exact this

def ElementaryDerivative (a b : Fin n) : Module.End ℂ (SmoothFunctionSubmodule₂ h1 n) where
  toFun f := ⟨wd [(a, b)] f.1, ((h1 n f.1 f.2).2.2.2.1 (a, b)).1⟩
  map_add' f g := Subtype.ext (by
    have := ((h1 n f.1 f.2).2.2.1 g.1 1 g.2).2 [(a, b)]
    rw [one_smul, one_smul] at this
    exact this)
  map_smul' c f := Subtype.ext (by
    have := ((h1 n f.1 f.2).2.2.1 0 c smooth_zero_fun).2 [(a, b)]
    rw [add_zero, wd_zero h1 n, add_zero] at this
    exact this)

def Tr (y : GL (Fin n) ℝ) : Module.End ℂ (SmoothFunctionSubmodule₂ h1 n) where
  toFun f := ⟨fun x => f.1 (x * y), (h1 n f.1 f.2).2.1 y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem elementaryDerivative_val (a b : Fin n) (f : SmoothFunctionSubmodule₂ h1 n) : (ElementaryDerivative h1 n a b f).1 = wd [(a, b)] f.1 := rfl

theorem map_ofRealHom_inv_apply (y : GL (Fin n) ℝ) (c a : Fin n) :
    (GeneralLinearGroup.map Complex.ofRealHom y).inv c a = ((y.inv c a : ℝ) : ℂ) := rfl
theorem map_ofRealHom_val_apply (y : GL (Fin n) ℝ) (c a : Fin n) :
    (GeneralLinearGroup.map Complex.ofRealHom y).val c a = ((y.val c a : ℝ) : ℂ) := rfl

def ev (f : SmoothFunctionSubmodule₂ h1 n) (x : GL (Fin n) ℝ) : Module.End ℂ (SmoothFunctionSubmodule₂ h1 n) →+ ℂ :=
  AddMonoidHom.mk' (fun A => (A f).1 x) (fun _ _ => rfl)

theorem ev_apply (f : SmoothFunctionSubmodule₂ h1 n) (x : GL (Fin n) ℝ) (A : Module.End ℂ (SmoothFunctionSubmodule₂ h1 n)) : ev h1 n f x A = (A f).1 x := rfl

theorem capelli_intertwining_aux (y : GL (Fin n) ℝ) (a b : Fin n) :
    ElementaryDerivative h1 n a b * Tr h1 n y = Tr h1 n y * ∑ c, ∑ d, ((GeneralLinearGroup.map Complex.ofRealHom y).inv c a *
      (GeneralLinearGroup.map Complex.ofRealHom y).val b d) • ElementaryDerivative h1 n c d := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  have key := ((h1 n f.1 f.2).2.2.2.1 (a, b)).2.2 y x
  rw [Module.End.mul_apply, Module.End.mul_apply]
  show wd [(a, b)] (fun z => f.1 (z * y)) x = ev h1 n f (x * y) (∑ c, ∑ d, _)
  rw [key, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ev_apply, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_ofRealHom_inv_apply, map_ofRealHom_val_apply, elementaryDerivative_val, Complex.ofReal_mul]

theorem Ed_commutator (hl : St_lie) (a b c d : Fin n) :
    ElementaryDerivative h1 n a b * ElementaryDerivative h1 n c d - ElementaryDerivative h1 n c d * ElementaryDerivative h1 n a b =
      (if b = c then ElementaryDerivative h1 n a d else 0) - if d = a then ElementaryDerivative h1 n c b else 0 := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  have := hl n f.1 f.2 a b c d x
  split_ifs at this ⊢ <;>
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, Submodule.coe_sub,
      Submodule.coe_zero, Pi.sub_apply, Pi.zero_apply, elementaryDerivative_val] <;> exact this

theorem prod_eval (σ : Equiv.Perm (Fin n)) (u : ℂ) (l : List (Fin n)) (f : SmoothFunctionSubmodule₂ h1 n) :
    (((l.map fun b => ElementaryDerivative h1 n (σ b) b + if σ b = b then
        algebraMap ℂ (Module.End ℂ (SmoothFunctionSubmodule₂ h1 n)) (u + ((n : ℂ) - 1) / 2 - b.val) else 0).prod) f).1 =
      l.foldr (fun b f x => elementaryLieDerivative (MonoidHom.id _) (σ b) b f x +
        if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) f.1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.foldr_cons, ← ih]
    funext x
    split_ifs with h
    · simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, elementaryDerivative_val, Module.algebraMap_end_apply,
        Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    · simp only [add_zero, elementaryDerivative_val]
      rfl

theorem cap_eq (u : ℂ) (f : SmoothFunctionSubmodule₂ h1 n) (x : GL (Fin n) ℝ) :
    capelli (MonoidHom.id _) u f.1 x = (capelliDeterminant (ElementaryDerivative h1 n) u f).1 x := by
  rw [← ev_apply, capelliDeterminant, map_sum, capelli]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, zsmul_eq_mul, ev_apply, prod_eval]
end sm

theorem main : ConverseTheoremPreliminaries.St_r1 → St_lie → ColumnDeterminantConjInvariant → CapelliCommutesRightTranslation := by
  intro h1 hl hc n f u x y hf
  have hc' := hc (Module.End ℂ (SmoothFunctionSubmodule₂ h1 n)) n (ElementaryDerivative h1 n) (GeneralLinearGroup.map Complex.ofRealHom y) (Ed_commutator h1 n hl) u
  have hi := cdet_mul_eq_mul_cdet_of_intertwining (ElementaryDerivative h1 n) (fun a b => ∑ c, ∑ d, ((GeneralLinearGroup.map Complex.ofRealHom y).inv c a *
      (GeneralLinearGroup.map Complex.ofRealHom y).val b d) • ElementaryDerivative h1 n c d) (Tr h1 n y) (capelli_intertwining_aux h1 n y) u
  rw [hc'] at hi
  have := congrArg (fun A => (A ⟨f, hf⟩).1 x) hi
  simp only [Module.End.mul_apply] at this
  exact (cap_eq h1 n u (Tr h1 n y ⟨f, hf⟩) x).trans (this.trans (cap_eq h1 n u ⟨f, hf⟩ (x * y)).symm)

end GeneralLinearForms.GodementJacquet.CapelliIntertwining
