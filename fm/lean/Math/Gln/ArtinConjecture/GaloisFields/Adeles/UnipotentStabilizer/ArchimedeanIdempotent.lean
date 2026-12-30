import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentStabilizer.UnipotentGrowth
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.StabiliserUnipotent
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

def eI : RamanujanSelberg.Ad k := (1, 0)

theorem archTwo_eq_one_add_archIdempotent : (uu : RamanujanSelberg.Ad k) = 1 + eI :=
  Prod.ext (funext fun (w : InfinitePlace k) => (one_add_one_eq_two (R := w.Completion)).symm)
    (add_zero (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ k)).symm

theorem archTwo_mul_archHalf : (uu : RamanujanSelberg.Ad k) * vv = 1 :=
  Prod.ext (funext fun w => mul_inv_cancel₀ (two_ne w)) (mul_one 1)

theorem conj_archTwo (hS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) : c uu = uu := by
  rw [archTwo_eq_one_add_archIdempotent, map_add, map_one]; exact congrArg _ (ce hS c hc)

theorem conj_archHalf (hS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) : c vv = vv := by
  have h1 := congrArg c (archTwo_mul_archHalf (k := k))
  rw [map_mul, conj_archTwo hS c hc, map_one] at h1
  calc c vv = (vv * uu) * c vv := by rw [mul_comm vv, archTwo_mul_archHalf, one_mul]
    _ = vv := by rw [mul_assoc, h1, mul_one]

instance (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (S : AdelicMatrix₄ k N) : MeasurableSpace (Lie c S) := borel _
instance (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (S : AdelicMatrix₄ k N) : BorelSpace (Lie c S) := ⟨rfl⟩
instance : SecondCountableTopology (AdelicMatrix₄ k N) :=
  inferInstanceAs (SecondCountableTopology (Fin N → Fin N → RamanujanSelberg.Ad k))

variable {c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k} {S : AdelicMatrix₄ k N}

def eqv (f g : AdelicMatrix₄ k N → AdelicMatrix₄ k N) (hf : ∀ X ∈ Lie c S, f X ∈ Lie c S) (hg : ∀ X ∈ Lie c S, g X ∈ Lie c S)
    (fg : ∀ X, f (g X) = X) (gf : ∀ X, g (f X) = X) (fa : ∀ X Y, f (X + Y) = f X + f Y)
    (fc : Continuous f) (gc : Continuous g) : Lie c S ≃ₜ+ Lie c S where
  toFun X := ⟨f X.1, hf X.1 X.2⟩
  invFun X := ⟨g X.1, hg X.1 X.2⟩
  left_inv X := Subtype.ext (gf X.1)
  right_inv X := Subtype.ext (fg X.1)
  map_add' X Y := Subtype.ext (fa X.1 Y.1)
  continuous_toFun := (fc.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (gc.comp continuous_subtype_val).subtype_mk _

theorem eqv_iter (f g : AdelicMatrix₄ k N → AdelicMatrix₄ k N) (hf : ∀ X ∈ Lie c S, f X ∈ Lie c S) (hg : ∀ X ∈ Lie c S, g X ∈ Lie c S)
    (fg : ∀ X, f (g X) = X) (gf : ∀ X, g (f X) = X) (fa : ∀ X Y, f (X + Y) = f X + f Y)
    (fc : Continuous f) (gc : Continuous g) (n : ℕ) (X : Lie c S) :
    ((eqv f g hf hg fg gf fa fc gc : Lie c S → Lie c S)^[n] X).1 = f^[n] X.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

theorem act_iter (b : Bool) (P : AdelicMatrix₄ k N) (n : ℕ) (X : AdelicMatrix₄ k N) : (act b P)^[n] X = act b (P ^ n) X := by
  induction n with
  | zero => rw [pow_zero, act_one]; rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, act_mul_comm b _ _ _ (Commute.self_pow P n).eq, pow_succ']

theorem smul_iter (a : RamanujanSelberg.Ad k) (n : ℕ) (X : AdelicMatrix₄ k N) : (fun Z : AdelicMatrix₄ k N => a • Z)^[n] X = a ^ n • X := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, smul_smul, pow_succ']

theorem act_zeror (b : Bool) (P : AdelicMatrix₄ k N) : act b P 0 = 0 := by cases b <;> simp [act]

end ArtinGaloisProofs.StabiliserUnipotent
