import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.ActionOnCochains
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.Statements
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.WignerHomotopy
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GelfandInvariants
section
open Matrix
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
def GelfandInvariantHighestWeight : Prop := ∀ (N d : ℕ) (a : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (hξ : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (h r : Bool) (k : ℕ),
  gelfandInvariant₂ (fun Z (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) => -((UnitaryBaseChange.Wt.generalLinearCoefficientSystem hξ).dW ⟨Z, Submodule.mem_top⟩)ᵀ * M) h r k 1 =
    cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem hξ) h r k • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
end TwistedTraceFormula
end
end
section
open Matrix Complex Module
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.HighestWeightScalars
open UnitaryBaseChange UnitaryBaseChange.Wt AutomorphicRepresentationsGL.Loc
def HasScalarPowerTraces {ι B : Type} [Fintype ι] [DecidableEq ι] [Ring B] [Algebra ℂ B] (A : Matrix ι ι B) : Prop :=
  ∀ m : ℕ, ∃ s : ℂ, (A ^ m).trace = s • (1 : B)
section abs
variable {ι B C : Type} [Fintype ι] [DecidableEq ι] [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] {A : Matrix ι ι B}
theorem HasScalarPowerTraces.neg (h : HasScalarPowerTraces A) : HasScalarPowerTraces (-A) := fun m => by
  obtain ⟨s, hs⟩ := h m
  refine ⟨(-1) ^ m * s, ?_⟩
  have e : -A = (-1 : ℂ) • A := by simp
  rw [e, smul_pow, trace_smul, hs, smul_smul]
theorem HasScalarPowerTraces.map (κ : B →ₐ[ℂ] C) (h : HasScalarPowerTraces A) : HasScalarPowerTraces (A.map κ) := fun m => by
  obtain ⟨s, hs⟩ := h m
  refine ⟨s, ?_⟩
  rw [show A.map κ = A.map (κ : B →+* C) from rfl, tr_map, hs]
  simp
end abs
def psi (δ : Type) [Fintype δ] [DecidableEq δ] : (Matrix δ δ ℂ)ᵐᵒᵖ →+* Matrix δ δ ℂ where
  toFun x := (MulOpposite.unop x)ᵀ
  map_one' := by simp
  map_mul' x y := by simp [transpose_mul]
  map_zero' := by simp
  map_add' x y := by simp
theorem psi_ap {δ : Type} [Fintype δ] [DecidableEq δ] (x) : psi δ x = (MulOpposite.unop x)ᵀ := rfl
theorem HasScalarPowerTraces.psi {ι δ : Type} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ] {M : Matrix ι ι (Matrix δ δ ℂ)} (h : HasScalarPowerTraces M) :
    HasScalarPowerTraces ((OppositeTranspose M).map (psi δ)) := fun m => by
  obtain ⟨s, hs⟩ := h m
  refine ⟨s, ?_⟩
  rw [tr_map, ← Ps_pow, Ps_tr, hs, psi_ap]
  simp
theorem exists_gel_eq_smul {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (D : Matrix (Fin N) (Fin N) ℂ → V → V) (h : Bool)
    (Mh : Matrix (Fin N) (Fin N) (Module.End ℂ V)) (hM : ∀ a b v, hp D h a b v = Mh a b v) (h1 : HasScalarPowerTraces Mh) (h2 : HasScalarPowerTraces Mhᵀ) (r : Bool) (k : ℕ) :
    ∃ c : ℂ, ∀ v, gelfandInvariant₂ D h r k v = c • v := by
  cases k with
  | zero => exact ⟨1, fun v => by simp [gelfandInvariant₂]⟩
  | succ n =>
    cases r
    · obtain ⟨s, hs⟩ := h1 (n + 1)
      exact ⟨s, fun v => by rw [(GelfandInvariantAction₂.gelfandInvariant_eq_trace_pow D h Mh hM n v).1, hs]; simp⟩
    · obtain ⟨s, hs⟩ := h2 (n + 1)
      exact ⟨s, fun v => by rw [(GelfandInvariantAction₂.gelfandInvariant_eq_trace_pow D h Mh hM n v).2, hs]; simp⟩
variable {n d : ℕ}
def q1 : Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] Module.End ℂ (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  (Algebra.lmul ℂ _).comp (AlgHom.ofLinearMap k1L (by simp [k1L]) fun x y => (k11 x y).symm)
def q2 : Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] Module.End ℂ (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  (Algebra.lmul ℂ _).comp (AlgHom.ofLinearMap oneKroneckerLinearMap (by simp [oneKroneckerLinearMap]) fun x y => (k22 x y).symm)
theorem q1_ap (x) (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : q1 x M = (x ⊗ₖ 1) * M := rfl
theorem q2_ap (x) (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : q2 x M = (1 ⊗ₖ x) * M := rfl
def DualDerivMatrix (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ) := of fun x y => -(dX ξ (single x y 1))ᵀ
variable {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin n → ℤ}
theorem sc_Yd_of_isHW (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : HasScalarPowerTraces (DualDerivMatrix ξ) := fun m => ⟨_, trace_pow_dual_gelfand_invariant h m⟩
theorem sc_Fm_of_isHW (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : HasScalarPowerTraces (MatrixUnitDerivativeMatrix ξ) := fun m => ⟨_, val_self h m⟩
theorem Ydt_sc (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : HasScalarPowerTraces (DualDerivMatrix ξ)ᵀ := by
  have e : (DualDerivMatrix ξ)ᵀ = (OppositeTranspose (-MatrixUnitDerivativeMatrix ξ)).map (psi (Fin d)) := by
    ext1 x y
    simp [DualDerivMatrix, Ps_ap, psi_ap, MatrixUnitDerivativeMatrix]
  rw [e]
  exact (sc_Fm_of_isHW h).neg.psi
theorem tk (x y : Matrix (Fin d) (Fin d) ℂ) : (x ⊗ₖ y)ᵀ = xᵀ ⊗ₖ yᵀ := by
  ext ⟨p, q⟩ ⟨u, v⟩
  simp [kroneckerMap_apply]
theorem nk (x y : Matrix (Fin d) (Fin d) ℂ) : (-x) ⊗ₖ y = -(x ⊗ₖ y) := by
  ext ⟨p, q⟩ ⟨u, v⟩
  simp [kroneckerMap_apply]
abbrev CoefficientMatrixAction (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (Z : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := -((generalLinearCoefficientSystem h).dW ⟨Z, Submodule.mem_top⟩)ᵀ * M
theorem hp_true (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (x y) (M) : hp (CoefficientMatrixAction h) true x y M = (DualDerivMatrix (xiU h)).map q1 x y M := by
  obtain ⟨e1, e2⟩ := dWE (hwA (isHW_xiU h)) (coef (hwA (isHW_xiU h))) x y
  simp only [hp, CoefficientMatrixAction, generalLinearCoefficientSystem_dW, Eab, e1, e2, if_true, map_apply, q1_ap, DualDerivMatrix, of_apply, transpose_add, transpose_smul,
    tk, transpose_one, nk, MatrixUnitDerivativeMatrix, transpose_neg, neg_mul, add_mul, smul_mul_assoc, smul_add, smul_neg, neg_add_rev, neg_smul, neg_neg, one_smul, smul_smul, I_mul_I]
  module
theorem hp_false (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (x y) (M) : hp (CoefficientMatrixAction h) false x y M = (-(DualDerivMatrix (xiU h))ᵀ).map q2 x y M := by
  obtain ⟨e1, e2⟩ := dWE (hwA (isHW_xiU h)) (coef (hwA (isHW_xiU h))) x y
  simp only [hp, CoefficientMatrixAction, generalLinearCoefficientSystem_dW, Eab, e1, e2, Bool.false_eq_true, if_false, map_apply, q2_ap, DualDerivMatrix, of_apply, transpose_add, transpose_smul,
    tk, transpose_one, MatrixUnitDerivativeMatrix, transpose_neg, Matrix.neg_apply, transpose_apply, neg_neg, neg_mul, add_mul, smul_mul_assoc, smul_add, smul_neg, neg_add_rev, neg_smul, one_smul, smul_smul, I_mul_I]
  module
theorem exists_gelfandInvariant_eq_smul (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (b r : Bool) (k : ℕ) : ∃ c : ℂ, ∀ M, gelfandInvariant₂ (CoefficientMatrixAction h) b r k M = c • M := by
  have s1 := sc_Yd_of_isHW (isHW_xiU h)
  have s2 := Ydt_sc (isHW_xiU h)
  cases b
  · refine exists_gel_eq_smul _ false _ (hp_false h) (s2.neg.map q2) ?_ r k
    rw [← transpose_map, transpose_neg, transpose_transpose]
    exact s1.neg.map q2
  · refine exists_gel_eq_smul _ true _ (hp_true h) (s1.map q1) ?_ r k
    rw [← transpose_map]
    exact s2.map q1
end TwistedTraceFormula.HighestWeightScalars
namespace TwistedTraceFormula
theorem gelfandInvariantHighestWeight_holds : GelfandInvariantHighestWeight := fun N d a ξ hξ h r k => by
  obtain ⟨c, hc⟩ := HighestWeightScalars.exists_gelfandInvariant_eq_smul hξ h r k
  rcases isEmpty_or_nonempty (Fin d × Fin d) with e | e
  · exact Subsingleton.elim _ _
  · have g := hc 1
    have c0 : (Fintype.card (Fin d × Fin d) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have : cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem hξ) h r k = c := by
      rw [cW]
      refine (congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M.trace / (Fintype.card (Fin d × Fin d) : ℂ)) g).trans ?_
      simp only [trace_smul, trace_one, smul_eq_mul]
      exact mul_div_cancel_right₀ _ c0
    rw [this]
    exact g
end TwistedTraceFormula
end
end
