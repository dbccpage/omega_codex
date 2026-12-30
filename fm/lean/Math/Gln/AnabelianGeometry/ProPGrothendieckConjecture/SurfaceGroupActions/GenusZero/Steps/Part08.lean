import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.BracketSymbolStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.FreeAlgebraNaturality

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw dw_generator freeAlgebraDerivation_one freeAlgebraDerivation_mul)
open ProPGrothendieck.SurfaceGroupOuterActions.B (matrixOfDualParts fst_matrixOfDualParts snd_matrixOfDualParts matrixOfDualParts_mul)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {C I : Type} [CommRing C]
def freeAlgebraDualNumberLift (C : Type) [CommRing C] {R : Type} [Ring R] [Algebra C R] (x a : I → R) : FreeAlgebra C I →ₐ[C] DualNumber R := FreeAlgebra.lift C fun c => .inl (x c) + .inr (a c)
section
variable {R : Type} [Ring R] [Algebra C R] (x a b : I → R)
theorem dualNumberLift_generator (c) : freeAlgebraDualNumberLift C x a (.ι C c) = .inl (x c) + .inr (a c) := FreeAlgebra.lift_ι_apply _ _
theorem fst_dualNumberLift₂ (t) : (freeAlgebraDualNumberLift C x a t).fst = FreeAlgebra.lift C x t := by
  induction t using FreeAlgebra.induction <;> simp [*, dualNumberLift_generator, Algebra.algebraMap_eq_smul_one]
theorem lift_dw_eq_dualNumberLift_snd (δ t) : FreeAlgebra.lift C x (dw δ t) = (freeAlgebraDualNumberLift C x (FreeAlgebra.lift C x ∘ δ) t).snd := by
  induction t using FreeAlgebra.induction <;> simp [*, dualNumberLift_generator, fst_dualNumberLift₂, Algebra.algebraMap_eq_smul_one, dw_generator, freeAlgebraDerivation_one, freeAlgebraDerivation_mul, add_comm]
theorem dualNumberLift_snd_snd_comm (t) : (freeAlgebraDualNumberLift C (fun c => (.inl (x c) + .inr (a c) : DualNumber R)) (fun c => .inl (b c)) t).snd.fst = (freeAlgebraDualNumberLift C x b t).snd ∧
    (freeAlgebraDualNumberLift C (fun c => (.inl (x c) + .inr (b c) : DualNumber R)) (fun c => .inl (a c)) t).snd.fst = (freeAlgebraDualNumberLift C x a t).snd ∧
    (freeAlgebraDualNumberLift C (fun c => (.inl (x c) + .inr (a c) : DualNumber R)) (fun c => .inl (b c)) t).snd.snd = (freeAlgebraDualNumberLift C (fun c => (.inl (x c) + .inr (b c) : DualNumber R)) (fun c => .inl (a c)) t).snd.snd := by
  have e : ∀ a : I → R, (FreeAlgebra.lift C fun c => (.inl (x c) + .inr (a c) : DualNumber R)) = freeAlgebraDualNumberLift C x a := fun _ => rfl
  induction t using FreeAlgebra.induction <;> simp [*, dualNumberLift_generator, fst_dualNumberLift₂, Algebra.algebraMap_eq_smul_one, -DualNumber.inr_eq_smul_eps]
  abel
end
variable [Fintype I]
def isTraceSymmetric (u : I → FreeAlgebra C I) : Prop := ∀ (R : Type) [Ring R] [Algebra C R] (τ : R →+ C), (∀ s t, τ (s * t) = τ (t * s)) → ∀ x a b : I → R,
  ∑ c, τ (b c * (freeAlgebraDualNumberLift C x a (u c)).snd) = ∑ c, τ (a c * (freeAlgebraDualNumberLift C x b (u c)).snd)
def isCyclicGradient (f : FreeAlgebra C I) (u : I → FreeAlgebra C I) : Prop := ∀ (R : Type) [Ring R] [Algebra C R] (τ : R →+ C), (∀ s t, τ (s * t) = τ (t * s)) → ∀ x a : I → R,
  τ (freeAlgebraDualNumberLift C x a f).snd = -∑ c, τ (a c * FreeAlgebra.lift C x (u c))
theorem isTraceSymmetric_of_isCyclicGradient {f} {u : I → FreeAlgebra C I} (h : isCyclicGradient f u) : isTraceSymmetric u := fun R _ _ τ e x a b => by
  have k := fun a b : I → R => h (DualNumber R) (τ.comp (TrivSqZeroExt.sndHom R R).toAddMonoidHom) (fun s t => by simp [e s.fst, e s.snd, add_comm]) (fun c => .inl (x c) + .inr (a c)) fun c => .inl (b c)
  have := (k a b).symm.trans ((congrArg τ (dualNumberLift_snd_snd_comm x a b f).2.2).trans (k b a))
  simpa [freeAlgebraDualNumberLift] using this
theorem isTraceSymmetric_bracket_dw_commutator {u v : I → FreeAlgebra C I} (hu : isTraceSymmetric u) (hv : isTraceSymmetric v) : isCyclicGradient (∑ c, .ι C c * (u c * v c - v c * u c))
    fun c => dw (fun d => u d * .ι C d - .ι C d * u d) (v c) - dw (fun d => v d * .ι C d - .ι C d * v d) (u c) - (u c * v c - v c * u c) := fun R _ _ τ e x a => by
  simp only [map_sub, mul_sub, lift_dw_eq_dualNumberLift_snd, Finset.sum_sub_distrib]
  rw [← hu R τ e, ← hv R τ e]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, map_sum, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [dualNumberLift_generator, fst_dualNumberLift₂, mul_add, sub_mul, mul_assoc, e (FreeAlgebra.lift C x _) (x c * _)]
  abel
end
section
variable {C : Type} [CommRing C] {k : ℕ} (o : Fin k)
theorem wordOperator_generator (a c) : sz1 (R := C) o (.of a) c = (if c = a then .ι C o else 0) + if c = o then .ι C a.1 else 0 := by
  by_cases h : c = a
  · simp [sz1, h, a.2]
  · simp [sz1, h]
theorem isTraceSymmetric_word (v) : isTraceSymmetric (sz1 (R := C) o v) := by
  induction v with
  | ih1 d => intro R _ _ τ e x a b; simp [wordOperator_generator, mul_add, Finset.sum_add_distrib, apply_ite (freeAlgebraDualNumberLift C x _), apply_ite TrivSqZeroExt.snd, apply_ite τ, dualNumberLift_generator, e (a _), add_comm]
  | ih2 v w a b => exact isTraceSymmetric_of_isCyclicGradient (isTraceSymmetric_bracket_dw_commutator a b)
theorem dualNumberLift_sum (v) : ∑ c, (sz1 (R := C) o v c * .ι C c - .ι C c * sz1 o v c) = 0 := by
  induction v with
  | ih1 d => simp [wordOperator_generator, mul_add, add_mul, Finset.sum_add_distrib, add_comm]
  | ih2 v w a b =>
    have := congrArg₂ (· - ·) (congrArg (dw fun d => sz1 o v d * .ι C d - .ι C d * sz1 o v d) b) (congrArg (dw fun d => sz1 o w d * .ι C d - .ι C d * sz1 o w d) a)
    simp only [map_sum, map_zero, sub_zero, ← Finset.sum_sub_distrib] at this
    refine (Finset.sum_congr rfl fun c _ => ?_).trans this
    rw [← FreeMagma.mul_eq, sz1]
    simp only [map_sub, freeAlgebraDerivation_mul, dw_generator]
    noncomm_ring
end
theorem lift_du_eq_lift_dualNumberLift_snd {C n I : Type} [CommRing C] [Fintype n] [DecidableEq n] (Y η : I → Matrix n n C) (t) : FreeAlgebra.lift C (du Y η) t = matrixOfDualParts (FreeAlgebra.lift C Y t) (freeAlgebraDualNumberLift C Y η t).snd := by
  induction t using FreeAlgebra.induction with
  | grade0 c => ext k l <;> by_cases h : k = l <;> simp [fst_matrixOfDualParts, snd_matrixOfDualParts, Algebra.algebraMap_eq_smul_one, one_apply, h]
  | grade1 i => simp [dualNumberLift_generator]; rfl
  | mul a b u v => simp [u, v, matrixOfDualParts_mul, fst_dualNumberLift₂, add_comm]
  | add a b u v => simp only [map_add, u, v]; rfl
theorem genusZero_HZ1_holds : BracketSymbolsAreGradients := fun C n _ _ _ k o Y η v w => by
  refine ⟨by simpa [Ring.lie_def] using congrArg (FreeAlgebra.lift C Y) (dualNumberLift_sum o v), .trans ?_ (isTraceSymmetric_bracket_dw_commutator (isTraceSymmetric_word o v) (isTraceSymmetric_word o w) _ (traceAddMonoidHom n C) trace_mul_comm Y η)⟩
  have := congrArg (fun m => (trace m).snd) (lift_du_eq_lift_dualNumberLift_snd Y η (∑ c, .ι C c * (sz1 o v c * sz1 o w c - sz1 o w c * sz1 o v c)))
  refine .trans ?_ (this.trans ?_)
  · simp only [map_sum, map_mul, map_sub, FreeAlgebra.lift_ι_apply, trace_sum, Ring.lie_def]
  · simp only [trace, TrivSqZeroExt.snd_sum]; rfl
end ProPGrothendieck.SurfaceGroupOuterActions.K
