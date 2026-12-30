import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part08

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw dw_generator freeAlgebraDerivation_one freeAlgebraDerivation_mul)
theorem dw_mem_pow_add {R I : Type} [CommRing R] {δ : I → FreeAlgebra R I} {V : Submodule R (FreeAlgebra R I)} (e : V = Submodule.span R (Set.range (FreeAlgebra.ι R))) {m n t}
    (d : ∀ c, δ c ∈ V ^ (m + 1)) (h : t ∈ V ^ n) : dw δ t ∈ V ^ (m + n) := by
  refine Submodule.pow_induction_on_left' _ (C := fun c x _ => dw δ x ∈ V ^ (m + c)) (fun r => ?_) (fun x y i _ _ a b => by rw [map_add]; exact add_mem a b) (fun y hy i x hx k => ?_) h
  · simp [Algebra.algebraMap_eq_smul_one, freeAlgebraDerivation_one]
  · have : V ≤ (V ^ (m + 1)).comap (dw δ) := e.le.trans (Submodule.span_le.2 (by rintro _ ⟨c, rfl⟩; simpa [dw_generator] using d c))
    rw [freeAlgebraDerivation_mul]
    refine add_mem ?_ ?_
    · rw [show m + i.succ = m + 1 + i by omega, pow_add]; exact Submodule.mul_mem_mul (this hy) hx
    · rw [show m + i.succ = m + i + 1 by omega, pow_succ']; exact Submodule.mul_mem_mul hy k
theorem genusZero_SH_holds : SymbolsHomogeneousScalarInvariant := fun R _ k o v => by
  generalize e : Submodule.span R (Set.range (FreeAlgebra.ι R : Fin k → _)) = V
  have g : ∀ c, FreeAlgebra.ι R c ∈ V := fun c => e ▸ Submodule.subset_span ⟨c, rfl⟩
  have b : ∀ {m n s t}, s ∈ V ^ m → t ∈ V ^ n → s * t - t * s ∈ V ^ (m + n) := fun a b =>
    sub_mem (by rw [pow_add]; exact Submodule.mul_mem_mul a b) (by rw [add_comm, pow_add]; exact Submodule.mul_mem_mul b a)
  induction v with
  | ih1 d =>
    refine fun c => ⟨?_, fun S A _ _ _ _ y => ?_⟩ <;> simp only [sz1] <;> split_ifs <;> simp [g, FreeMagma.length]
  | ih2 v w hv hw =>
    intro c
    simp only [← FreeMagma.mul_eq, sz1]
    refine ⟨sub_mem (sub_mem (dw_mem_pow_add e.symm (fun d => b (hv d).1 ((pow_one V).symm ▸ g d)) (hw c).1) ?_) (b (hv c).1 (hw c).1), fun S A _ _ _ _ y => ?_⟩
    · rw [FreeMagma.length, add_comm]; exact dw_mem_pow_add e.symm (fun d => b (hw d).1 ((pow_one V).symm ▸ g d)) (hv c).1
    · simp only [map_sub, map_mul, lift_dw_eq_dualNumberLift_snd, freeAlgebraDualNumberLift, Function.comp_def, FreeAlgebra.lift_ι_apply, fun c => (hv c).2 S, fun c => (hw c).2 S]
end ProPGrothendieck.SurfaceGroupOuterActions.K
