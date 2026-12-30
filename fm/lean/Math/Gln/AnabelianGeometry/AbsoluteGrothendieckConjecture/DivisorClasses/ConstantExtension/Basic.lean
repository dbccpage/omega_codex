import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}

theorem intermediateField_eq_top_of_isConstExt (hι : IsConstExt k k' ι) (M : IntermediateField k' F') (hM : ∀ f : F, ι f ∈ M) : M = ⊤ := by
  have hx : algebraMap (RatFunc k') F' RatFunc.X ∈ M := by
    have := hM (algebraMap (RatFunc k) F RatFunc.X)
    rwa [hι.base, constExtResidue_constExt_X] at this
  have hp : ∀ p : Polynomial k', algebraMap (RatFunc k') F' (algebraMap (Polynomial k') (RatFunc k') p) ∈ M := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add, map_add]; exact add_mem hp hr
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      exact mul_mem (M.algebraMap_mem c) (pow_mem hx n)
  have hc : ∀ c : RatFunc k', algebraMap (RatFunc k') F' c ∈ M := by
    intro c
    rw [← RatFunc.num_div_denom c, map_div₀]
    exact div_mem (hp _) (hp _)
  obtain ⟨n, b, b', hb⟩ := disj_basis hι
  refine top_le_iff.1 fun z _ => ?_
  rw [← b'.sum_repr z]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, hb]
  exact mul_mem (hc _) (hM _)

theorem mem_span_image_ker_of_isConstExt (hι : IsConstExt k k' ι) (P : Submodule k F) (T : F → F) (T' : F' →ₗ[k'] F')
    (hT : ∀ f : F, T' (ι f) = ι (T f)) {z : F'} (hz : z ∈ Submodule.span k' (ι '' (P : Set F))) (h0 : T' z = 0) :
    z ∈ Submodule.span k' (ι '' {f : F | f ∈ P ∧ T f = 0}) := by
  obtain ⟨m, c, f, hc, hfP, rfl⟩ := exists_linearIndependent_repr_of_mem_span_image hι _ hz
  have h1 : ∀ j, T (f j) = 0 := pt_indep hι m c (fun j => T (f j)) hc (by
    rw [← h0, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, hT])
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f j, ⟨hfP j, h1 j⟩, rfl⟩)

theorem finrank_span_image_of_isConstExt (hι : IsConstExt k k' ι) (P : Submodule k F) [FiniteDimensional k P]
    [FiniteDimensional k' (Submodule.span k' (ι '' (P : Set F)))] :
    Module.finrank k' (Submodule.span k' (ι '' (P : Set F))) = Module.finrank k P :=
  le_antisymm (ex_dim_le hι P) (ex_dim_ge hι P _ Submodule.subset_span)

theorem span_image_WW_zero_of_isConstExt (hι : IsConstExt k k' ι) :
    (Submodule.span k' (ι '' WW (0 : Dv k F)) : Set F') = WW (0 : Dv k' F') :=
  ((ext (k := k) (F := F) k' F' ι hι).2 0 0 (fun _ _ _ => rfl) (fun _ _ => rfl)).2.2.2.2

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
