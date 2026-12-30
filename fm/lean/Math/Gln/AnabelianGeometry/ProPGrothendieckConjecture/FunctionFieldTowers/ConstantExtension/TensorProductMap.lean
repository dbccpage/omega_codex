import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part02

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open scoped TensorProduct

def tensorProductMul {k K U : Type} (k' : Type) [Field k] [Field k'] [Field K] [Field U] [Algebra k k'] [Algebra k K] [Algebra k' U]
    [Algebra k U] [IsScalarTower k k' U] (J : K →ₐ[k] U) : k' ⊗[k] K →ₐ[k'] U :=
  Algebra.TensorProduct.lift (Algebra.ofId k' U) J (fun _ _ => Commute.all _ _)

theorem tensorProductMul_tmul {k k' K U : Type} [Field k] [Field k'] [Field K] [Field U] [Algebra k k'] [Algebra k K] [Algebra k' U]
    [Algebra k U] [IsScalarTower k k' U] (J : K →ₐ[k] U) (c : k') (z : K) :
    tensorProductMul k' J (c ⊗ₜ z) = algebraMap k' U c * J z := by
  simp [tensorProductMul, Algebra.ofId_apply]

theorem Cx_of_injective_tensorProductMul {k k' K U : Type} [Field k] [Field k'] [Field K] [Field U] [Algebra k k'] [Algebra k K] [Algebra k' U]
    [Algebra k U] [IsScalarTower k k' U] (J : K →ₐ[k] U) (hg : adjoin k' (Set.range J) = ⊤)
    (hi : Function.Injective (tensorProductMul k' J)) : Cx (algebraMap k k') (J : K →+* U) where
  cst c := by simp [← IsScalarTower.algebraMap_apply]
  gen := hg
  ld n z hz := by
    have h := (Module.Flat.linearIndependent_one_tmul (S := k') hz).map' (tensorProductMul k' J).toLinearMap
      (LinearMap.ker_eq_bot.2 hi)
    convert! h using 1
    ext i
    simp [tensorProductMul_tmul]
  ld' n c z hc hz := by
    have hc' : LinearIndependent k c := by
      rw [Fintype.linearIndependent_iff]
      intro e he i
      rw [hc e (by simpa [Algebra.smul_def] using he)]; rfl
    have h := Fintype.linearIndependent_iff.1 (Module.Flat.linearIndependent_one_tmul (S := K) hc') z
    have h0 : (∑ i, c i ⊗ₜ[k] z i) = 0 := hi (by simpa [tensorProductMul_tmul] using hz)
    funext i
    refine h ?_ i
    have := congrArg (TensorProduct.comm k k' K) h0
    simpa [TensorProduct.smul_tmul'] using this

theorem exists_constant_field_extension (k k' : Type) [Field k] [IsAlgClosed k] [Field k'] : ConstantExtensionExists k k' := by
  intro ι K _ _
  let := ι.toAlgebra
  have := isDomain_tensorProduct_fields k k' K
  let J : K →ₐ[k] FractionRing (k' ⊗[k] K) :=
    (IsScalarTower.toAlgHom k (k' ⊗[k] K) _).comp Algebra.TensorProduct.includeRight
  have hψ : ∀ w, tensorProductMul k' J w = algebraMap (k' ⊗[k] K) _ w := by
    intro w
    induction w with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul c z =>
      rw [tensorProductMul_tmul, IsScalarTower.algebraMap_apply k' (k' ⊗[k] K)]
      simp [J, ← map_mul]
  refine ⟨FractionRing (k' ⊗[k] K), inferInstance, inferInstance, J, Cx_of_injective_tensorProductMul J ?_ ?_⟩
  · have hm : ∀ w, algebraMap (k' ⊗[k] K) (FractionRing (k' ⊗[k] K)) w ∈ adjoin k' (Set.range J) := by
      intro w
      rw [← hψ]
      induction w with
      | zero => simp
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | tmul c z =>
        rw [tensorProductMul_tmul]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨z, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (k' ⊗[k] K) y
    exact div_mem (hm a) (hm b)
  · intro a b hab
    rw [hψ, hψ] at hab
    exact IsFractionRing.injective _ _ hab

end ProPGrothendieck
