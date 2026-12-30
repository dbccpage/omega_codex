import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open scoped TensorProduct

theorem exists_algHom_apply_ne_zero_of_finiteType {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[k] k, φ a ≠ 0 := by
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have hb : (⊥ : Ideal A).jacobson = ⊥ := hJ.out (Ideal.isPrime_bot (α := A)).isRadical
  have : a ∉ (⊥ : Ideal A).jacobson := by rw [hb]; simpa using ha
  rw [Ideal.jacobson, Ideal.mem_sInf] at this
  push Not at this
  obtain ⟨m, ⟨-, hm⟩, ham⟩ := this
  let := Ideal.Quotient.field m
  have hf : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have hbij : Function.Bijective (Algebra.ofId k (A ⧸ m)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨(AlgEquiv.ofBijective _ hbij).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  simpa [Ideal.Quotient.eq_zero_iff_mem] using ham

theorem tensorProduct_eq_zero_or_eq_zero_of_finiteType {k A K : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Field K] [Algebra k K] (u v : A ⊗[k] K) (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hu, hv⟩ := hc
  let B := Module.Basis.ofVectorSpace k K
  let C := Algebra.TensorProduct.basis A B
  obtain ⟨i, hi⟩ : ∃ i, C.repr u i ≠ 0 := by
    by_contra hc; push Not at hc; exact hu (C.repr.injective (by ext i; simp [hc]))
  obtain ⟨j, hj⟩ : ∃ i, C.repr v i ≠ 0 := by
    by_contra hc; push Not at hc; exact hv (C.repr.injective (by ext i; simp [hc]))
  obtain ⟨φ, hφ⟩ := exists_algHom_apply_ne_zero_of_finiteType (k := k) (mul_ne_zero hi hj)
  let Φ : A ⊗[k] K →ₐ[k] K := Algebra.TensorProduct.lift ((Algebra.ofId k K).comp φ) (AlgHom.id k K)
    (fun _ _ => Commute.all _ _)
  have key : ∀ (w : A ⊗[k] K) i, B.repr (Φ w) i = φ (C.repr w i) := by
    intro w i
    induction w with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a z =>
      simp [Φ, C, Algebra.ofId_apply, ← Algebra.smul_def, Algebra.TensorProduct.basis_repr_tmul]
  have h2 : Φ u * Φ v = 0 := by rw [← map_mul, h, map_zero]
  rw [map_mul, ← key, ← key] at hφ
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> simp [h3] at hφ

theorem exists_finset_mem_range_tensorProduct_map {k A K : Type} [Field k] [CommRing A] [Algebra k A] [Field K] [Algebra k K] (u : A ⊗[k] K) :
    ∃ s : Finset A, ∀ S : Subalgebra k A, (s : Set A) ⊆ S →
      u ∈ (Algebra.TensorProduct.map S.val (AlgHom.id k K)).range := by
  classical
  induction u with
  | zero => exact ⟨∅, fun S _ => zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun S hS => add_mem (hs S ?_) (ht S ?_)⟩
    · exact subset_trans (by simp) hS
    · exact subset_trans (by simp) hS
  | tmul a z => exact ⟨{a}, fun S hS => ⟨(⟨a, hS (by simp)⟩ : S) ⊗ₜ z, by simp⟩⟩

theorem isDomain_tensorProduct_fields (k : Type) [Field k] [IsAlgClosed k] : TensorProductFieldsIsDomain k := by
  classical
  intro A K _ _ _ _
  have : NoZeroDivisors (A ⊗[k] K) := ⟨fun {u v} h => by
    obtain ⟨s, hs⟩ := exists_finset_mem_range_tensorProduct_map u
    obtain ⟨t, ht⟩ := exists_finset_mem_range_tensorProduct_map v
    let S := Algebra.adjoin k ((s ∪ t : Finset A) : Set A)
    have : Algebra.FiniteType k S := (Subalgebra.fg_iff_finiteType _).1 ⟨_, rfl⟩
    obtain ⟨u', rfl⟩ := hs S (subset_trans (by simp) Algebra.subset_adjoin)
    obtain ⟨v', rfl⟩ := ht S (subset_trans (by simp) Algebra.subset_adjoin)
    have hinj : Function.Injective (Algebra.TensorProduct.map S.val (AlgHom.id k K)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := K) S.val.toLinearMap Subtype.val_injective
    have h' : u' * v' = 0 := hinj (by rw [map_mul, map_zero]; exact h)
    rcases tensorProduct_eq_zero_or_eq_zero_of_finiteType u' v' h' with h | h <;> simp [h]⟩
  have : Nontrivial (A ⊗[k] K) :=
    (Algebra.TensorProduct.includeRight_injective (R := k) (A := A) (B := K) (algebraMap k A).injective).nontrivial
  exact NoZeroDivisors.to_isDomain _

end ProPGrothendieck
