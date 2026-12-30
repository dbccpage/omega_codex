import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.KuranishiAtP
open TensorProduct

set_option maxHeartbeats 1000000 in
theorem isDomain_tensor_of_finite {K L F : Type} [Field K] [CommRing L] [IsDomain L] [Algebra K L] [Field F]
    [Algebra K F] (h : ∀ (K' : Type) [CommRing K'] [Algebra K K'] [Module.Finite K K'], IsField K' → IsDomain (K' ⊗[K] L)) :
    IsDomain (F ⊗[K] L) := by
  classical
  have : Nontrivial (F ⊗[K] L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K F L
      (algebraMap K F).injective (algebraMap K L).injective
  suffices NoZeroDivisors (F ⊗[K] L) from NoZeroDivisors.to_isDomain _
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨Sx, rfl⟩ := TensorProduct.exists_finsupp_left x
  obtain ⟨Sy, rfl⟩ := TensorProduct.exists_finsupp_left y
  let A : Subalgebra K F := Algebra.adjoin K ((Sx.support ∪ Sy.support : Finset F) : Set F)
  have hA : A.FG := ⟨_, rfl⟩
  have : Algebra.FiniteType K A := (Subalgebra.fg_iff_finiteType A).1 hA
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  let ι : A ⊗[K] L →ₐ[K] F ⊗[K] L := Algebra.TensorProduct.map A.val (AlgHom.id K L)
  have ιinj : Function.Injective ι := by
    have e : (ι : A ⊗[K] L → F ⊗[K] L) = LinearMap.rTensor L A.val.toLinearMap := by
      funext z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a l => simp [ι]
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [e]
    exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  have lift : ∀ S : F →₀ L, (∀ m ∈ S.support, m ∈ A) → ∃ z, ι z = S.sum fun m n => m ⊗ₜ[K] n := by
    intro S hS
    refine ⟨∑ m ∈ S.support.attach, (⟨m.1, hS m.1 m.2⟩ : A) ⊗ₜ[K] S m.1, ?_⟩
    rw [map_sum, Finsupp.sum, ← Finset.sum_attach S.support (fun m => m ⊗ₜ[K] S m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [ι]
  obtain ⟨x', hx'⟩ := lift Sx fun m hm => Algebra.subset_adjoin (by simp [hm])
  obtain ⟨y', hy'⟩ := lift Sy fun m hm => Algebra.subset_adjoin (by simp [hm])
  have hx0 : x' ≠ 0 := fun h0 => hne.1 (by rw [← hx', h0, map_zero])
  have hy0 : y' ≠ 0 := fun h0 => hne.2 (by rw [← hy', h0, map_zero])
  have hxy' : x' * y' = 0 := ιinj (by rw [map_mul, hx', hy', hxy, map_zero])
  let b := Module.Free.chooseBasis K L
  let bA := Algebra.TensorProduct.basis A b
  obtain ⟨i, hi⟩ : ∃ i, bA.repr x' i ≠ 0 := by
    by_contra! H
    exact hx0 (bA.repr.map_eq_zero_iff.1 (Finsupp.ext H))
  obtain ⟨j, hj⟩ : ∃ j, bA.repr y' j ≠ 0 := by
    by_contra! H
    exact hy0 (bA.repr.map_eq_zero_iff.1 (Finsupp.ext H))
  have hac : bA.repr x' i * bA.repr y' j ≠ 0 := mul_ne_zero hi hj
  have hjac : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  obtain ⟨m, hm, hacm⟩ : ∃ m : Ideal A, m.IsMaximal ∧ bA.repr x' i * bA.repr y' j ∉ m := by
    by_contra! H
    apply hac
    have : bA.repr x' i * bA.repr y' j ∈ (⊥ : Ideal A).jacobson := Ideal.mem_sInf.2 fun J hJ => H J hJ.2
    rwa [hjac, Ideal.mem_bot] at this
  have : Algebra.FiniteType K (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  have : Module.Finite K (A ⧸ m) := by
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    exact finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  have hD : IsDomain ((A ⧸ m) ⊗[K] L) := h (A ⧸ m) ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm)
  let π : A ⊗[K] L →ₐ[K] (A ⧸ m) ⊗[K] L := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K m) (AlgHom.id K L)
  have hπ : ∀ z k, (Algebra.TensorProduct.basis (A ⧸ m) b).repr (π z) k = Ideal.Quotient.mk m (bA.repr z k) := by
    intro z k
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a l => simp [π, bA, Algebra.TensorProduct.basis_repr_tmul, Ideal.Quotient.mk_algebraMap]
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
  have hx1 : π x' ≠ 0 := fun h0 => hacm (m.mul_mem_right _ (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [← hπ, h0]; simp)))
  have hy1 : π y' ≠ 0 := fun h0 => hacm (m.mul_mem_left _ (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [← hπ, h0]; simp)))
  exact mul_ne_zero hx1 hy1 (by rw [← map_mul, hxy', map_zero])

end ArtinAllFieldsProofs.KuranishiAtP
