import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
open CategoryTheory Limits Opposite IsLocalRing TensorProduct

variable {R : Type} [CommRing R]

private theorem dualTensorHom_injective' {N M : Type} [AddCommGroup N] [Module R N] [AddCommGroup M]
    [Module R M] [Module.Free R M] : Function.Injective (dualTensorHom R N M) := by
  intro X Y hXY
  rw [← sub_eq_zero]
  have h0 : dualTensorHom R N M (X - Y) = 0 := by rw [map_sub, hXY, sub_self]
  generalize X - Y = Z at h0 ⊢
  let b := Module.Free.chooseBasis R M
  let e : Module.Dual R N ⊗[R] M ≃ₗ[R] (Module.Free.ChooseBasisIndex R M →₀ Module.Dual R N) :=
    TensorProduct.congr (LinearEquiv.refl R _) b.repr ≪≫ₗ
      TensorProduct.finsuppScalarRight R R (Module.Dual R N) (Module.Free.ChooseBasisIndex R M)
  have key : ∀ (Z : Module.Dual R N ⊗[R] M) (x : N) j, e Z j x = b.repr (dualTensorHom R N M Z x) j := by
    intro Z x j
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul φ m =>
      simp [e, dualTensorHom_apply, mul_comm]
    | add a c ha hc => simp only [map_add, Finsupp.add_apply, LinearMap.add_apply, ha, hc]
  have : e Z = 0 := by
    ext j x
    rw [key, h0]
    simp
  simpa using congrArg e.symm this

private theorem contract_add_dualMap {M : Type} [AddCommGroup M] [Module R M] (A B : M →ₗ[R] M)
    (t : Module.Dual R M ⊗[R] M) :
    contractLeft R M (TensorProduct.map (A + B).dualMap LinearMap.id t) =
      contractLeft R M (TensorProduct.map A.dualMap LinearMap.id t) +
        contractLeft R M (TensorProduct.map B.dualMap LinearMap.id t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ m => simp [contractLeft_apply, LinearMap.dualMap_apply]
  | add a c ha hc => simp only [map_add, ha, hc]; ring

private theorem contract_swap {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R M] (d : N →ₗ[R] M) (k : M →ₗ[R] N) (t : Module.Dual R M ⊗[R] M)
    (t' : Module.Dual R N ⊗[R] N) (hc : d ∘ₗ dualTensorHom R N N t' = dualTensorHom R M M t ∘ₗ d) :
    contractLeft R M (TensorProduct.map (d ∘ₗ k).dualMap LinearMap.id t) =
      contractLeft R N (TensorProduct.map (k ∘ₗ d).dualMap LinearMap.id t') := by
  have E3 : ∀ t : Module.Dual R M ⊗[R] M,
      dualTensorHom R N M (TensorProduct.map d.dualMap LinearMap.id t) = dualTensorHom R M M t ∘ₗ d := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => ext; simp
    | tmul φ m => ext x; simp [LinearMap.dualMap_apply]
    | add a c ha hc => rw [map_add, map_add, ha, hc, map_add, LinearMap.add_comp]
  have E4 : ∀ t' : Module.Dual R N ⊗[R] N,
      dualTensorHom R N M (TensorProduct.map LinearMap.id d t') = d ∘ₗ dualTensorHom R N N t' := by
    intro t'
    induction t' using TensorProduct.induction_on with
    | zero => ext; simp
    | tmul φ m => ext x; simp
    | add a c ha hc => rw [map_add, map_add, ha, hc, map_add, LinearMap.comp_add]
  have hX : TensorProduct.map d.dualMap LinearMap.id t = TensorProduct.map LinearMap.id d t' :=
    dualTensorHom_injective' (by rw [E3, E4, hc])
  have E1 : ∀ t : Module.Dual R M ⊗[R] M,
      contractLeft R M (TensorProduct.map (d ∘ₗ k).dualMap LinearMap.id t) =
        contractLeft R N (TensorProduct.map LinearMap.id k (TensorProduct.map d.dualMap LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul φ m => simp [contractLeft_apply, LinearMap.dualMap_apply]
    | add a c ha hc => simp only [map_add, ha, hc]
  have E2 : ∀ t' : Module.Dual R N ⊗[R] N,
      contractLeft R N (TensorProduct.map (k ∘ₗ d).dualMap LinearMap.id t') =
        contractLeft R N (TensorProduct.map LinearMap.id k (TensorProduct.map LinearMap.id d t')) := by
    intro t'
    induction t' using TensorProduct.induction_on with
    | zero => simp
    | tmul φ m => simp [contractLeft_apply, LinearMap.dualMap_apply]
    | add a c ha hc => simp only [map_add, ha, hc]
  rw [E1, E2, hX]

theorem finsum_contract_nullHomotopic (C : ChainComplex (ModuleCat.{0} R) ℕ) [∀ i, Module.Free R (C.X i)]
    (t : ∀ i, Module.Dual R (C.X i) ⊗[R] C.X i) (ht : ∃ d, ∀ i, d ≤ i → t i = 0) (T : C ⟶ C)
    (hT : ∀ i, (T.f i).hom = dualTensorHom R _ _ (t i)) (k : ∀ i j, C.X i ⟶ C.X j) :
    ∑ᶠ i : ℕ, (-1) ^ i * contractLeft R _
      (TensorProduct.map ((Homotopy.nullHomotopicMap k).f i).hom.dualMap LinearMap.id (t i)) = 0 := by
  obtain ⟨D, hD⟩ := ht
  set term : ℕ → R := fun i => (-1) ^ i * contractLeft R _
      (TensorProduct.map ((Homotopy.nullHomotopicMap k).f i).hom.dualMap LinearMap.id (t i)) with hterm
  let a : ℕ → R := fun i => contractLeft R _
      (TensorProduct.map ((C.d (i + 1) i).hom ∘ₗ (k i (i + 1)).hom).dualMap LinearMap.id (t i))
  let b : ℕ → R := fun i => contractLeft R _
      (TensorProduct.map ((k i (i + 1)).hom ∘ₗ (C.d (i + 1) i).hom).dualMap LinearMap.id (t (i + 1)))
  have hab : ∀ i, a i = b i := by
    intro i
    apply contract_swap
    have := congrArg ModuleCat.Hom.hom (T.comm (i + 1) i)
    simp only [ModuleCat.hom_comp] at this
    rw [← hT, ← hT]
    exact this
  have h0 : term 0 = a 0 := by
    simp only [hterm, pow_zero, one_mul, a]
    rw [Homotopy.nullHomotopicMap_f_of_not_rel_left (c := ComplexShape.down ℕ) (k₁ := 1) (by simp)
      (by intro l; simp) k]
    rfl
  have hs : ∀ i, term (i + 1) = (-1) ^ (i + 1) * (b i + a (i + 1)) := by
    intro i
    simp only [hterm, a, b]
    rw [Homotopy.nullHomotopicMap_f (c := ComplexShape.down ℕ) (k₂ := i + 2) (k₁ := i + 1) (k₀ := i)
      (by simp) (by simp) k]
    rw [ModuleCat.hom_add, contract_add_dualMap]
    rfl
  have hsum : ∀ n, ∑ i ∈ Finset.range (n + 1), term i = (-1) ^ n * a n := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hs, hab n]
      ring
  have hzero : ∀ i, D ≤ i → term i = 0 := by
    intro i hi
    simp [hterm, hD i hi]
  rw [finsum_eq_sum_of_support_subset term (s := Finset.range (D + 1)) ?_, hsum]
  · simp [a, hD D le_rfl]
  · intro i hi
    simp only [Function.mem_support] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact hi (hzero i (by omega))

end ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
