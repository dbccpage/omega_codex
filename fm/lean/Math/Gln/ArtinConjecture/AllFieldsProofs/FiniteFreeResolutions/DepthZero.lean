import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.Schanuel
set_option autoImplicit false

namespace ArtinAllFieldsProofs.HomStack

open IsLocalRing TensorProduct

variable {A : Type} [CommRing A] [IsLocalRing A]

theorem mem_smul_top_of_one_tmul_eq_zero {F : Type} [AddCommGroup F] [Module A F] {w : F}
    (h : (1 : ResidueField A) ⊗ₜ[A] w = 0) : w ∈ (maximalIdeal A • ⊤ : Submodule A F) := by
  let e := TensorProduct.quotTensorEquivQuotSMul F (maximalIdeal A)
  have h' : e ((Ideal.Quotient.mk (maximalIdeal A) 1) ⊗ₜ[A] w) = 0 := by
    have : ((Ideal.Quotient.mk (maximalIdeal A) 1) ⊗ₜ[A] w) = 0 := h
    rw [this, map_zero]
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul] at h'
  exact (Submodule.Quotient.mk_eq_zero _).1 h'

theorem smul_eq_zero_of_mem {F : Type} [AddCommGroup F] [Module A F] {s : A}
    (hs : ∀ a ∈ maximalIdeal A, a * s = 0) {w : F} (hw : w ∈ (maximalIdeal A • ⊤ : Submodule A F)) : s • w = 0 := by
  refine Submodule.smul_induction_on hw (fun a ha m _ => ?_) (fun x y hx hy => ?_)
  · rw [smul_smul, mul_comm, hs a ha, zero_smul]
  · rw [smul_add, hx, hy, add_zero]

theorem lTensor_subtype_injective {F : Type} [AddCommGroup F] [Module A F] (K : Submodule A F)
    [Module.Free A K] [Module.Finite A K] {s : A} (hs0 : s ≠ 0) (hs : ∀ a ∈ maximalIdeal A, a * s = 0) :
    Function.Injective (LinearMap.lTensor (ResidueField A) K.subtype) := by
  let b := Module.Free.chooseBasis A K
  have : Fintype (Module.Free.ChooseBasisIndex A K) := Fintype.ofFinite _
  let bk := Algebra.TensorProduct.basis (ResidueField A) b
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  choose a ha using fun i => residue_surjective (R := A) (bk.repr t i)
  have ht' : t = ∑ i, (residue A (a i)) • ((1 : ResidueField A) ⊗ₜ[A] (b i)) := by
    conv_lhs => rw [← bk.sum_repr t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha i, Algebra.TensorProduct.basis_apply]
  have hsmul : ∀ i, residue A (a i) • ((1 : ResidueField A) ⊗ₜ[A] b i) = a i • ((1 : ResidueField A) ⊗ₜ[A] b i) :=
    fun i => by rw [← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  have ht2 : t = (1 : ResidueField A) ⊗ₜ[A] (∑ i, a i • b i) := by
    rw [ht']; simp_rw [hsmul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum]
  have hw : (1 : ResidueField A) ⊗ₜ[A] ((∑ i, a i • b i : K) : F) = 0 := by
    rw [ht2, LinearMap.lTensor_tmul, Submodule.subtype_apply] at ht; exact ht
  have h1 := smul_eq_zero_of_mem hs (mem_smul_top_of_one_tmul_eq_zero hw)
  have h2 : s • (∑ i, a i • b i : K) = 0 := by
    ext; simpa using h1
  have e1 : (∑ i, a i • b i : K) = b.equivFun.symm a := by rw [b.equivFun_symm_apply]
  have h3 : ∀ i, s * a i = 0 := fun i => by
    have := congrArg (fun x => b.equivFun x i) h2
    simp only [e1, ← LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, map_zero] at this
    simpa using this
  have h4 : ∀ i, a i ∈ maximalIdeal A := fun i => by
    by_contra hi
    have hu : IsUnit (a i) := (IsLocalRing.mem_maximalIdeal _ |>.not.1 hi) |> not_not.1
    exact hs0 (hu.mul_left_eq_zero.1 (h3 i))
  rw [ht']
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(residue_eq_zero_iff (a i)).2 (h4 i), zero_smul]

variable [IsNoetherianRing A]

theorem free_of_depth_zero (hm : maximalIdeal A ∈ associatedPrimes A A) {M : Type} [AddCommGroup M] [Module A M]
    {n : ℕ} (h : HasFiniteFreeResolution₂ A M n) : Module.Free A M := by
  obtain ⟨-, s, hsm⟩ := (isAssociatedPrime_iff (R := A) (M := A)).1 hm
  have hs : ∀ a ∈ maximalIdeal A, a * s = 0 := fun a ha => by
    rw [hsm] at ha
    simpa [Submodule.mem_colon_singleton, smul_eq_mul] using ha
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : (1 : A) ∈ maximalIdeal A := by rw [hsm]; simp [Submodule.mem_colon_singleton]
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 this)
  induction n generalizing M with
  | zero => exact h.2
  | succ n ih =>
    obtain ⟨hfin, r, g, hg, hk⟩ := h
    have := HasFiniteFreeResolution₂.finite (A := A) (M := LinearMap.ker g) hk
    have := ih hk
    exact Module.free_of_lTensor_residueField_injective (LinearMap.ker g).subtype g hg
      (LinearMap.exact_subtype_ker_map g) (lTensor_subtype_injective _ hs0 hs)

end ArtinAllFieldsProofs.HomStack
