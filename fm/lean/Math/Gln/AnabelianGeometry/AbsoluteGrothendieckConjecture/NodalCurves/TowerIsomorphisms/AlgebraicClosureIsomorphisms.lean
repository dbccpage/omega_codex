import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FieldIsomorphisms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.KernelFixedField

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section

theorem exists_ringEquiv_descends {M M' K K' : Type} [Field M] [Field M'] [Field K] [Field K'] [Algebra M K] [Algebra M' K']
    (T : K ≃+* K') (h1 : ∀ z : M, ∃ m : M', algebraMap M' K' m = T (algebraMap M K z))
    (h2 : ∀ m : M', ∃ z : M, algebraMap M K z = T.symm (algebraMap M' K' m)) :
    ∃ ψ : M ≃+* M', ∀ z : M, T (algebraMap M K z) = algebraMap M' K' (ψ z) := by
  choose f hf using h1
  have hi := (algebraMap M' K').injective
  let f0 : M →+* M' :=
    { toFun := f
      map_one' := hi (by simp only [map_one, hf])
      map_mul' := fun x y => hi (by simp only [map_mul, hf])
      map_zero' := hi (by simp only [map_zero, hf])
      map_add' := fun x y => hi (by simp only [map_add, hf]) }
  exact ⟨RingEquiv.ofBijective f0 ⟨f0.injective, fun m => (h2 m).imp fun z hz =>
    hi ((hf z).trans (by rw [hz, T.apply_symm_apply]))⟩, fun z => (hf z).symm⟩

variable {M M' F F' : Type} [Field M] [Field M'] [Group F] [Group F'] {π : GaM M →* F} {π' : GaM M' →* F'}
  {ac : F →* RingAut (KernelFixedField₃ π)} {ac' : F' →* RingAut (KernelFixedField₃ π')} {ψ : M ≃+* M'} {φ : F ≃* F'}
  {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'}

theorem is_ext (ha : Acts π ac) (ha' : Acts π' ac') (hi : Function.Injective ac') (T : KernelFixedField₃ π ≃+* KernelFixedField₃ π')
    (ho : ∀ z : M, T (algebraMap M (KernelFixedField₃ π) z) = algebraMap M' (KernelFixedField₃ π') (ψ z))
    (hc : ∀ (d : F) (z : KernelFixedField₃ π), T (ac d z) = ac' (φ d) (T z)) :
    ∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M', Ind π π' ψ Ψ φ ∧
      ∀ z : KernelFixedField₃ π, Ψ z = (T z : KernelFixedField₃ π') := by
  have i1 : IsAlgClosure (KernelFixedField₃ π) (AlgebraicClosure M) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := M) _⟩
  have i2 : IsAlgClosure (KernelFixedField₃ π') (AlgebraicClosure M') :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := M') _⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M', ∀ z : KernelFixedField₃ π, Ψ z = (T z : KernelFixedField₃ π') :=
    ⟨IsAlgClosure.equivOfEquiv _ _ T, fun z => IsAlgClosure.equivOfEquiv_algebraMap _ _ T z⟩
  refine ⟨Ψ, ⟨fun z => ?_, fun γ γ' h => hi (RingEquiv.ext fun w => ?_)⟩, hΨ⟩
  · exact (hΨ (algebraMap M (KernelFixedField₃ π) z)).trans (congrArg Subtype.val (ho z))
  · obtain ⟨z, rfl⟩ := T.surjective w
    apply Subtype.ext
    rw [ha' γ' (T z), ← hc (π γ) z, ← hΨ z, ← hΨ (ac (π γ) z), h, ha γ z]

theorem is_res (h : Ind π π' ψ Ψ φ) : ∃ T : KernelFixedField₃ π ≃+* KernelFixedField₃ π', ∀ z : KernelFixedField₃ π, Ψ z = (T z : KernelFixedField₃ π') :=
  ⟨{ toFun := fun z => ⟨Ψ z, map_mem_kernelField_of_induces h z.2⟩
     invFun := fun z => ⟨Ψ.symm z, map_mem_kernelField_of_induces (ind_symm h) z.2⟩
     left_inv := fun z => Subtype.ext (Ψ.symm_apply_apply z)
     right_inv := fun z => Subtype.ext (Ψ.apply_symm_apply z)
     map_mul' := fun x y => Subtype.ext (map_mul Ψ x.1 y.1)
     map_add' := fun x y => Subtype.ext (map_add Ψ x.1 y.1) }, fun _ => rfl⟩

theorem is_res_over (h : Ind π π' ψ Ψ φ) {T : KernelFixedField₃ π ≃+* KernelFixedField₃ π'} (hT : ∀ z : KernelFixedField₃ π, Ψ z = (T z : KernelFixedField₃ π')) (z : M) :
    T (algebraMap M (KernelFixedField₃ π) z) = algebraMap M' (KernelFixedField₃ π') (ψ z) :=
  Subtype.ext ((hT _).symm.trans (h.1 z))

theorem restricted_iso_equivariant (hs : Function.Surjective π) (ha : Acts π ac) (ha' : Acts π' ac') (h : Ind π π' ψ Ψ φ)
    {T : KernelFixedField₃ π ≃+* KernelFixedField₃ π'} (hT : ∀ z : KernelFixedField₃ π, Ψ z = (T z : KernelFixedField₃ π')) (d : F) (z : KernelFixedField₃ π) :
    T (ac d z) = ac' (φ d) (T z) := by
  obtain ⟨γ, rfl⟩ := hs d
  obtain ⟨γ', h'⟩ := exists_galois_conj_closureEquiv ψ Ψ h.1 γ
  apply Subtype.ext
  rw [← h.2 γ γ' h', ha' γ' (T z), ← hT z, ← hT (ac (π γ) z), h', ha γ z]

theorem is_desc [CharZero M] [CharZero M'] [TopologicalSpace F] [T2Space F] [TopologicalSpace F'] [T2Space F']
    (hs : Function.Surjective π) (hs' : Function.Surjective π') (ha : Acts π ac) (ha' : Acts π' ac')
    (T : KernelFixedField₃ π ≃+* KernelFixedField₃ π') (hc : ∀ (d : F) (z : KernelFixedField₃ π), T (ac d z) = ac' (φ d) (T z)) :
    ∃ ψ : M ≃+* M', ∀ z : M, T (algebraMap M (KernelFixedField₃ π) z) = algebraMap M' (KernelFixedField₃ π') (ψ z) := by
  refine exists_ringEquiv_descends T (fun z => (fixed_iff_mem_range_algebraMap_kernelField hs' ha' _).1 fun d => ?_) fun m => (fixed_iff_mem_range_algebraMap_kernelField hs ha _).1 fun d => ?_
  · obtain ⟨d, rfl⟩ := φ.surjective d
    exact (hc d _).symm.trans (congrArg T ((fixed_iff_mem_range_algebraMap_kernelField hs ha _).2 ⟨z, rfl⟩ d))
  · apply T.injective
    refine (hc d _).trans ?_
    rw [T.apply_symm_apply]
    exact (fixed_iff_mem_range_algebraMap_kernelField hs' ha' _).2 ⟨m, rfl⟩ _

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
