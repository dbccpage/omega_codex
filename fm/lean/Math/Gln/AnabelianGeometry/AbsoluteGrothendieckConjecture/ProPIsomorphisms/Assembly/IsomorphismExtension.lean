import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.TowerComparison

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F' : Type} [Group F] [Group F'] {M M' : Type} [Field M] [Field M']

theorem exists_galois_conj_closureEquiv (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M')
    (h : ∀ z : M, Ψ (algebraMap M (AlgebraicClosure M) z) = algebraMap M' (AlgebraicClosure M') (ψ z)) (γ : GaM M) :
    ∃ γ' : GaM M', ∀ z : AlgebraicClosure M, γ' (Ψ z) = Ψ (γ z) := by
  refine ⟨AlgEquiv.ofRingEquiv (f := (Ψ.symm.trans γ.toRingEquiv).trans Ψ) fun z => ?_, fun z => by simp⟩
  obtain ⟨z, rfl⟩ := ψ.surjective z
  rw [← h]
  simp

theorem symm_algebraMap_of_extends {ψ : M ≃+* M'} {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'}
    (h : ∀ z : M, Ψ (algebraMap M (AlgebraicClosure M) z) = algebraMap M' (AlgebraicClosure M') (ψ z)) (z : M') :
    Ψ.symm (algebraMap M' (AlgebraicClosure M') z) = algebraMap M (AlgebraicClosure M) (ψ.symm z) := by
  rw [RingEquiv.symm_apply_eq, h, ψ.apply_symm_apply]

variable {π : GaM M →* F} {π' : GaM M' →* F'} {ψ : M ≃+* M'} {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'}
  {φ : F ≃* F'}

theorem ind_symm (h : Ind π π' ψ Ψ φ) : Ind π' π ψ.symm Ψ.symm φ.symm := by
  refine ⟨symm_algebraMap_of_extends h.1, fun γ' γ hγ => ?_⟩
  rw [MulEquiv.eq_symm_apply]
  refine (h.2 γ γ' fun z => ?_).symm
  have := hγ (Ψ z)
  rw [Ψ.symm_apply_apply, eq_comm, RingEquiv.symm_apply_eq] at this
  exact this

theorem induces_trans {F2 M2 : Type} [Group F2] [Field M2] {π2 : GaM M2 →* F2} {ψ2 : M' ≃+* M2}
    {Ψ2 : AlgebraicClosure M' ≃+* AlgebraicClosure M2} {φ2 : F' ≃* F2} (h : Ind π π' ψ Ψ φ)
    (h2 : Ind π' π2 ψ2 Ψ2 φ2) : Ind π π2 (ψ.trans ψ2) (Ψ.trans Ψ2) (φ.trans φ2) := by
  refine ⟨fun z => by simp [h.1, h2.1], fun γ γ2 hγ => ?_⟩
  obtain ⟨γ', h'⟩ := exists_galois_conj_closureEquiv ψ Ψ h.1 γ
  rw [MulEquiv.trans_apply, ← h.2 γ γ' h']
  refine h2.2 γ' γ2 fun z => ?_
  obtain ⟨z, rfl⟩ := Ψ.surjective z
  rw [h']
  exact hγ z

theorem ind_refl_conj (π : GaM M →* F) (δ : GaM M) :
    Ind π π (RingEquiv.refl M) δ.toRingEquiv (MulAut.conj (π δ)) := by
  refine ⟨fun z => δ.commutes z, fun γ γ' hγ => ?_⟩
  have : γ' = δ * γ * δ⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    ext z
    exact hγ z
  simp [this]

theorem map_mem_kernelField_of_induces (h : Ind π π' ψ Ψ φ) {z : AlgebraicClosure M} (hz : z ∈ KernelFixedField₃ π) : Ψ z ∈ KernelFixedField₃ π' := by
  rw [IntermediateField.mem_fixedField_iff] at hz ⊢
  intro γ' hγ'
  obtain ⟨γ, h'⟩ := exists_galois_conj_closureEquiv ψ.symm Ψ.symm (symm_algebraMap_of_extends h.1) γ'
  have h1 := (ind_symm h).2 γ' γ h'
  rw [(MonoidHom.mem_ker).1 hγ', map_one] at h1
  have h2 := h' (Ψ z)
  rw [Ψ.symm_apply_apply, hz γ h1, eq_comm, RingEquiv.symm_apply_eq] at h2
  exact h2

theorem exists_kernelField_equiv_of_induces (h : Ind π π' ψ Ψ φ) : ∃ G : KernelFixedField₃ π ≃+* KernelFixedField₃ π', ∀ z : KernelFixedField₃ π, (G z : AlgebraicClosure M') = Ψ z :=
  ⟨{ toFun := fun z => ⟨Ψ z, map_mem_kernelField_of_induces h z.2⟩
     invFun := fun z => ⟨Ψ.symm z, map_mem_kernelField_of_induces (ind_symm h) z.2⟩
     left_inv := fun z => Subtype.ext (Ψ.symm_apply_apply z)
     right_inv := fun z => Subtype.ext (Ψ.apply_symm_apply z)
     map_mul' := fun a b => Subtype.ext (map_mul Ψ (a : AlgebraicClosure M) b)
     map_add' := fun a b => Subtype.ext (map_add Ψ (a : AlgebraicClosure M) b) }, fun _ => rfl⟩

variable {ac : F →* RingAut (KernelFixedField₃ π)} {ac' : F' →* RingAut (KernelFixedField₃ π')}

theorem kernelField_equiv_apply_action (h : Ind π π' ψ Ψ φ) (hs : Function.Surjective π) (ha : Acts π ac) (ha' : Acts π' ac')
    {G : KernelFixedField₃ π ≃+* KernelFixedField₃ π'} (hG : ∀ z : KernelFixedField₃ π, (G z : AlgebraicClosure M') = Ψ z) (d : F) (z : KernelFixedField₃ π) :
    G (ac d z) = ac' (φ d) (G z) := by
  obtain ⟨γ, rfl⟩ := hs d
  obtain ⟨γ', h'⟩ := exists_galois_conj_closureEquiv ψ Ψ h.1 γ
  apply Subtype.ext
  rw [← h.2 γ γ' h', hG, ha, ha', hG, h']

theorem exists_induces_extending_kernelField_equiv [CharZero M] [CharZero M'] (ha : Acts π ac) (ha' : Acts π' ac') (hi : Function.Injective ac')
    (hf : ∀ z : KernelFixedField₃ π, (∀ d : F, ac d z = z) ↔ ∃ m : M, algebraMap M (KernelFixedField₃ π) m = z)
    (hf' : ∀ z : KernelFixedField₃ π', (∀ d : F', ac' d z = z) ↔ ∃ m : M', algebraMap M' (KernelFixedField₃ π') m = z)
    (G : KernelFixedField₃ π ≃+* KernelFixedField₃ π') (hG : ∀ (d : F) (z : KernelFixedField₃ π), G (ac d z) = ac' (φ d) (G z)) :
    ∃ (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'), Ind π π' ψ Ψ φ ∧
      ∀ z : KernelFixedField₃ π, (G z : AlgebraicClosure M') = Ψ z := by
  have e1 : ∀ m : M, ∃ m' : M', algebraMap M' (KernelFixedField₃ π') m' = G (algebraMap M (KernelFixedField₃ π) m) := fun m =>
    (hf' _).1 fun d => by
      obtain ⟨d, rfl⟩ := φ.surjective d
      rw [← hG, (hf _).2 ⟨m, rfl⟩]
  have e2 : ∀ m' : M', ∃ m : M, algebraMap M (KernelFixedField₃ π) m = G.symm (algebraMap M' (KernelFixedField₃ π') m') := fun m =>
    (hf _).1 fun d => G.injective (by rw [hG, G.apply_symm_apply, (hf' _).2 ⟨m, rfl⟩])
  choose f hf1 using e1
  choose f' hf2 using e2
  have i1 := (algebraMap M (KernelFixedField₃ π)).injective
  have i2 := (algebraMap M' (KernelFixedField₃ π')).injective
  let ψ : M ≃+* M' :=
    { toFun := f
      invFun := f'
      left_inv := fun m => i1 (by rw [hf2, hf1, G.symm_apply_apply])
      right_inv := fun m => i2 (by rw [hf1, hf2, G.apply_symm_apply])
      map_mul' := fun a b => i2 (by simp only [map_mul, hf1])
      map_add' := fun a b => i2 (by simp only [map_add, hf1]) }
  have : IsAlgClosure (KernelFixedField₃ π) (AlgebraicClosure M) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := M) _⟩
  have : IsAlgClosure (KernelFixedField₃ π') (AlgebraicClosure M') := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := M') _⟩
  let Ψ := IsAlgClosure.equivOfEquiv (AlgebraicClosure M) (AlgebraicClosure M') G
  have hΨ : ∀ z : KernelFixedField₃ π, (G z : AlgebraicClosure M') = Ψ z := fun z =>
    (IsAlgClosure.equivOfEquiv_algebraMap _ _ G z).symm
  refine ⟨ψ, Ψ, ⟨fun m => ?_, fun γ γ' hγ => hi (RingEquiv.ext fun z => ?_)⟩, hΨ⟩
  · exact (hΨ (algebraMap M (KernelFixedField₃ π) m)).symm.trans (congrArg Subtype.val (hf1 m).symm)
  · obtain ⟨z, rfl⟩ := G.surjective z
    apply Subtype.ext
    rw [← hG, ha', hΨ, hγ, hΨ, ha]
end

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
