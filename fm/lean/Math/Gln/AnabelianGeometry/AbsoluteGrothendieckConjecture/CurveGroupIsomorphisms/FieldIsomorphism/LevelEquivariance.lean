import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.FieldIsomorphism.ProPQuotientKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TowerIsomorphisms.AlgebraicClosureIsomorphisms

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F F' M M' : Type} [Group F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']
  [Field M] [Algebra (Qb p) M] [Field M'] [Algebra (Qb p) M'] {π : GaM M →* F} {π' : GaM M' →* F'} {σ : padicAbsGaloisGroup p}
  {φ : F ≃* F'} {U U1 : Subgroup F'} {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'}

variable (π π' σ φ U) in
def levelInducingUnique : Prop := ∀ Ψ Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M', LvI p π π' σ φ U Ψ → LvI p π π' σ φ U Ψ1 →
  ∀ z : AlgebraicClosure M, (∀ γ : GaM M, InO p U (φ (π γ)) → γ z = z) → Ψ z = Ψ1 z

theorem gl_tw [hN : U.Normal] (h : LvI p π π' σ φ U Ψ) {δ : GaM M} {δ' : GaM M'} (hδ : π' δ' = φ (π δ)) :
    LvI p π π' σ φ U ((δ.toRingEquiv.trans Ψ).trans (δ'⁻¹ : GaM M').toRingEquiv) := by
  refine ⟨fun s => ?_, fun γ hγ => ?_, fun γ' hγ => ?_⟩
  · show (δ'⁻¹ : GaM M') (Ψ (δ _)) = _
    rw [δ.commutes, h.1, AlgEquiv.commutes]
  · obtain ⟨η, h1, h2⟩ := h.2.1 (δ * γ * δ⁻¹) (by simpa using hN.conj_mem _ hγ (φ (π δ)))
    refine ⟨δ'⁻¹ * η * δ', fun z => ?_, ?_⟩
    · show (δ'⁻¹ * η * δ' * δ'⁻¹ : GaM M') (Ψ (δ z)) = (δ'⁻¹ : GaM M') (Ψ (δ (γ z)))
      rw [mul_inv_cancel_right, AlgEquiv.mul_apply, h1, ← AlgEquiv.mul_apply, inv_mul_cancel_right,
        AlgEquiv.mul_apply]
    · have := gl_conj h2 (φ (π δ))⁻¹
      convert this using 1
      simp only [map_mul, map_inv, hδ]
      group
  · obtain ⟨η, h1, h2⟩ := h.2.2 (δ' * γ' * δ'⁻¹) (by simpa using hN.conj_mem _ hγ (π' δ'))
    refine ⟨δ⁻¹ * η * δ, by simpa using hN.conj_mem _ h1 (φ (π δ))⁻¹, fun z => ?_⟩
    show γ' ((δ'⁻¹ : GaM M') (Ψ (δ z))) = (δ'⁻¹ : GaM M') (Ψ ((δ * (δ⁻¹ * η * δ) : GaM M) z))
    rw [mul_assoc, mul_inv_cancel_left, AlgEquiv.mul_apply, ← h2, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply,
      mul_assoc δ', inv_mul_cancel_left]

theorem gl_full [CharZero M'] [hN : U.Normal] (hU : IsOpen (U : Set F')) (hc : Continuous π')
    (hs : Function.Surjective π') (hq : levelInducingUnique π π' σ φ U) (h : LvI p π π' σ φ U Ψ) (δ : GaM M) :
    ∃ γ' : GaM M', (∀ z : AlgebraicClosure M, γ' (Ψ z) = Ψ (δ z)) ∧ InO p U ((π' γ')⁻¹ * φ (π δ)) := by
  obtain ⟨δ', hδ⟩ := hs (φ (π δ))
  let H : ClosedSubgroup (GaM M') := ⟨(gl_sub p U).comap π', (gl_closed hU).preimage hc⟩
  let η0 := Ψ.symm.trans ((δ.toRingEquiv.trans Ψ).trans (δ'⁻¹ : GaM M').toRingEquiv)
  have h1 : ∀ w ∈ IntermediateField.fixedField H.1, η0 w = w := fun w hw => by
    obtain ⟨z, rfl⟩ := Ψ.surjective w
    rw [IntermediateField.mem_fixedField_iff] at hw
    show ((δ.toRingEquiv.trans Ψ).trans (δ'⁻¹ : GaM M').toRingEquiv) (Ψ.symm (Ψ z)) = _
    rw [Ψ.symm_apply_apply]
    refine hq _ _ (gl_tw h hδ) h z fun γ hγ => Ψ.injective ?_
    obtain ⟨γ', k1, k2⟩ := h.2.1 γ hγ.1
    rw [← k1]
    refine hw γ' ?_
    have := gl_mul hγ (gl_inv k2)
    show InO p U (π' γ')
    simpa using this
  let η : GaM M' := AlgEquiv.ofRingEquiv (f := η0) fun m => h1 _ (IntermediateField.algebraMap_mem _ m)
  have h2 : η ∈ H.1 := by
    rw [← InfiniteGalois.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
    exact h1
  refine ⟨δ' * η, fun z => ?_, ?_⟩
  · show (δ' * δ'⁻¹ : GaM M') (Ψ (δ (Ψ.symm (Ψ z)))) = _
    rw [mul_inv_cancel, Ψ.symm_apply_apply, AlgEquiv.one_apply]
  · have h3 : InO p U (π' η) := h2
    simpa [hδ] using gl_inv h3

theorem gl_up [CharZero M'] [hN : U.Normal] (hU : IsOpen (U : Set F')) (hc : Continuous π')
    (hs : Function.Surjective π') (hs0 : Function.Surjective π) (hq : levelInducingUnique π π' σ φ U) (h : LvI p π π' σ φ U Ψ)
    (hle : U ≤ U1) : LvI p π π' σ φ U1 Ψ := by
  refine ⟨h.1, fun γ _ => (gl_full hU hc hs hq h γ).imp fun _ k => ⟨k.1, gl_mono hle k.2⟩, fun γ' hγ => ?_⟩
  obtain ⟨δ, hδ⟩ := hs0 (φ.symm (π' γ'))
  have hδ' : φ (π δ) = π' γ' := by rw [hδ, φ.apply_symm_apply]
  obtain ⟨η, k1, k2⟩ := gl_full hU hc hs hq h δ
  obtain ⟨γ0, k3, k4⟩ := h.2.2 (η⁻¹ * γ') (by rw [map_mul, map_inv, ← hδ']; exact k2.1)
  refine ⟨δ * γ0, by rw [map_mul, map_mul, hδ']; exact U1.mul_mem hγ (hle k3), fun z => ?_⟩
  rw [AlgEquiv.mul_apply, ← k1, ← k4, ← AlgEquiv.mul_apply, mul_inv_cancel_left]

theorem gl_over [CharZero M] [CharZero M'] (hU : ∀ u : F', u ∈ U) (h : LvI p π π' σ φ U Ψ) : ∃ ψ : M ≃+* M',
    ∀ z : M, Ψ (algebraMap M (AlgebraicClosure M) z) = algebraMap M' (AlgebraicClosure M') (ψ z) := by
  refine MarkedGraphOfGroups.exists_ringEquiv_descends Ψ (fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun γ' => ?_)
    fun m => (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun γ => Ψ.injective ?_
  · obtain ⟨γ, -, k⟩ := h.2.2 γ' (hU _)
    rw [k, γ.commutes]
  · obtain ⟨γ', k, -⟩ := h.2.1 γ (hU _)
    rw [← k, Ψ.apply_symm_apply, γ'.commutes]

theorem gl_ind {ψ : M ≃+* M'} (hs : ProPCurveIsomorphisms.Semi p σ ψ) (h : ProPCurveIsomorphisms.Ind π π' ψ Ψ φ) : LvI p π π' σ φ U Ψ := by
  refine ⟨fun s => by rw [h.1, hs], fun γ _ => ?_, fun γ' hγ => ?_⟩
  · obtain ⟨γ', k⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.exists_galois_conj_closureEquiv ψ Ψ h.1 γ
    exact ⟨γ', k, by rw [h.2 γ γ' k, inv_mul_cancel]; exact gl_one⟩
  · obtain ⟨γ, k⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.exists_galois_conj_closureEquiv ψ.symm Ψ.symm (ProPCurveIsomorphisms.ProPIsomorphismAssembly.symm_algebraMap_of_extends h.1) γ'
    have k2 : ∀ z, γ' (Ψ z) = Ψ (γ z) := fun z => by
      have := k (Ψ z)
      rw [Ψ.symm_apply_apply] at this
      rw [this, Ψ.apply_symm_apply]
    exact ⟨γ, h.2 γ γ' k2 ▸ hγ, k2⟩

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
