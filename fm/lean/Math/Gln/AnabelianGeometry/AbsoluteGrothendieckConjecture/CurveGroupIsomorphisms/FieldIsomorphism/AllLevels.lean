import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.FieldIsomorphism.LevelEquivariance

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F F' M M' : Type} [Group F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']
  [Field M] [Algebra (Qb p) M] [Field M'] [Algebra (Qb p) M'] {π : GaM M →* F} {π' : GaM M' →* F'} {σ : padicAbsGaloisGroup p}
  {φ : F ≃* F'}

theorem gl_glue [CharZero M] [CharZero M'] [CompactSpace F'] (hc : Continuous π') (hs : Function.Surjective π')
    (hs0 : Function.Surjective π) {I : Type} (U : I → Subgroup F') (hN : ∀ i : I, (U i).Normal)
    (hU : ∀ i : I, IsOpen (U i : Set F')) (hd : ∀ i j : I, ∃ l : I, U l ≤ U i ∧ U l ≤ U j)
    (h1 : ∀ u : F', (∀ i : I, u ∈ U i) → u = 1) (i0 : I) (h0 : ∀ u : F', u ∈ U i0)
    (he : ∀ i : I, ∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M', LvI p π π' σ φ (U i) Ψ)
    (hq : ∀ i : I, levelInducingUnique π π' σ φ (U i)) :
    ∃ (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'), ProPCurveIsomorphisms.Semi p σ ψ ∧ ProPCurveIsomorphisms.Ind π π' ψ Ψ φ := by
  obtain ⟨Ψ0, hΨ⟩ := he i0
  obtain ⟨ψ, hψ⟩ := gl_over h0 hΨ
  choose c0 hc0 using ProPCurveIsomorphisms.ProPIsomorphismAssembly.exists_galois_conj_closureEquiv ψ Ψ0 hψ
  have key : ∀ (δ' γ' : GaM M') (γ : GaM M), (∀ z, γ' (δ' (Ψ0 z)) = δ' (Ψ0 (γ z))) → γ' = δ' * c0 γ * δ'⁻¹ :=
    fun δ' γ' γ h => by
      rw [eq_mul_inv_iff_mul_eq]
      refine AlgEquiv.ext fun w => ?_
      obtain ⟨z, rfl⟩ := Ψ0.surjective w
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, hc0]
  let A : I → Set F' := fun i => ⋂ γ : GaM M, (fun f : F' => (f * π' (c0 γ) * f⁻¹)⁻¹ * φ (π γ)) ⁻¹' (U i : Set F')
  have hA : ∀ i : I, IsClosed (A i) := fun i => isClosed_iInter fun γ =>
    ((U i).isClosed_of_isOpen (hU i)).preimage (by fun_prop)
  have hne : ∀ i : I, (A i).Nonempty := fun i => by
    obtain ⟨Ψ, h⟩ := he i
    have := hN i
    have h2 := gl_up (hU i) hc hs hs0 (hq i) h (U1 := U i0) fun u _ => h0 u
    let δ' : GaM M' := AlgEquiv.ofRingEquiv (f := Ψ0.symm.trans Ψ) fun m => by
      obtain ⟨m, rfl⟩ := ψ.surjective m
      rw [← hψ, RingEquiv.trans_apply, Ψ0.symm_apply_apply]
      exact hq i0 _ _ h2 hΨ _ fun γ _ => γ.commutes m
    have h3 : ∀ z, δ' (Ψ0 z) = Ψ z := fun z => congrArg Ψ (Ψ0.symm_apply_apply z)
    refine ⟨π' δ', Set.mem_iInter.2 fun γ => ?_⟩
    obtain ⟨γ', k1, k2⟩ := gl_full (hU i) hc hs (hq i) h γ
    have h4 := k2.1
    rw [key δ' γ' γ fun z => by rw [h3, h3, k1], map_mul, map_mul, map_inv] at h4
    exact h4
  have : Nonempty I := ⟨i0⟩
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A (fun i j => by
    obtain ⟨l, a, b⟩ := hd i j
    exact ⟨l, Set.iInter_mono fun γ => Set.preimage_mono a, Set.iInter_mono fun γ => Set.preimage_mono b⟩) hne
    (fun i => (hA i).isCompact) hA
  obtain ⟨δ', rfl⟩ := hs f
  refine ⟨ψ, Ψ0.trans δ'.toRingEquiv, fun s => (algebraMap M' (AlgebraicClosure M')).injective ?_, fun z => ?_,
    fun γ γ' h => ?_⟩
  · rw [← hψ, hΨ.1]
  · show δ' (Ψ0 _) = _
    rw [hψ, δ'.commutes]
  · rw [key δ' γ' γ h, map_mul, map_mul, map_inv, ← inv_mul_eq_one]
    exact h1 _ fun i => Set.mem_iInter.1 (Set.mem_iInter.1 hf i) γ

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
