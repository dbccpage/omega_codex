import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.IsomorphismLifting.InducedExtensionIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FieldIsomorphisms.ClosureConjugation

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (Semi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def kernelRuleIsFunctorial (K : Ker p) : Prop := ∀ (M : Type) [Field M] [Algebra (Qb p) M] (M' : Type) [Field M'] [Algebra (Qb p) M']
    (σ : padicAbsGaloisGroup p) (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M') (S : Finset (Place (Qb p) M))
    (S' : Finset (Place (Qb p) M')), Semi p σ ψ →
    (∀ z : M, Ψ (algebraMap M (AlgebraicClosure M) z) = algebraMap M' (AlgebraicClosure M') (ψ z)) →
    (∀ W ∈ S', ∃ V ∈ S, ∀ z : M, z ∈ V.1 ↔ ψ z ∈ W.1) → ∀ (γ : GaM M) (γ' : GaM M'),
    (∀ z : AlgebraicClosure M, γ' (Ψ z) = Ψ (γ z)) → K M S γ → K M' S' γ'

theorem kernelRuleIsFunctorial_profinite_and_proP : kernelRuleIsFunctorial (kA p) ∧ kernelRuleIsFunctorial (maxProPUnramifiedOutsideKernel p) := by
  refine ⟨fun M _ _ M' _ _ σ ψ Ψ S S' hs h hS γ γ' e => ?_, fun M _ _ M' _ _ σ ψ Ψ S S' hs h hS γ γ' e => ?_⟩
  all_goals
    have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
    obtain ⟨c, hc, hsu, he⟩ := exists_galois_conj_of_algebraicClosure_equiv h
    obtain rfl : γ' = c γ := AlgEquiv.ext fun z => by
      obtain ⟨z, rfl⟩ := Ψ.surjective z
      rw [e, he]
    have key : ∀ V : Place (Qb p) M, V ∉ S → ∃ W : Place (Qb p) M', W ∉ S' ∧ ∀ z : M, z ∈ V.1 ↔ ψ z ∈ W.1 :=
      fun V hV => by
        obtain ⟨W, hW⟩ := exists_place_mem_iff_of_semilinear hs V
        refine ⟨W, fun hW' => hV ?_, hW⟩
        obtain ⟨V', h1, h2⟩ := hS W hW'
        rwa [show V = V' from Subtype.ext (ValuationSubring.ext _ _ fun z => (hW z).trans (h2 z).symm)]
  · intro hγ N hN hNo hU
    refine hγ (N.comap c) (hN.comap _) (hNo.preimage hc) fun V O δ hV hδ => ?_
    obtain ⟨W, h1, hW⟩ := key V hV
    exact hU W (O.comap Ψ.symm.toRingHom) (c δ) h1 ⟨comap_comap_symm_eq_place h hW hδ.1, (stabilises_iff_stabilises_comap_symm O (he δ)).1 hδ.2⟩
  · intro hγ N hN hNo hi hU
    refine hγ (N.comap c) (hN.comap _) (hNo.preimage hc)
      (by rwa [Subgroup.index_comap_of_surjective _ hsu]) fun V O hV hO δ hδ => ?_
    obtain ⟨W, h1, hW⟩ := key V hV
    exact hU W (O.comap Ψ.symm.toRingHom) h1 (comap_comap_symm_eq_place h hW hO) (c δ) ((stabilises_iff_stabilises_comap_symm O (he δ)).1 hδ)

section
variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E] [Group F']
  [TopologicalSpace F'] [Group E'] [TopologicalSpace E'] {C : Cv p F E J} {C' : Cv p F' E' J'} {ι : F →* E}
  {ι' : F' →* E'} {pr : E →* padicAbsGaloisGroup p} {pr' : E' →* padicAbsGaloisGroup p} {g g' : ℕ} {ψ : C.M ≃+* C'.M}
  {T : Fx C.π ≃+* Fx C'.π}

theorem exists_action_eq_of_fixes_functionField (h : Gal C ι pr g) (R : Fx C.π ≃+* Fx C.π)
    (hR : ∀ z : C.M, R (algebraMap C.M (Fx C.π) z) = algebraMap C.M (Fx C.π) z) : ∃ t : F, C.Φ (ι t) = R := by
  have : IsAlgClosure (Fx C.π) (AlgebraicClosure C.M) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := C.M) _⟩
  let Ψ := IsAlgClosure.equivOfEquiv (AlgebraicClosure C.M) (AlgebraicClosure C.M) R
  have hΨ : ∀ z : Fx C.π, Ψ z = (R z : Fx C.π) := fun z => IsAlgClosure.equivOfEquiv_algebraMap _ _ R z
  let δ : GaM C.M := AlgEquiv.ofRingEquiv (f := Ψ) fun z =>
    (hΨ (algebraMap C.M (Fx C.π) z)).trans (congrArg Subtype.val (hR z))
  exact ⟨C.π δ, RingEquiv.ext fun z => Subtype.ext ((h.2.2.2.2.2.2.2.2.2.1 δ z).trans (hΨ z))⟩

theorem exists_conjugate_lift_of_compatible (h : Gal C ι pr g) (h' : Gal C' ι' pr' g') (hT : C.OverT C' ψ T) (e : E) (e0 : E')
    (h0 : ∀ z : C.M, ψ (C.a e z) = C'.a e0 (ψ z)) : ∃ e' : E', pr' e' = pr' e0 ∧ C.ConjugatesAction C' T e e' := by
  obtain ⟨t, ht⟩ := exists_action_eq_of_fixes_functionField h' (((T.symm.trans (C.Φ e)).trans T).trans (C'.Φ e0).symm) fun z => by
    obtain ⟨z, rfl⟩ := ψ.surjective z
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_eq,
      h'.2.2.2.2.2.2.2.2.2.2, ← h0, ← hT z, T.symm_apply_apply, h.2.2.2.2.2.2.2.2.2.2, hT]
  have h1 : ι' t ∈ pr'.ker := h'.2.2.2.2.1.2.2.2.2 ▸ ⟨t, rfl⟩
  refine ⟨e0 * ι' t, by rw [map_mul, MonoidHom.mem_ker.1 h1, mul_one], fun z => ?_⟩
  rw [map_mul, RingAut.mul_apply, ht]
  simp
end

theorem map_mem_fixedField_of_places {K : Ker p} (hK : kernelRuleIsFunctorial K) {M M' F F' : Type} [Field M] [Algebra (Qb p) M] [Field M']
    [Algebra (Qb p) M'] [Group F] [Group F'] {π : GaM M →* F} {π' : GaM M' →* F'} {S : Finset (Place (Qb p) M)}
    {S' : Finset (Place (Qb p) M')} {σ : padicAbsGaloisGroup p} {ψ : M ≃+* M'} {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'}
    (k : ∀ γ : GaM M, π γ = 1 ↔ K M S γ) (k' : ∀ γ : GaM M', π' γ = 1 ↔ K M' S' γ) (hs : Semi p σ ψ)
    (h : ∀ z : M, Ψ (algebraMap M (AlgebraicClosure M) z) = algebraMap M' (AlgebraicClosure M') (ψ z))
    (hS : ∀ V ∈ S, ∃ W ∈ S', ∀ z : M, z ∈ V.1 ↔ ψ z ∈ W.1) {z : AlgebraicClosure M} (hz : z ∈ Fx π) :
    Ψ z ∈ Fx π' := by
  rw [IntermediateField.mem_fixedField_iff] at hz ⊢
  intro γ' hγ'
  obtain ⟨γ, h'⟩ := exists_galois_conj_closureEquiv ψ.symm Ψ.symm (symm_algebraMap_of_extends h) γ'
  have h1 := (k γ).2 (hK M' M σ⁻¹ ψ.symm Ψ.symm S' S (semilinear_symm hs) (symm_algebraMap_of_extends h) (fun V hV => by
    obtain ⟨W, a, b⟩ := hS V hV
    exact ⟨W, a, fun z => by rw [b, ψ.apply_symm_apply]⟩) γ' γ h' ((k' γ').1 hγ'))
  have h2 := h' (Ψ z)
  rw [Ψ.symm_apply_apply, hz γ h1, eq_comm, RingEquiv.symm_apply_eq] at h2
  exact h2

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
