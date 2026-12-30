import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.DecompositionImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.IsomorphismExtension

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M M' : Type} [Field M] [Field M'] [Algebra (Qb p) M] [Algebra (Qb p) M']
  {ψ : M ≃+* M'} {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'} {σ : padicAbsGaloisGroup p}

theorem exists_galois_conj_of_algebraicClosure_equiv [CharZero M]
    (h : ∀ z : M, Ψ (algebraMap M (AlgebraicClosure M) z) = algebraMap M' (AlgebraicClosure M') (ψ z)) :
    ∃ c : GaM M →* GaM M', Continuous c ∧ Function.Surjective c ∧
      ∀ (γ : GaM M) (z : AlgebraicClosure M), c γ (Ψ z) = Ψ (γ z) := by
  choose c0 hc using exists_galois_conj_closureEquiv ψ Ψ h
  have hu : ∀ γ1 γ2 : GaM M', (∀ z, γ1 (Ψ z) = γ2 (Ψ z)) → γ1 = γ2 := fun γ1 γ2 e => AlgEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := Ψ.surjective z
    exact e z
  refine ⟨MonoidHom.mk' c0 fun γ δ => hu _ _ fun z => ?_, ?_, fun γ' => ?_, hc⟩
  · rw [AlgEquiv.mul_apply, hc, hc, hc, AlgEquiv.mul_apply]
  · refine continuous_algEquiv_of_eventually_eq c0 fun γ z => ?_
    obtain ⟨z, rfl⟩ := Ψ.surjective z
    simp only [hc]
    exact (open_eval (F := M) z fun v => Ψ v = Ψ (γ z)).mem_nhds rfl
  · obtain ⟨γ, hγ⟩ := exists_galois_conj_closureEquiv ψ.symm Ψ.symm (symm_algebraMap_of_extends h) γ'
    refine ⟨γ, hu _ _ fun z => (hc γ z).trans ?_⟩
    have := hγ (Ψ z)
    rw [Ψ.symm_apply_apply] at this
    rw [this, Ψ.apply_symm_apply]

theorem semilinear_symm (h : Semi p σ ψ) : Semi p σ⁻¹ ψ.symm := fun s => by
  rw [RingEquiv.symm_apply_eq, h]
  exact congrArg _ (σ.apply_symm_apply s).symm

theorem exists_place_mem_iff_of_semilinear (h : Semi p σ ψ) (V : Place (Qb p) M) : ∃ W : Place (Qb p) M', ∀ z : M, z ∈ V.1 ↔ ψ z ∈ W.1 := by
  refine ⟨⟨V.1.comap ψ.symm.toRingHom, fun s => ?_, fun e => V.2.2 (eq_top_iff.2 fun z _ => ?_)⟩, fun z => ?_⟩
  · show ψ.symm _ ∈ V.1
    rw [semilinear_symm h]
    exact V.2.1 _
  · have h' : ψ z ∈ V.1.comap ψ.symm.toRingHom := by rw [e]; exact ValuationSubring.mem_top _
    have h2 : ψ.symm (ψ z) ∈ V.1 := h'
    rwa [ψ.symm_apply_apply] at h2
  · show _ ↔ ψ.symm (ψ z) ∈ V.1
    rw [ψ.symm_apply_apply]

theorem comap_comap_symm_eq_place
    (h : ∀ z : M, Ψ (algebraMap M (AlgebraicClosure M) z) = algebraMap M' (AlgebraicClosure M') (ψ z))
    {V : Place (Qb p) M} {W : Place (Qb p) M'} (hW : ∀ z : M, z ∈ V.1 ↔ ψ z ∈ W.1)
    {O : ValuationSubring (AlgebraicClosure M)} (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1) :
    (O.comap Ψ.symm.toRingHom).comap (algebraMap M' (AlgebraicClosure M')) = W.1 := by
  ext z
  obtain ⟨z, rfl⟩ := ψ.surjective z
  show Ψ.symm (algebraMap M' (AlgebraicClosure M') (ψ z)) ∈ O ↔ _
  rw [← h, Ψ.symm_apply_apply, ← hW, ← hO]
  rfl

theorem stabilises_iff_stabilises_comap_symm (O : ValuationSubring (AlgebraicClosure M)) {δ : GaM M} {δ' : GaM M'}
    (hδ : ∀ z, δ' (Ψ z) = Ψ (δ z)) :
    (∀ z, z ∈ O ↔ δ z ∈ O) ↔ ∀ z, z ∈ O.comap Ψ.symm.toRingHom ↔ δ' z ∈ O.comap Ψ.symm.toRingHom := by
  rw [Ψ.surjective.forall]
  refine forall_congr' fun z => ?_
  show _ ↔ (Ψ.symm (Ψ z) ∈ O ↔ Ψ.symm (δ' (Ψ z)) ∈ O)
  rw [hδ, Ψ.symm_apply_apply, Ψ.symm_apply_apply]

variable {F F' : Type} [Group F] [TopologicalSpace F] [T2Space F] [Group F'] [TopologicalSpace F']
  {π : GaM M →* F} {π' : GaM M' →* F'} {S : Finset (Place (Qb p) M)} {S' : Finset (Place (Qb p) M')}

theorem exists_continuous_hom_of_closureEquiv (hs : Semi p σ ψ)
    (h : ∀ z : M, Ψ (algebraMap M (AlgebraicClosure M) z) = algebraMap M' (AlgebraicClosure M') (ψ z))
    (hπ : Grp p S π) (hπ' : Grp p S' π') (hS : ∀ W ∈ S', ∃ V ∈ S, ∀ z : M, z ∈ V.1 ↔ ψ z ∈ W.1) :
    ∃ q : F →* F', Continuous q ∧ ∀ (γ : GaM M) (γ' : GaM M'), (∀ z, γ' (Ψ z) = Ψ (γ z)) → π' γ' = q (π γ) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  obtain ⟨c, hc, hsu, he⟩ := exists_galois_conj_of_algebraicClosure_equiv h
  obtain ⟨q, hq, hq'⟩ := as_lift π (π'.comp c) hπ.1 hπ.2.1 (hπ'.1.comp hc) fun γ hγ => by
    refine (hπ'.2.2 _).2 fun N hN hNo hi hU => ?_
    refine (hπ.2.2 _).1 hγ (N.comap c) (hN.comap _) (hNo.preimage hc)
      (by rwa [Subgroup.index_comap_of_surjective _ hsu]) fun V O δ hV hδ => ?_
    obtain ⟨W, hW⟩ := exists_place_mem_iff_of_semilinear hs V
    refine hU W (O.comap Ψ.symm.toRingHom) (c δ) (fun hW' => hV ?_)
      ⟨comap_comap_symm_eq_place h hW hδ.1, (stabilises_iff_stabilises_comap_symm O (he δ)).1 hδ.2⟩
    obtain ⟨V', h1, h2⟩ := hS W hW'
    rwa [show V = V' from Subtype.ext (ValuationSubring.ext _ _ fun z => (hW z).trans (h2 z).symm)]
  refine ⟨q, hq, fun γ γ' e => ?_⟩
  rw [hq', show γ' = c γ from AlgEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := Ψ.surjective z
    rw [e, he]]
  rfl

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn
