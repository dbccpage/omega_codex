import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.IsomorphismLifting.AlgebraicClosureIsomorphisms
import Gln.ForMathlib.Compatibility.Lemmas

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem continuous_of_equivariant_open_stabilisers {E E' K K' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group E']
    [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [Field K] [Field K'] (Φ : E →* RingAut K)
    (Φ' : E' →* RingAut K') (T : K ≃+* K') (Θ : E ≃* E') (hi : Function.Injective Φ')
    (ho : ∀ z : K, IsOpen {e : E | Φ e z = z}) (ho' : ∀ z : K', IsOpen {e : E' | Φ' e z = z})
    (h : ∀ (e : E) (z : K), T (Φ e z) = Φ' (Θ e) (T z)) : Continuous Θ := by
  refine continuous_of_continuousAt_one Θ (continuousAt_def.2 fun A hA => ?_)
  rw [map_one] at hA
  obtain ⟨U, hUA, hU, h1⟩ := mem_nhds_iff.1 hA
  have hcl : ∀ z : K, IsClosed {e : E' | Φ' e (T z) = T z} := fun z =>
    Subgroup.isClosed_of_isOpen ((MulAction.stabilizer (RingAut K') (T z)).comap Φ') (ho' (T z))
  obtain ⟨s, hs⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed hU.isClosed_compl.isCompact _ hcl (by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro e ⟨he, he'⟩
    refine he ?_
    have : e = 1 := hi (RingEquiv.ext fun z => by
      obtain ⟨z, rfl⟩ := T.surjective z
      rw [map_one]
      exact Set.mem_iInter.1 he' z)
    rwa [this])
  refine mem_nhds_iff.2 ⟨⋂ z ∈ s, {e : E | Φ e z = z}, fun e he => hUA ?_, isOpen_biInter_finset fun z _ => ho z,
    Set.mem_iInter₂.2 fun z _ => ?_⟩
  · by_contra hn
    refine Set.eq_empty_iff_forall_notMem.1 hs (Θ e) ⟨hn, Set.mem_iInter₂.2 fun z hz => ?_⟩
    have : Φ e z = z := Set.mem_iInter₂.1 he z hz
    show Φ' (Θ e) (T z) = T z
    rw [← h, this]
  · show Φ 1 z = z
    rw [map_one]
    rfl

section
variable {F E J F' E' J' : Type} [Group F] [Group E] [Group F'] [Group E'] {C : Cv p F E J} {C' : Cv p F' E' J'}
  {ψ : C.M ≃+* C'.M} {T : Fx C.π ≃+* Fx C'.π}

theorem cj_symm_towers {e : E} {e' : E'} (h : C.ConjugatesAction C' T e e') : C'.ConjugatesAction C T.symm e' e := fun z => by
  obtain ⟨z, rfl⟩ := T.surjective z
  rw [← h z, T.symm_apply_apply, T.symm_apply_apply]

theorem cj_unique_of_injective (hi : Function.Injective C'.Φ) {e : E} {e1 e2 : E'} (h1 : C.ConjugatesAction C' T e e1)
    (h2 : C.ConjugatesAction C' T e e2) : e1 = e2 := by
  refine hi (RingEquiv.ext fun z => ?_)
  obtain ⟨z, rfl⟩ := T.surjective z
  exact (h1 z).symm.trans (h2 z)

theorem cj_mul_towers {a b : E} {a' b' : E'} (h1 : C.ConjugatesAction C' T a a') (h2 : C.ConjugatesAction C' T b b') :
    C.ConjugatesAction C' T (a * b) (a' * b') := fun z => by
  rw [map_mul C.Φ a b, map_mul C'.Φ a' b', RingAut.mul_apply (C.Φ a), RingAut.mul_apply (C'.Φ a'), h1, h2]

theorem exists_mulEquiv_tower_conj (hi : Function.Injective C.Φ) (hi' : Function.Injective C'.Φ) (h : ∀ e : E, ∃ e' : E', C.ConjugatesAction C' T e e')
    (h' : ∀ e' : E', ∃ e : E, C'.ConjugatesAction C T.symm e' e) : ∃ Θ : E ≃* E', ∀ e : E, C.ConjugatesAction C' T e (Θ e) := by
  choose f hf using h
  choose g hg using h'
  exact ⟨{ toFun := f
           invFun := g
           left_inv := fun e => cj_unique_of_injective hi (hg (f e)) (cj_symm_towers (hf e))
           right_inv := fun e => cj_unique_of_injective hi' (hf (g e)) (cj_symm_towers (hg e))
           map_mul' := fun a b => cj_unique_of_injective hi' (hf (a * b)) (cj_mul_towers (hf a) (hf b)) }, hf⟩
end

variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Group E'] [TopologicalSpace E']
  {C : Cv p F E J} {C' : Cv p F' E' J'} {ι : F →* E} {ι' : F' →* E'} {ψ : C.M ≃+* C'.M} {T : Fx C.π ≃+* Fx C'.π}
  {ε : ℕ → Qb p} {pr : E →* padicAbsGaloisGroup p} {pr' : E' →* padicAbsGaloisGroup p} {y : J → F} {y' : J' → F'} {h h' : ℤ_[p]} {g g' : ℕ}

theorem exists_tower_conj₂ (hC : C.IsCurveGaloisGroup ε ι pr y h g) (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g') (hT : C.OverT C' ψ T) (e : E) (e0 : E')
    (h0 : ∀ z : C.M, ψ (C.a e z) = C'.a e0 (ψ z)) : ∃ e' : E', C.ConjugatesAction C' T e e' := by
  obtain ⟨e', he'⟩ := hC'.2.2.2.2.2.2.2.2.2.1 ((T.symm.trans (C.Φ e)).trans T) fun z hz => by
    obtain ⟨z, rfl⟩ := ψ.surjective z
    have h1 : C.a e z = z := ψ.injective ((h0 z).trans (hz e0))
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ← hT z, T.symm_apply_apply, hC.2.2.2.2.2.2.2.2.1 e z, h1]
  refine ⟨e', fun z => ?_⟩
  rw [he', RingEquiv.trans_apply, RingEquiv.trans_apply, T.symm_apply_apply]

theorem projection_eq_of_tower_conj (hC : C.IsCurveGaloisGroup ε ι pr y h g) (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g') (hT : C.OverT C' ψ T)
    (hψ : ProPCurveIsomorphisms.Semi p 1 ψ) {e : E} {e' : E'} (h2 : C.ConjugatesAction C' T e e') : pr' e' = pr e := by
  refine AlgEquiv.ext fun s => (algebraMap (Qb p) C'.M).injective ?_
  have h1 := as_equiv hC hC' hT h2 (algebraMap (Qb p) C.M s)
  rw [(hC.2.2.2.2.1 e).1 s, hψ, hψ, (hC'.2.2.2.2.1 e').1] at h1
  exact h1.symm

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
