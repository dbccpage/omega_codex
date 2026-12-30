import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Assembly.IsomorphismLiftLemmas

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (Semi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isomorphismLift_of_kernelRuleIsFunctorial {K : Ker p} (hK : kernelRuleIsFunctorial K) : Lift p K := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ J C ι pr g F' _ _ _ _ _ _ E' _ _ _ _ _ _ J' C' ι' pr' g' σ ψ hG k hG' k' hr hψ
  let Ψ : AlgebraicClosure C.M ≃+* AlgebraicClosure C'.M := IsAlgClosure.equivOfEquiv _ _ ψ
  have hΨ : ∀ z : C.M, Ψ (algebraMap C.M (AlgebraicClosure C.M) z) = algebraMap C'.M (AlgebraicClosure C'.M) (ψ z) :=
    fun z => IsAlgClosure.equivOfEquiv_algebraMap _ _ ψ z
  have m1 : ∀ z ∈ Fx C.π, Ψ z ∈ Fx C'.π := fun z hz => map_mem_fixedField_of_places hK k k' hψ.1 hΨ (fun V hV => by
    obtain ⟨c, rfl⟩ := (hG.2.2.1 V).1 hV
    obtain ⟨c', hc⟩ := hψ.2.2.1 c
    exact ⟨_, (hG'.2.2.1 _).2 ⟨c', rfl⟩, hc⟩) hz
  have m2 : ∀ z ∈ Fx C'.π, Ψ.symm z ∈ Fx C.π := fun z hz => map_mem_fixedField_of_places hK k' k (semilinear_symm hψ.1) (symm_algebraMap_of_extends hΨ)
    (fun V hV => by
      obtain ⟨c', rfl⟩ := (hG'.2.2.1 V).1 hV
      obtain ⟨c, hc⟩ := hψ.2.2.2 c'
      exact ⟨_, (hG.2.2.1 _).2 ⟨c, rfl⟩, fun z => by rw [hc, ψ.apply_symm_apply]⟩) hz
  let T : Fx C.π ≃+* Fx C'.π :=
    { toFun := fun z => ⟨Ψ z, m1 _ z.2⟩
      invFun := fun z => ⟨Ψ.symm z, m2 _ z.2⟩
      left_inv := fun z => Subtype.ext (Ψ.symm_apply_apply z)
      right_inv := fun z => Subtype.ext (Ψ.apply_symm_apply z)
      map_mul' := fun x y => Subtype.ext (map_mul Ψ x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add Ψ x.1 y.1) }
  have hO : C.OverT C' ψ T := fun z => Subtype.ext (hΨ z)
  have hO' : C'.OverT C ψ.symm T.symm := symm_algebraMap_of_algebraMap hO
  have i1 := hG.2.2.2.2.2.2.2.1
  have i2 := hG'.2.2.2.2.2.2.2.1
  have fw : ∀ e : E, ∃ e' : E', pr' e' = σ * pr e * σ⁻¹ ∧ C.ConjugatesAction C' T e e' := fun e => by
    obtain ⟨e0, h0⟩ := (hr (pr e)).1 ⟨e, rfl⟩
    obtain ⟨e', a1, a2⟩ := exists_conjugate_lift_of_compatible hG hG' hO e e0 (hψ.2.1 e e0 h0)
    exact ⟨e', a1.trans h0, a2⟩
  obtain ⟨Θ, hΘ⟩ := exists_mulEquiv_tower_conj (T := T) i1 i2 (fun e => (fw e).imp fun _ h => h.2) fun e' => by
    obtain ⟨e0, h0⟩ := (hr (σ⁻¹ * pr' e' * σ)).2 ⟨e', by group⟩
    refine (exists_conjugate_lift_of_compatible hG' hG hO' e' e0 fun z => ?_).imp fun _ h => h.2
    rw [RingEquiv.symm_apply_eq, hψ.2.1 e0 e' (by rw [h0]; group), RingEquiv.apply_symm_apply]
  refine ⟨Θ, continuous_of_equivariant_open_stabilisers C.Φ C'.Φ T Θ i2 hG.2.2.2.2.2.2.2.2.1 hG'.2.2.2.2.2.2.2.2.1 hΘ, fun e => ?_, fun Θ1 => ⟨?_, ?_⟩⟩
  · obtain ⟨e', a1, a2⟩ := fw e
    rw [cj_unique_of_injective i2 (hΘ e) a2, a1]
  · rintro ⟨T1, a1, a2⟩
    obtain ⟨t, ht⟩ := exists_action_eq_of_fixes_functionField hG' (T.symm.trans T1) fun z => by
      rw [RingEquiv.trans_apply, hO', a1, ψ.apply_symm_apply]
    have h1 : ∀ z : Fx C.π, T1 z = C'.Φ (ι' t) (T z) := fun z => by rw [ht]; simp
    refine ⟨t, fun e => cj_unique_of_injective i2 (a2 e) fun z => ?_⟩
    rw [h1, h1, hΘ e z, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rintro ⟨t, ht⟩
    obtain ⟨δ, rfl⟩ := hG'.2.2.2.2.2.1.2.1 t
    refine ⟨T.trans (C'.Φ (ι' (C'.π δ))), fun z => ?_, fun e z => ?_⟩
    · rw [RingEquiv.trans_apply, hO]
      exact Subtype.ext ((hG'.2.2.2.2.2.2.2.2.2.1 δ _).trans (δ.commutes _))
    · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hΘ e z, ht, ← RingAut.mul_apply, ← RingAut.mul_apply,
        ← map_mul, ← map_mul, inv_mul_cancel_right]

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
