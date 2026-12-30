import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntermediateStatements

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial

theorem as_tr (k' k : Type) [Field k'] [CharZero k'] [Field k] [CharZero k] (e : k' ≃+* k) (h : GeneratedByInertiaElements k') : GeneratedByInertiaElements k := by
  classical
  intro L _ A _ _ B _ D1
  let E : RatFunc k' ≃+* RatFunc k := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)
  have hE : ∀ q : k'[X], E (algebraMap k'[X] (RatFunc k') q) = algebraMap k[X] (RatFunc k) (q.map (e : k' →+* k)) :=
    fun q => IsFractionRing.ringEquivOfRingEquiv_algebraMap (Polynomial.mapEquiv e) q
  let A' : Algebra (RatFunc k') L := ((algebraMap (RatFunc k) L).comp (E : RatFunc k' →+* RatFunc k)).toAlgebra
  let B' : Algebra k' L := ((algebraMap k L).comp (e : k' →+* k)).toAlgebra
  have hA : ∀ z : RatFunc k', algebraMap (RatFunc k') L z = algebraMap (RatFunc k) L (E z) := fun _ => rfl
  have hB : ∀ c : k', algebraMap k' L c = algebraMap k L (e c) := fun _ => rfl
  have htw : IsScalarTower k' (RatFunc k') L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hA, hB, IsScalarTower.algebraMap_apply k' k'[X] (RatFunc k'), hE,
      IsScalarTower.algebraMap_apply k (RatFunc k) L, IsScalarTower.algebraMap_apply k k[X] (RatFunc k)]
    simp
  have hc : (algebraMap (RatFunc k') L).comp (E.symm : RatFunc k →+* RatFunc k') =
      ((RingEquiv.refl L : L ≃+* L) : L →+* L).comp (algebraMap (RatFunc k) L) := by
    refine RingHom.ext fun z => ?_
    simp [hA]
  have hfd : FiniteDimensional (RatFunc k') L := Module.Finite.of_equiv_equiv E.symm (RingEquiv.refl L) hc
  have hga : IsGalois (RatFunc k') L := IsGalois.of_equiv_equiv hc
  let T : (L ≃ₐ[RatFunc k'] L) →* (L ≃ₐ[RatFunc k] L) :=
    { toFun := fun δ => AlgEquiv.ofRingEquiv (f := δ.toRingEquiv) fun z => by
        have := δ.commutes (E.symm z)
        rw [hA, E.apply_symm_apply] at this
        exact this
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hT : ∀ (δ : L ≃ₐ[RatFunc k'] L) (z : L), T δ z = δ z := fun _ _ => rfl
  have hTs : Function.Surjective T := fun δ =>
    ⟨AlgEquiv.ofRingEquiv (f := δ.toRingEquiv) fun z => δ.commutes (E z), rfl⟩
  obtain ⟨D, g, hD, hg, hcl⟩ := h L (D1.image e.symm)
  refine ⟨D.image e, fun c => T (g (e.symm c)), fun c hc1 => ?_, fun c hc1 => ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨e.symm c, hD (Finset.mem_image_of_mem _ hc1), e.apply_symm_apply c⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc1
    obtain ⟨V, h1, h2⟩ := hg d hd
    refine ⟨⟨V.1, fun c => ?_, V.2.2⟩, ?_, ?_⟩
    · have := V.2.1 (e.symm c)
      rwa [hB, e.apply_symm_apply] at this
    · unfold LiesOver at h1 ⊢
      rw [hA, hE] at h1
      simpa using h1
    · show ∀ z : L, z ∈ V.1 ↔ g (e.symm (e d)) z ∈ V.1
      rw [e.symm_apply_apply]
      exact h2
  · have : (fun c : k => T (g (e.symm c))) '' ((D.image e : Finset k) : Set k) = T '' (g '' (D : Set k')) := by
      rw [Finset.coe_image, Set.image_image, Set.image_image]
      simp
    rw [this, ← MonoidHom.map_closure, hcl, Subgroup.map_top_of_surjective T hTs]

theorem as_st : St_Cut := by
  intro h k _ _ _ hk
  obtain ⟨e⟩ : Nonempty (ℂ ≃+* k) := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans hk.symm))
  exact as_tr ℂ k e h

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
