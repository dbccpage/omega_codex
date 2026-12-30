import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.LocalGroups.NormalExtensions

namespace AbsoluteGrothendieck.NodalDataConverse.Lc
open AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections

theorem lc_gal {G M L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Field M] [CharZero M] [Field L] [Algebra M L] [Algebra.IsAlgebraic M L] (a : G →* RingAut M)
    (hai : Function.Injective a) (ho : ∀ z : M, IsOpen {σ : G | a σ z = z})
    (hM : ∀ z : L, (∀ T : RingAut L, (∀ m : M, T (algebraMap M L m) = algebraMap M L m) → T z = z) →
      ∃ m : M, algebraMap M L m = z)
    (hl : ∀ σ : G, ∃ T : RingAut L, ∀ m : M, T (algebraMap M L m) = algebraMap M L (a σ m)) :
    ∃ (B : Type) (_ : Group B) (_ : TopologicalSpace B) (_ : IsTopologicalGroup B) (_ : CompactSpace B)
      (_ : T2Space B) (_ : TotallyDisconnectedSpace B) (pr : B →* G) (Φ : B →* RingAut L),
      Function.Surjective pr ∧ Function.Injective Φ ∧ (∀ z : L, IsOpen {e : B | Φ e z = z}) ∧
      (∀ (e : B) (m : M), Φ e (algebraMap M L m) = algebraMap M L (a (pr e) m)) ∧
      (∀ T : RingAut L, (∀ m : M, (∀ σ : G, a σ m = m) → T (algebraMap M L m) = algebraMap M L m) →
        ∃ e : B, Φ e = T) ∧
      ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] (φ : G' →* B),
        (∀ z : L, IsOpen {e : G' | Φ (φ e) z = z}) → Continuous φ := by
  let _ : MulSemiringAction G M := MulSemiringAction.compHom M a
  let K : Subfield M := FixedPoints.subfield G M
  have hK : ∀ m : M, m ∈ K ↔ ∀ σ : G, a σ m = m := fun m => Iff.rfl
  have hart : ∀ T : M ≃ₐ[K] M, ∃ σ : G, a σ = T.toRingEquiv := fun T =>
    exists_eq_aut_of_fixes_fixedField a ho T.toRingEquiv fun z hz => T.commutes ⟨z, (hK z).2 hz⟩
  have : Normal K M := by
    refine lc_normal K M (fun z => (finite_orbit_of_isOpen_stabilizer a ho z).subset ?_) fun z hz => ⟨⟨z, (hK z).2 fun σ => ?_⟩, rfl⟩
    · rintro _ ⟨T, rfl⟩
      obtain ⟨σ, hσ⟩ := hart T
      exact ⟨σ, congrArg (fun f : M ≃+* M => f z) hσ⟩
    · exact hz (AlgEquiv.ofRingEquiv (f := a σ) fun s => (hK s).1 s.2 σ)
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.trans K M L
  have hT : ∀ T : RingAut L, (∀ m : M, (∀ σ : G, a σ m = m) → T (algebraMap M L m) = algebraMap M L m) →
      ∃ e : L ≃ₐ[K] L, e.toRingEquiv = T := fun T h =>
    ⟨AlgEquiv.ofRingEquiv (f := T) fun s => h s ((hK s).1 s.2), rfl⟩
  have hl' : ∀ σ : G, ∃ e : L ≃ₐ[K] L, ∀ m : M, e (algebraMap M L m) = algebraMap M L (a σ m) := fun σ => by
    obtain ⟨T, h⟩ := hl σ
    obtain ⟨e, rfl⟩ := hT T fun m hm => by rw [h, hm]
    exact ⟨e, h⟩
  have : Normal K L := by
    refine lc_normal K L (fun z => ?_) fun z hz => ?_
    · have hi : IsIntegral K z := Algebra.IsIntegral.isIntegral z
      refine (Polynomial.rootSet_finite (minpoly K z) L).subset ?_
      rintro _ ⟨T, rfl⟩
      rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hi)]
      show Polynomial.aeval (T z) (minpoly K z) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    · obtain ⟨m, rfl⟩ := hM z fun T h => by
        obtain ⟨e, rfl⟩ := hT T fun m _ => h m
        exact hz e
      refine ⟨⟨m, (hK m).2 fun σ => ?_⟩, rfl⟩
      obtain ⟨e, he⟩ := hl' σ
      exact (algebraMap M L).injective ((he m).symm.trans (hz e))
  have : IsGalois K L := {}
  have hp : ∀ e : L ≃ₐ[K] L, ∃ σ : G, ∀ m : M, e (algebraMap M L m) = algebraMap M L (a σ m) := fun e => by
    obtain ⟨σ, hσ⟩ := hart (e.restrictNormal M)
    refine ⟨σ, fun m => ?_⟩
    rw [hσ]
    exact (AlgEquiv.restrictNormal_commutes e M m).symm
  choose pr hpr using hp
  have hu : ∀ (e : L ≃ₐ[K] L) (σ : G), (∀ m : M, e (algebraMap M L m) = algebraMap M L (a σ m)) → pr e = σ :=
    fun e σ h => hai (RingEquiv.ext fun m => (algebraMap M L).injective ((hpr e m).symm.trans (h m)))
  let pr' : (L ≃ₐ[K] L) →* G := MonoidHom.mk' pr fun e e' => hu _ _ fun m => by
    rw [AlgEquiv.mul_apply, hpr, hpr, ringAut_action_mul_apply]
  let Φ : (L ≃ₐ[K] L) →* RingAut L := MonoidHom.mk' (fun e => e.toRingEquiv) fun _ _ => rfl
  refine ⟨L ≃ₐ[K] L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    pr', Φ, fun σ => ?_, fun e e' h => ?_, fun z => ?_, hpr, hT, fun G' _ _ _ φ h => lc_cont φ h⟩
  · obtain ⟨e, he⟩ := hl' σ
    exact ⟨e, hu e σ he⟩
  · exact AlgEquiv.ext fun z => congrArg (fun f : L ≃+* L => f z) h
  · exact stabilizer_isOpen_of_isIntegral z

end AbsoluteGrothendieck.NodalDataConverse.Lc
