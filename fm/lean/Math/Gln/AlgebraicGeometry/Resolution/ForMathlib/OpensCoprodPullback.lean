import Mathlib
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprod

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Hironaka

universe u

private theorem isReduced_of_cover {X : Scheme.{u}} {J : Type u} {V : J → Scheme.{u}}
    (m : (j : J) → V j ⟶ X) (hm : ∀ j, IsOpenImmersion (m j))
    (hV : ∀ j, AlgebraicGeometry.IsReduced (V j))
    (hcov : ∀ x : ↥X, ∃ (j : J) (y : ↥(V j)), (m j).base y = x) :
    AlgebraicGeometry.IsReduced X := by
  have : ∀ x : ↥X, _root_.IsReduced ↥(X.presheaf.stalk x) := by
    intro x
    obtain ⟨j, y, hy⟩ := hcov x
    have := hm j
    have := hV j
    subst hy
    exact isReduced_of_injective (CommRingCat.Hom.hom ((m j).stalkMap y))
      (asIso ((m j).stalkMap y)).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk X

private theorem sigmaι_surj {J : Type u} (f : J → Scheme.{u}) (x : ↥(∐ f)) :
    ∃ (j : J) (y : ↥(f j)), (Sigma.ι f j).base y = x := by
  refine ⟨((sigmaMk f).symm x).1, ((sigmaMk f).symm x).2, ?_⟩
  rw [← sigmaMk_mk]
  simp

private theorem quasiCompact_to_spec_field {k : Type u} [Field k] {V : Scheme.{u}}
    [CompactSpace ↥V] (f : V ⟶ Spec (CommRingCat.of k)) : QuasiCompact f := by
  have : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  refine ⟨fun W hW hW' => ?_⟩
  rcases Set.eq_empty_or_nonempty W with rfl | ⟨z, hz⟩
  · simp
  · have hW2 : W = Set.univ := Set.eq_univ_of_forall fun w => by
      rw [Subsingleton.elim w z]; exact hz
    rw [hW2]
    simpa using isCompact_univ

private theorem quasiCompact_of_affine_finiteType {k : Type u} [Field k] {W' : Scheme.{u}}
    [IsAffine W'] (q : W' ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    {Z : Scheme.{u}} (g : W' ⟶ Z) : QuasiCompact g := by
  have hft : RingHom.FiniteType (q.appTop).hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)
      (Q := @RingHom.FiniteType) (f := q)).mp inferInstance
  let : Algebra ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := (q.appTop).hom.toAlgebra
  have : Algebra.FiniteType ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := hft
  have hk : IsNoetherianRing ↥(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) := by
    have e : ↥(CommRingCat.of k) ≃+* ↥Γ(Spec (CommRingCat.of k), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
    exact isNoetherianRing_of_surjective ↥(CommRingCat.of k) ↥Γ(Spec (CommRingCat.of k), ⊤)
      e.toRingHom e.surjective
  have : IsNoetherianRing ↥Γ(W', ⊤) :=
    Algebra.FiniteType.isNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤)
  have : TopologicalSpace.NoetherianSpace ↥(Spec Γ(W', ⊤)) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum ↥Γ(W', ⊤)))
  have e : ↥W' ≃ₜ ↥(Spec Γ(W', ⊤)) :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso W'.isoSpec)
  refine ⟨fun Vo hVo hVc => ?_⟩
  have he : IsCompact (e '' (⇑g ⁻¹' Vo)) := TopologicalSpace.NoetherianSpace.isCompact _
  rwa [Homeomorph.isCompact_image] at he

theorem isReduced_pullback_opensCoprodDesc (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) [IsReduced W'] (g' : W' ⟶ Y) :
    IsReduced (pullback g' (opensCoprodDesc Y U)) := by
  refine isReduced_of_cover
    (fun i => pullback.fst (pullback.snd g' (opensCoprodDesc Y U))
      (Sigma.ι (fun j => (U j).toScheme) i)) (fun i => inferInstance) ?_ ?_
  · intro i
    have hoi : IsOpenImmersion
        (Sigma.ι (fun j => (U j).toScheme) i ≫ opensCoprodDesc Y U) := by
      rw [sigmaι_opensCoprodDesc]
      infer_instance
    have : IsReduced
        (pullback g' (Sigma.ι (fun j => (U j).toScheme) i ≫ opensCoprodDesc Y U)) :=
      isReduced_of_isOpenImmersion
        (pullback.fst g' (Sigma.ι (fun j => (U j).toScheme) i ≫ opensCoprodDesc Y U))
    exact isReduced_of_isOpenImmersion
      (pullbackLeftPullbackSndIso g' (opensCoprodDesc Y U)
        (Sigma.ι (fun j => (U j).toScheme) i)).hom
  · intro x
    obtain ⟨i, y, hy⟩ :=
      sigmaι_surj (fun j => (U j).toScheme)
        ((pullback.snd g' (opensCoprodDesc Y U)).base x)
    obtain ⟨z, hz1, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback
        (f := pullback.snd g' (opensCoprodDesc Y U))
        (g := Sigma.ι (fun j => (U j).toScheme) i) x y hy.symm
    exact ⟨i, z, hz1⟩

theorem compactSpace_pullback_opensCoprodDesc (Y : Scheme.{u}) {ι : Type u} [Finite ι]
    (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [QuasiCompact g'] :
    CompactSpace ↥(pullback g' (opensCoprodDesc Y U)) := by
  have : IsAffine (opensCoprod Y U) := isAffine_opensCoprod Y U hU
  have : CompactSpace ↥(opensCoprod Y U) := inferInstance
  have : QuasiCompact (pullback.snd g' (opensCoprodDesc Y U)) := inferInstance
  constructor
  have hcp := QuasiCompact.isCompact_preimage (f := pullback.snd g' (opensCoprodDesc Y U))
    Set.univ isOpen_univ isCompact_univ
  simpa using hcp

theorem exists_affine_etale_cover_pullback_opensCoprodDesc {k : Type u} [Field k]
    (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    {ι : Type u} [Finite ι] (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) [IsAffine W'] [IsReduced W'] (q : W' ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] [QuasiCompact q] (g' : W' ⟶ Y) [Etale g'] (_hg : g' ≫ p = q) :
    ∃ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of k))
      (r : V ⟶ pullback g' (opensCoprodDesc Y U)),
      IsAffine V ∧ IsReduced V ∧ LocallyOfFiniteType s ∧ QuasiCompact s ∧
        Etale r ∧ Surjective r ∧
        r ≫ pullback.fst g' (opensCoprodDesc Y U) ≫ q = s := by
  have : QuasiCompact g' := quasiCompact_of_affine_finiteType q g'
  have : IsReduced (pullback g' (opensCoprodDesc Y U)) :=
    isReduced_pullback_opensCoprodDesc Y U W' g'
  have : CompactSpace ↥(pullback g' (opensCoprodDesc Y U)) :=
    compactSpace_pullback_opensCoprodDesc Y U hU W' g'
  have : LocallyOfFiniteType (pullback.fst g' (opensCoprodDesc Y U)) := inferInstance
  have : LocallyOfFiniteType (pullback.fst g' (opensCoprodDesc Y U) ≫ q) := inferInstance
  have : QuasiCompact (pullback.fst g' (opensCoprodDesc Y U) ≫ q) :=
    quasiCompact_to_spec_field _
  obtain ⟨V, s, r, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_affine_etale_cover_of_reduced (pullback g' (opensCoprodDesc Y U))
      (pullback.fst g' (opensCoprodDesc Y U) ≫ q)
  exact ⟨V, s, r, h1, h2, h3, h4, h5, h6, h7⟩

theorem etale_comp_fst_pullback_opensCoprodDesc (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (opensCoprodDesc Y U)) [Etale r] :
    Etale (r ≫ pullback.fst g' (opensCoprodDesc Y U)) := by
  have : Etale (pullback.fst g' (opensCoprodDesc Y U)) := inferInstance
  infer_instance

theorem etale_comp_snd_pullback_opensCoprodDesc (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Etale g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (opensCoprodDesc Y U)) [Etale r] :
    Etale (r ≫ pullback.snd g' (opensCoprodDesc Y U)) := by
  have : Etale (pullback.snd g' (opensCoprodDesc Y U)) := inferInstance
  infer_instance

theorem surjective_comp_fst_pullback_opensCoprodDesc (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (hU : iSup U = ⊤)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (opensCoprodDesc Y U)) [Surjective r] :
    Surjective (r ≫ pullback.fst g' (opensCoprodDesc Y U)) := by
  have := surjective_opensCoprodDesc Y U hU
  have : Surjective (pullback.fst g' (opensCoprodDesc Y U)) := inferInstance
  infer_instance

theorem surjective_comp_snd_pullback_opensCoprodDesc (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Surjective g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (opensCoprodDesc Y U)) [Surjective r] :
    Surjective (r ≫ pullback.snd g' (opensCoprodDesc Y U)) := by
  have : Surjective (pullback.snd g' (opensCoprodDesc Y U)) := inferInstance
  infer_instance

theorem comp_fst_comp_eq_comp_snd_comp_opensCoprodDesc (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (opensCoprodDesc Y U)) :
    r ≫ pullback.fst g' (opensCoprodDesc Y U) ≫ g' =
      r ≫ pullback.snd g' (opensCoprodDesc Y U) ≫ opensCoprodDesc Y U := by
  rw [pullback.condition]

end Hironaka
