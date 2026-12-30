import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.NilpotentLiftLocal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NilpotentThickenings.PullbackSpecQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SmallExtensionPairRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SmallExtensionTangentCoordinates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.TangentCoordinatesInChart
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Algebra.PointDerivations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawLifting.JacobianPointedMultiplicationLift
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawLifting.JacobianResidueObstructionCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawLifting.JacobianResidueLiftOfCoboundary
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.CoboundaryOfSliceCoboundaries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.IntersectionSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.LocalRings.ResidueSmallExtensionKernel
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_orderedAffineCover_lift_mul_of_smooth

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing

universe u

namespace MulLiftAffineCover

@[reassoc]
theorem isoSpec_hom_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    hU.isoSpec.hom ≫ hU.fromSpec = U.ι := by
  rw [IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec]

section Chart

variable {T' T : Type u} [CommRing T'] [CommRing T]

theorem algebraMap_basicOpen {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of T')) {Q : P.Opens}
    (a : Γ(P, Q)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom p Q
    letI := Scheme.TwoAffineOpenCover.algebraOfHom p (P.basicOpen a)
    algebraMap T' Γ(P, P.basicOpen a) =
      (algebraMap Γ(P, Q) Γ(P, P.basicOpen a)).comp (algebraMap T' Γ(P, Q)) := by
  change ((Scheme.ΓSpecIso (.of T')).inv ≫ p.appLE ⊤ (P.basicOpen a) le_top).hom =
    (P.presheaf.map (homOfLE (P.basicOpen_le a)).op).hom.comp
      ((Scheme.ΓSpecIso (.of T')).inv ≫ p.appLE ⊤ Q le_top).hom
  rw [← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.appLE_map]

theorem lift_basicOpen (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {P P₀ A : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of T')) (p₀ : P₀ ⟶ Spec (CommRingCat.of T))
    (G : P₀ ⟶ P) (hG : IsPullback G p₀ p (Spec.map (CommRingCat.ofHom π)))
    (f : A ⟶ Spec (CommRingCat.of T')) (μ : P₀ ⟶ A)
    (Q : P.Opens) (hQ : IsAffineOpen Q)
    (εQ : letI := Scheme.TwoAffineOpenCover.algebraOfHom p Q
      Spec (CommRingCat.of (Γ(P, Q) ⧸ (RingHom.ker π).map (algebraMap T' Γ(P, Q)))) ≅ ↑(G ⁻¹ᵁ Q))
    (hεQ : letI := Scheme.TwoAffineOpenCover.algebraOfHom p Q
      εQ.hom ≫ G ∣_ Q ≫ hQ.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(P, Q))))))
    (a : Γ(P, Q)) (x : Spec (CommRingCat.of (Localization.Away a)) ⟶ A)
    (hx1 : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap Γ(P, Q) (Localization.Away a))) ≫
      hQ.isoSpec.inv ≫ Q.ι ≫ p)
    (hx2 : letI := Scheme.TwoAffineOpenCover.algebraOfHom p Q
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (((RingHom.ker π).map (algebraMap T' Γ(P, Q))).map (algebraMap Γ(P, Q) (Localization.Away a))))) ≫ x =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (((RingHom.ker π).map (algebraMap T' Γ(P, Q))).map (algebraMap Γ(P, Q) (Localization.Away a)))
        (algebraMap Γ(P, Q) (Localization.Away a)) Ideal.le_comap_map)) ≫ εQ.hom ≫ (G ⁻¹ᵁ Q).ι ≫ μ) :
    ∃ m : (↑(P.basicOpen a) : Scheme.{u}) ⟶ A,
      m ≫ f = (P.basicOpen a).ι ≫ p ∧ G ∣_ (P.basicOpen a) ≫ m = (G ⁻¹ᵁ (P.basicOpen a)).ι ≫ μ := by
  letI iQ := Scheme.TwoAffineOpenCover.algebraOfHom p Q
  letI iD := Scheme.TwoAffineOpenCover.algebraOfHom p (P.basicOpen a)
  have hD : IsAffineOpen (P.basicOpen a) := hQ.basicOpen a
  haveI := hQ.isLocalization_basicOpen a
  haveI : IsClosedImmersion G :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) hG.flip
      (IsClosedImmersion.spec_of_surjective _ hπ)

  obtain ⟨-, εD, hεD⟩ :=
    AlgebraicGeometry.IsPullback.exists_iso_Spec_quotient_comp_morphismRestrict_eq π hπ hker p p₀ G hG
      (P.basicOpen a) hD

  let locφ : Localization.Away a →+* Γ(P, P.basicOpen a) :=
    (Localization.algEquiv (Submonoid.powers a) Γ(P, P.basicOpen a)).toRingHom
  have hres : locφ.comp (algebraMap Γ(P, Q) (Localization.Away a)) = algebraMap Γ(P, Q) Γ(P, P.basicOpen a) :=
    RingHom.ext fun r => (Localization.algEquiv (Submonoid.powers a) Γ(P, P.basicOpen a)).commutes r
  have hres' : (algebraMap Γ(P, Q) Γ(P, P.basicOpen a)) = (P.presheaf.map (homOfLE (P.basicOpen_le a)).op).hom :=
    rfl
  have hφD := algebraMap_basicOpen p a

  have hJ : (((RingHom.ker π).map (algebraMap T' Γ(P, Q))).map (algebraMap Γ(P, Q) (Localization.Away a))).map
      locφ = (RingHom.ker π).map (algebraMap T' Γ(P, P.basicOpen a)) := by
    rw [Ideal.map_map, Ideal.map_map, hres, ← hφD]
  let qbar : Localization.Away a ⧸ ((RingHom.ker π).map (algebraMap T' Γ(P, Q))).map
      (algebraMap Γ(P, Q) (Localization.Away a)) →+* Γ(P, P.basicOpen a) ⧸
        (RingHom.ker π).map (algebraMap T' Γ(P, P.basicOpen a)) :=
    Ideal.quotientMap _ locφ (hJ ▸ Ideal.le_comap_map)

  refine ⟨hD.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom locφ) ≫ x, ?_, ?_⟩
  ·
    rw [Category.assoc, Category.assoc, hx1, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hres, hres',
      CommRingCat.ofHom_hom, ← Category.assoc hQ.isoSpec.inv Q.ι p, IsAffineOpen.isoSpec_inv_ι,
      hQ.map_fromSpec_assoc hD, isoSpec_hom_fromSpec_assoc]
  ·
    have hring : CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(P, Q)))) ≫
        CommRingCat.ofHom (Ideal.quotientMap
          (((RingHom.ker π).map (algebraMap T' Γ(P, Q))).map (algebraMap Γ(P, Q) (Localization.Away a)))
          (algebraMap Γ(P, Q) (Localization.Away a)) Ideal.le_comap_map) ≫ CommRingCat.ofHom qbar =
        P.presheaf.map (homOfLE (P.basicOpen_le a)).op ≫
          CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(P, P.basicOpen a)))) := by
      ext r
      change qbar (Ideal.quotientMap _ (algebraMap Γ(P, Q) (Localization.Away a)) Ideal.le_comap_map
        (Ideal.Quotient.mk _ r)) = Ideal.Quotient.mk _ ((P.presheaf.map (homOfLE (P.basicOpen_le a)).op).hom r)
      rw [Ideal.quotientMap_mk]
      change Ideal.quotientMap _ locφ (hJ ▸ Ideal.le_comap_map) (Ideal.Quotient.mk _ _) = _
      rw [Ideal.quotientMap_mk, ← hres', ← hres]
      rfl
    have hsq : CommRingCat.ofHom locφ ≫
        CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(P, P.basicOpen a)))) =
        CommRingCat.ofHom (Ideal.Quotient.mk (((RingHom.ker π).map (algebraMap T' Γ(P, Q))).map
          (algebraMap Γ(P, Q) (Localization.Away a)))) ≫ CommRingCat.ofHom qbar := by
      rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg CommRingCat.ofHom (Ideal.quotientMap_comp_mk (hJ ▸ Ideal.le_comap_map)).symm
    have key : Spec.map (CommRingCat.ofHom qbar) ≫ Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (((RingHom.ker π).map (algebraMap T' Γ(P, Q))).map (algebraMap Γ(P, Q) (Localization.Away a)))
        (algebraMap Γ(P, Q) (Localization.Away a)) Ideal.le_comap_map)) ≫ εQ.hom ≫ (G ⁻¹ᵁ Q).ι =
        εD.hom ≫ (G ⁻¹ᵁ (P.basicOpen a)).ι := by
      rw [← cancel_mono G]
      simp only [Category.assoc]
      rw [← morphismRestrict_ι, ← morphismRestrict_ι, ← isoSpec_hom_fromSpec hQ,
        ← isoSpec_hom_fromSpec hD, reassoc_of% hεQ, reassoc_of% hεD, ← Spec.map_comp_assoc,
        ← Spec.map_comp_assoc, hring, Spec.map_comp_assoc, hQ.map_fromSpec hD]
    rw [← cancel_epi εD.hom, reassoc_of% hεD, ← Spec.map_comp_assoc, hsq,
      Spec.map_comp_assoc, hx2, reassoc_of% key]

end Chart

end MulLiftAffineCover

namespace MulLiftAffineCover

section Assemble

variable {T' T : Type u} [CommRing T'] [CommRing T]

theorem isPullback_prodMap {S S' A A₀ : Scheme.{u}} (s : S ⟶ S') (f : A ⟶ S') (f₀ : A₀ ⟶ S) (g : A₀ ⟶ A)
    (hg : IsPullback g f₀ f s)
    (w : (pullback.fst f₀ f₀ ≫ g) ≫ f = (pullback.snd f₀ f₀ ≫ g) ≫ f) :
    IsPullback (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g) w)
      (pullback.fst f₀ f₀ ≫ f₀) (pullback.fst f f ≫ f) s := by
  refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _ (fun c => ?_) (fun c => ?_) (fun c => ?_)
    (fun c m h₁ h₂ => ?_))
  · rw [← Category.assoc, pullback.lift_fst, Category.assoc, hg.w, Category.assoc]
  · exact pullback.lift
      (hg.lift (c.fst ≫ pullback.fst f f) c.snd (by rw [Category.assoc]; exact c.condition))
      (hg.lift (c.fst ≫ pullback.snd f f) c.snd
        (by rw [Category.assoc, ← pullback.condition]; exact c.condition))
      (by rw [hg.lift_snd, hg.lift_snd])
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, hg.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, hg.lift_fst]
  · change _ ≫ pullback.fst f₀ f₀ ≫ f₀ = c.snd
    rw [← Category.assoc, pullback.lift_fst, hg.lift_snd]
  · apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply hg.hom_ext
      · rw [hg.lift_fst, Category.assoc, ← pullback.lift_fst (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g) w,
          ← Category.assoc, h₁]
      · rw [hg.lift_snd, Category.assoc]
        exact h₂
    · rw [pullback.lift_snd]
      apply hg.hom_ext
      · rw [hg.lift_fst, Category.assoc, ← pullback.lift_snd (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g) w,
          ← Category.assoc, h₁]
      · rw [hg.lift_snd, Category.assoc, ← pullback.condition]
        exact h₂

theorem chart_lifts (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {P P₀ A : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of T')) (p₀ : P₀ ⟶ Spec (CommRingCat.of T))
    (G : P₀ ⟶ P) (hG : IsPullback G p₀ p (Spec.map (CommRingCat.ofHom π)))
    (f : A ⟶ Spec (CommRingCat.of T')) [Smooth f] (μ : P₀ ⟶ A)
    (hμ : μ ≫ f = p₀ ≫ Spec.map (CommRingCat.ofHom π))
    (Q : P.Opens) (hQ : IsAffineOpen Q) :
    ∃ (ι : Type u) (a : ι → Γ(P, Q)) (c : ι →₀ Γ(P, Q)), (c.sum fun i r => r • a i) = 1 ∧
      ∀ i, ∃ m : (↑(P.basicOpen (a i)) : Scheme.{u}) ⟶ A,
        m ≫ f = (P.basicOpen (a i)).ι ≫ p ∧ G ∣_ (P.basicOpen (a i)) ≫ m = (G ⁻¹ᵁ (P.basicOpen (a i))).ι ≫ μ := by
  letI iQ := Scheme.TwoAffineOpenCover.algebraOfHom p Q
  obtain ⟨hJ, εQ, hεQ⟩ :=
    AlgebraicGeometry.IsPullback.exists_iso_Spec_quotient_comp_morphismRestrict_eq π hπ hker p p₀ G hG Q hQ
  have hx₀ : (εQ.hom ≫ (G ⁻¹ᵁ Q).ι ≫ μ) ≫ f =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(P, Q))))) ≫
        hQ.isoSpec.inv ≫ Q.ι ≫ p := by
    rw [← hεQ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hμ, morphismRestrict_ι_assoc, hG.w]
  obtain ⟨ι, a, hspan, hx⟩ :=
    AlgebraicGeometry.Smooth.exists_span_eq_top_and_forall_exists_lift_away_of_isNilpotent f
      ((RingHom.ker π).map (algebraMap T' Γ(P, Q))) hJ (hQ.isoSpec.inv ≫ Q.ι ≫ p)
      (εQ.hom ≫ (G ⁻¹ᵁ Q).ι ≫ μ) hx₀
  have h1 : (1 : Γ(P, Q)) ∈ Ideal.span (Set.range a) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨ι, a, c, hc, fun i => ?_⟩
  obtain ⟨x, hx1, hx2⟩ := hx i
  exact lift_basicOpen π hπ hker p p₀ G hG f μ Q hQ εQ hεQ (a i) x hx1 hx2

theorem cover_lifts (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {P P₀ A : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of T')) (p₀ : P₀ ⟶ Spec (CommRingCat.of T))
    (G : P₀ ⟶ P) (hG : IsPullback G p₀ p (Spec.map (CommRingCat.ofHom π)))
    (f : A ⟶ Spec (CommRingCat.of T')) [Smooth f] (μ : P₀ ⟶ A)
    (hμ : μ ≫ f = p₀ ≫ Spec.map (CommRingCat.ofHom π)) [CompactSpace ↥P] :
    ∃ (𝒲 : P.OrderedAffineCover) (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A),
      (∀ i, m i ≫ f = (𝒲.U i).ι ≫ p) ∧ (∀ i, G ∣_ (𝒲.U i) ≫ m i = (G ⁻¹ᵁ (𝒲.U i)).ι ≫ μ) := by
  classical

  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : P.affineOpens => ((U : P.Opens) : Set P))
    (fun U => (U : P.Opens).isOpen) (by
      intro x _
      have hx : x ∈ (⨆ U : P.affineOpens, (U : P.Opens)) := by
        rw [iSup_affineOpens_eq_top]; trivial
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact Set.mem_iUnion.mpr ⟨U, hU⟩)

  have chart := fun j : ↥t =>
    chart_lifts π hπ hker p p₀ G hG f μ hμ (j.1 : P.Opens) j.1.2
  choose ιj a c hc mdata using chart
  choose m hm1 hm2 using mdata

  let I : Type u := Σ j : ↥t, ↥(c j).support
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have hcov : ⨆ i : I, P.basicOpen (a i.1 i.2.1) = ⊤ := by
    rw [← top_le_iff]
    intro x _
    obtain ⟨j₀, hj₀, hxj⟩ : ∃ j ∈ t, x ∈ ((j : P.Opens) : Set P) := by
      simpa only [Set.mem_iUnion, exists_prop] using ht (Set.mem_univ x)
    let j : ↥t := ⟨j₀, hj₀⟩
    have hS : Ideal.span ((fun k => a j k) '' (↑(c j).support : Set (ιj j))) = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← hc j, Finsupp.sum]
      exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    have hQeq := (j₀.2.iSup_basicOpen_eq_self_iff).mpr hS
    have hxQ : x ∈ ⨆ s : ↥((fun k => a j k) '' (↑(c j).support : Set (ιj j))), P.basicOpen (s : Γ(P, j₀)) := by
      rw [hQeq]; exact hxj
    obtain ⟨⟨_, k, hk, rfl⟩, hxk⟩ := TopologicalSpace.Opens.mem_iSup.mp hxQ
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨j, ⟨k, hk⟩⟩, hxk⟩
  exact ⟨Scheme.OrderedAffineCover.mk I (fun i => P.basicOpen (a i.1 i.2.1)) (fun i => i.1.1.2.basicOpen _) hcov,
    fun i => m i.1 i.2.1, fun i => hm1 i.1 i.2.1, fun i => hm2 i.1 i.2.1⟩

end Assemble

end MulLiftAffineCover

theorem solution
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π))
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π))) :
    ∃ (𝒲 : (pullback f f).OrderedAffineCover) (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A),
      (∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f) ∧
      (∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g) := by
  haveI := hs
  haveI := hp
  haveI : CompactSpace ↥A := QuasiCompact.compactSpace_of_compactSpace f
  have hG := MulLiftAffineCover.isPullback_prodMap (Spec.map (CommRingCat.ofHom π)) f f₀ g hg
    (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])
  have hμ : ((L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩
      ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g) ≫ f =
      (pullback.fst f₀ f₀ ≫ f₀) ≫ Spec.map (CommRingCat.ofHom π) := by
    rw [Category.assoc, hg.w, ← Category.assoc,
      (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).2]
  obtain ⟨𝒲, m, h1, h2⟩ := MulLiftAffineCover.cover_lifts π hπ hker (pullback.fst f f ≫ f) (pullback.fst f₀ f₀ ≫ f₀) _ hG f _ hμ
  exact ⟨𝒲, m, h1, h2⟩

end S_GoodReductionJacobian_RelativeGroupLaw_exists_orderedAffineCover_lift_mul_of_smooth
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_orderedAffineCover_lift_mul_of_smooth
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π))
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π))) :
    ∃ (𝒲 : (pullback f f).OrderedAffineCover) (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A),
      (∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f) ∧
      (∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_orderedAffineCover_lift_mul_of_smooth.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isPullback_fibre_prod_and_slices_of_section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    {S K : Type u} [CommRing S] [CommRing K] (r : S →+* K)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S)) [IsSeparated f]
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _)
    {AK : Scheme.{u}} (aK : AK ⟶ A) (xK : AK ⟶ Spec (CommRingCat.of K))
    (haK : IsPullback aK xK f (Spec.map (CommRingCat.ofHom r))) :
    ∃ (p₁ p₂ : pullback (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r)) ⟶ AK)
      (eK : Spec (CommRingCat.of K) ⟶ AK)
      (iX iY : AK ⟶ pullback (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r))),
      p₁ ≫ aK = pullback.fst (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r)) ≫ pullback.fst f f ∧
      p₁ ≫ xK = pullback.snd (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r)) ∧
      p₂ ≫ aK = pullback.fst (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r)) ≫ pullback.snd f f ∧
      p₂ ≫ xK = pullback.snd (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r)) ∧
      IsPullback p₁ p₂ xK xK ∧
      eK ≫ aK = Spec.map (CommRingCat.ofHom r) ≫ e ∧ eK ≫ xK = 𝟙 _ ∧
      IsClosedImmersion iX ∧ iX ≫ p₁ = 𝟙 AK ∧ iX ≫ p₂ = xK ≫ eK ∧
      iX ≫ pullback.fst (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r))
        = aK ≫ pullback.lift (𝟙 A) (f ≫ e) (by rw [Category.id_comp, Category.assoc, he, Category.comp_id]) ∧
      IsClosedImmersion iY ∧ iY ≫ p₁ = xK ≫ eK ∧ iY ≫ p₂ = 𝟙 AK ∧
      iY ≫ pullback.fst (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r))
        = aK ≫ pullback.lift (f ≫ e) (𝟙 A) (by rw [Category.id_comp, Category.assoc, he, Category.comp_id]) := by

  let σ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S) := Spec.map (CommRingCat.ofHom r)
  let qP : pullback f f ⟶ Spec (CommRingCat.of S) := pullback.fst f f ≫ f
  let πP := pullback.fst qP σ
  let πK := pullback.snd qP σ
  have hσ : Spec.map (CommRingCat.ofHom r) = σ := rfl

  have w₁ : (πP ≫ pullback.fst f f) ≫ f = πK ≫ σ := by
    rw [Category.assoc]; exact pullback.condition
  have w₂ : (πP ≫ pullback.snd f f) ≫ f = πK ≫ σ := by
    rw [Category.assoc, ← pullback.condition]; exact pullback.condition
  let p₁ : pullback qP σ ⟶ AK := haK.lift (πP ≫ pullback.fst f f) πK w₁
  let p₂ : pullback qP σ ⟶ AK := haK.lift (πP ≫ pullback.snd f f) πK w₂
  have hp₁a : p₁ ≫ aK = πP ≫ pullback.fst f f := haK.lift_fst _ _ _
  have hp₁x : p₁ ≫ xK = πK := haK.lift_snd _ _ _
  have hp₂a : p₂ ≫ aK = πP ≫ pullback.snd f f := haK.lift_fst _ _ _
  have hp₂x : p₂ ≫ xK = πK := haK.lift_snd _ _ _

  have hL : IsPullback πP p₁ (pullback.fst f f) aK := by
    refine (IsPullback.paste_vert_iff haK hp₁a.symm).mp ?_
    rw [hp₁x]
    exact IsPullback.of_hasPullback qP σ

  have hM : IsPullback (πP ≫ pullback.snd f f) p₁ f (aK ≫ f) :=
    IsPullback.paste_horiz hL (IsPullback.of_hasPullback f f).flip

  have hP : IsPullback p₁ p₂ xK xK := by
    have hM' : IsPullback (p₂ ≫ aK) p₁ f (xK ≫ Spec.map (CommRingCat.ofHom r)) := by
      rw [hp₂a, ← haK.w]; exact hM
    exact ((IsPullback.paste_horiz_iff haK (by rw [hp₁x, hp₂x])).mp hM').flip

  haveI : IsSeparated xK := MorphismProperty.of_isPullback haK inferInstance
  haveI : IsSeparated p₁ := MorphismProperty.of_isPullback hP.flip inferInstance
  haveI : IsSeparated p₂ := MorphismProperty.of_isPullback hP inferInstance

  have we : (Spec.map (CommRingCat.ofHom r) ≫ e) ≫ f = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom r) := by
    rw [Category.assoc, he, Category.comp_id, Category.id_comp]
  let eK : Spec (CommRingCat.of K) ⟶ AK := haK.lift (Spec.map (CommRingCat.ofHom r) ≫ e) (𝟙 _) we
  have heKa : eK ≫ aK = Spec.map (CommRingCat.ofHom r) ≫ e := haK.lift_fst _ _ _
  have heKx : eK ≫ xK = 𝟙 _ := haK.lift_snd _ _ _

  have wX : 𝟙 AK ≫ xK = (xK ≫ eK) ≫ xK := by rw [Category.assoc, heKx, Category.comp_id, Category.id_comp]
  have wY : (xK ≫ eK) ≫ xK = 𝟙 AK ≫ xK := wX.symm
  let iX : AK ⟶ pullback qP σ := hP.lift (𝟙 AK) (xK ≫ eK) wX
  let iY : AK ⟶ pullback qP σ := hP.lift (xK ≫ eK) (𝟙 AK) wY
  have hiX₁ : iX ≫ p₁ = 𝟙 AK := hP.lift_fst _ _ _
  have hiX₂ : iX ≫ p₂ = xK ≫ eK := hP.lift_snd _ _ _
  have hiY₁ : iY ≫ p₁ = xK ≫ eK := hP.lift_fst _ _ _
  have hiY₂ : iY ≫ p₂ = 𝟙 AK := hP.lift_snd _ _ _
  have hiXc : IsClosedImmersion iX := by
    haveI : IsClosedImmersion (iX ≫ p₁) := by rw [hiX₁]; infer_instance
    exact IsClosedImmersion.of_comp iX p₁
  have hiYc : IsClosedImmersion iY := by
    haveI : IsClosedImmersion (iY ≫ p₂) := by rw [hiY₂]; infer_instance
    exact IsClosedImmersion.of_comp iY p₂

  have hslX : iX ≫ πP = aK ≫ pullback.lift (𝟙 A) (f ≫ e)
      (by rw [Category.id_comp, Category.assoc, he, Category.comp_id]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.comp_id, ← hp₁a, ← Category.assoc, hiX₁,
        Category.id_comp]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, ← hp₂a, ← Category.assoc, hiX₂, Category.assoc, heKa,
        ← Category.assoc, ← haK.w, Category.assoc]
  have hslY : iY ≫ πP = aK ≫ pullback.lift (f ≫ e) (𝟙 A)
      (by rw [Category.id_comp, Category.assoc, he, Category.comp_id]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, ← hp₁a, ← Category.assoc, hiY₁, Category.assoc, heKa,
        ← Category.assoc, ← haK.w, Category.assoc]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id, ← hp₂a, ← Category.assoc, hiY₂,
        Category.id_comp]
  exact ⟨p₁, p₂, eK, iX, iY, hp₁a, hp₁x, hp₂a, hp₂x, hP, heKa, heKx, hiXc, hiX₁, hiX₂, hslX, hiYc, hiY₁, hiY₂, hslY⟩
end S_AlgebraicGeometry_exists_isPullback_fibre_prod_and_slices_of_section
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_isPullback_fibre_prod_and_slices_of_section
    {S K : Type u} [CommRing S] [CommRing K] (r : S →+* K)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S)) [IsSeparated f]
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _)
    {AK : Scheme.{u}} (aK : AK ⟶ A) (xK : AK ⟶ Spec (CommRingCat.of K))
    (haK : IsPullback aK xK f (Spec.map (CommRingCat.ofHom r))) :
    ∃ (p₁ p₂ : pullback (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r)) ⟶ AK)
      (eK : Spec (CommRingCat.of K) ⟶ AK)
      (iX iY : AK ⟶ pullback (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r))),
      p₁ ≫ aK = pullback.fst (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r)) ≫ pullback.fst f f ∧
      p₁ ≫ xK = pullback.snd (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r)) ∧
      p₂ ≫ aK = pullback.fst (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r)) ≫ pullback.snd f f ∧
      p₂ ≫ xK = pullback.snd (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r)) ∧
      IsPullback p₁ p₂ xK xK ∧
      eK ≫ aK = Spec.map (CommRingCat.ofHom r) ≫ e ∧ eK ≫ xK = 𝟙 _ ∧
      IsClosedImmersion iX ∧ iX ≫ p₁ = 𝟙 AK ∧ iX ≫ p₂ = xK ≫ eK ∧
      iX ≫ pullback.fst (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r))
        = aK ≫ pullback.lift (𝟙 A) (f ≫ e) (by rw [Category.id_comp, Category.assoc, he, Category.comp_id]) ∧
      IsClosedImmersion iY ∧ iY ≫ p₁ = xK ≫ eK ∧ iY ≫ p₂ = 𝟙 AK ∧
      iY ≫ pullback.fst (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom r))
        = aK ≫ pullback.lift (f ≫ e) (𝟙 A) (by rw [Category.id_comp, Category.assoc, he, Category.comp_id]) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isPullback_fibre_prod_and_slices_of_section.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mul_lift_of_smallExtension
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing TensorProduct AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover"

universe u

namespace SmallExtensionMulLift

theorem exists_pointDerivations_comp_eq {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] (ev : R →+* k)
    {W C0 C1 : Type u} [AddCommGroup W] [Module k W] [AddCommGroup C0] [Module k C0] [AddCommGroup C1] [Module k C1]
    (d : C0 →ₗ[k] C1) (c : ↥(Algebra.PointDerivations k R ev (W →ₗ[k] C1)))
    (h : ∀ (a : R) (w : W), ∃ b : C0, d b = c.1 a w) :
    ∃ b : ↥(Algebra.PointDerivations k R ev (W →ₗ[k] C0)), ∀ (a : R) (w : W), d (b.1 a w) = c.1 a w := by
  classical
  obtain ⟨g₀, hg₀⟩ := LinearMap.exists_rightInverse_of_surjective d.rangeRestrict (LinearMap.range_rangeRestrict d)
  have hmem : ∀ (a : R) (w : W), c.1 a w ∈ LinearMap.range d := fun a w => by
    obtain ⟨b, hb⟩ := h a w; exact ⟨b, hb⟩

  let β : R → (W →ₗ[k] C0) := fun a => g₀.comp ((c.1 a).codRestrict (LinearMap.range d) (hmem a))
  have hβ : ∀ a w, β a w = g₀ ⟨c.1 a w, hmem a w⟩ := fun a w => rfl
  have hβd : ∀ a w, d (β a w) = c.1 a w := by
    intro a w
    have := LinearMap.congr_fun hg₀ ⟨c.1 a w, hmem a w⟩
    rw [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [hβ]
    exact congrArg Subtype.val this

  have hβadd : ∀ a a', β (a + a') = β a + β a' := by
    intro a a'; ext w
    rw [LinearMap.add_apply, hβ, hβ, hβ, ← map_add]
    congr 1; apply Subtype.ext
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
  have hβsmul : ∀ (r : k) a, β (r • a) = r • β a := by
    intro r a; ext w
    rw [LinearMap.smul_apply, hβ, hβ, ← map_smul]
    congr 1; apply Subtype.ext
    simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply]
  let βlin : R →ₗ[k] (W →ₗ[k] C0) := { toFun := β, map_add' := hβadd, map_smul' := hβsmul }
  refine ⟨⟨βlin, fun a a' => ?_⟩, fun a w => hβd a w⟩
  ext w
  show β (a * a') w = (ev a • β a' + ev a' • β a) w
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hβ, hβ, hβ, ← map_smul, ← map_smul, ← map_add]
  congr 1; apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul, c.2 a a', LinearMap.add_apply, LinearMap.smul_apply]

theorem main
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f)
    (he : Spec.map (CommRingCat.ofHom π) ≫ e.1 = (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ g) :
    ∃ m : pullback f f ⟶ A, m ≫ f = pullback.fst f f ≫ f ∧
      pullback.lift e.1 e.1 rfl ≫ m = e.1 ∧
      (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ≫ m =
        (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g := by
  classical
  by_cases hI : RingHom.ker π ≤ maximalIdeal T'
  swap
  ·
    obtain ⟨x, hxk, hxm⟩ := Set.not_subset.mp hI
    have hu : IsUnit x := of_not_not ((IsLocalRing.mem_maximalIdeal x).not.mp hxm)
    have hπx : π x = 0 := (RingHom.mem_ker).mp hxk
    have h01 : (0 : T) = 1 := isUnit_zero_iff.mp (hπx ▸ hu.map π)
    haveI : Subsingleton T := subsingleton_of_zero_eq_one h01
    haveI : IsEmpty ↥(Spec (CommRingCat.of T)) := show IsEmpty (PrimeSpectrum T) from inferInstance
    haveI : IsEmpty ↥(pullback f₀ f₀) := ⟨fun p => IsEmpty.false ((pullback.fst f₀ f₀ ≫ f₀).base p)⟩
    refine ⟨pullback.fst f f, rfl, pullback.lift_fst _ _ _, ?_⟩
    exact Limits.IsInitial.hom_ext (AlgebraicGeometry.isInitialOfIsEmpty) _ _

  have hle : ∀ a ∈ RingHom.ker π, residue T' a = 0 := fun a ha =>
    (Ideal.Quotient.eq_zero_iff_mem).mpr (hI ha)
  let ρ : T →+* ResidueField T' :=
    (Ideal.Quotient.lift (RingHom.ker π) (residue T') hle).comp (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom
  have hρ : ρ.comp π = residue T' := by
    ext a
    have h1 : (RingHom.quotientKerEquivOfSurjective hπ) (Ideal.Quotient.mk (RingHom.ker π) a) = π a := by
      simp [RingHom.quotientKerEquivOfSurjective]
    have h2 : (RingHom.quotientKerEquivOfSurjective hπ).symm (π a) = Ideal.Quotient.mk (RingHom.ker π) a := by
      rw [← h1, RingEquiv.symm_apply_apply]
    show (Ideal.Quotient.lift (RingHom.ker π) (residue T') hle) ((RingHom.quotientKerEquivOfSurjective hπ).symm (π a)) = residue T' a
    rw [h2, Ideal.Quotient.lift_mk]

  obtain ⟨V, _, _, _, _, _, _, _, ι, hι, hιI⟩ :
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ResidueField T') V) (_ : Module.Finite (ResidueField T') V)
        (_ : Module T' V) (_ : IsScalarTower T' (ResidueField T') V)
        (_ : Module (ResidueField T')ᵐᵒᵖ V) (_ : IsCentralScalar (ResidueField T') V) (ι : V →ₗ[T'] T'),
        Function.Injective ι ∧ LinearMap.range ι = Submodule.restrictScalars T' (RingHom.ker π) :=
    IsLocalRing.exists_module_residueField_linearMap_range_eq_ker_ringHom_of_mul_maximalIdeal_eq_bot π hsmall

  haveI := hp
  haveI := hs
  haveI : IsSeparated (pullback.fst f f ≫ f) := inferInstance

  obtain ⟨𝒲, m, hmf, hmμ⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_orderedAffineCover_lift_mul_of_smooth T' T π hπ hker f₀ L₀ h₀ f hs hp g hg

  let sρ : Spec (CommRingCat.of (ResidueField T')) ⟶ Spec (CommRingCat.of T) := Spec.map (CommRingCat.ofHom ρ)
  let fk := RelativeGroupLaw.baseChangeStr sρ f₀
  let i₀ : pullback f₀ sρ ⟶ A₀ := pullback.fst f₀ sρ
  have hi₀ : IsPullback i₀ fk f₀ sρ := IsPullback.of_hasPullback f₀ sρ
  let Lk : RelativeGroupLaw (ResidueField T') fk := L₀.baseChange sρ

  obtain ⟨Ue, hUe, e₁, he₁⟩ : ∃ (Ue : (pullback f₀ sρ).Opens) (_ : IsAffineOpen Ue)
      (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})), e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1 := by
    let pt : ↥(Spec (CommRingCat.of (ResidueField T'))) := ⟨⊥, Ideal.isPrime_bot⟩
    obtain ⟨U', hU'aff, hmem, -⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.Scheme.isBasis_affineOpens (pullback f₀ sρ)))
        (show (Lk.one (𝟙 _)).1.base pt ∈ (⊤ : (pullback f₀ sρ).Opens) from trivial)
    let Ue : (pullback f₀ sρ).Opens := U'
    have hrange : Set.range (Lk.one (𝟙 _)).1.base ⊆ Set.range Ue.ι.base := by
      rintro _ ⟨y, rfl⟩
      have : y = pt := Subsingleton.elim _ _
      rw [this, Scheme.Opens.range_ι]
      exact hmem
    exact ⟨Ue, hU'aff, IsOpenImmersion.lift Ue.ι (Lk.one (𝟙 _)).1 hrange, IsOpenImmersion.lift_fac _ _ _⟩

  let sr : Spec (CommRingCat.of (ResidueField T')) ⟶ Spec (CommRingCat.of T') := Spec.map (CommRingCat.ofHom (residue T'))
  let bk := pullback.fst (pullback.fst f f ≫ f) sr
  let yk := pullback.snd (pullback.fst f f ≫ f) sr
  have hbk : IsPullback bk yk (pullback.fst f f ≫ f) sr := IsPullback.of_hasPullback _ _
  haveI : IsAffineHom sr := inferInstance
  haveI : IsAffineHom bk := MorphismProperty.pullback_fst _ _ inferInstance
  have hσ : ∀ (n : ℕ) (s : 𝒲.Idx n),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      letI := algebraOfHom yk ((𝒲.comap bk).inter s)
      ∃ σ : ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)) ≃+* Γ(pullback (pullback.fst f f ≫ f) sr, (𝒲.comap bk).inter s),
        (∀ x : Γ(pullback f f, 𝒲.inter s), σ ((1 : ResidueField T') ⊗ₜ[T'] x) =
          ((pullback (pullback.fst f f ≫ f) sr).presheaf.map (homOfLE (𝒲.comap_inter_le bk s)).op).hom ((bk.app (𝒲.inter s)).hom x)) ∧
        (∀ a : ResidueField T', σ (a ⊗ₜ[T'] (1 : Γ(pullback f f, 𝒲.inter s))) =
          algebraMap (ResidueField T') Γ(pullback (pullback.fst f f ≫ f) sr, (𝒲.comap bk).inter s) a) :=
    fun n s => AlgebraicGeometry.Scheme.OrderedAffineCover.exists_ringEquiv_tensor_sections_baseChange_inter
      (pullback.fst f f ≫ f) 𝒲 (ResidueField T') s
  choose σ hσ₁ hσ₂ using hσ

  have haK : IsPullback (i₀ ≫ g) fk f sr := by
    have := hi₀.paste_horiz hg
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ] at this

  obtain ⟨p₁, p₂, ek, iX, iY, hp₁, hp₁k, hp₂, hp₂k, hPk, hek, hekk, hiXc, hiX₁, hiX₂, hiXP, hiYc, hiY₁, hiY₂, hiYP⟩ :=
    AlgebraicGeometry.exists_isPullback_fibre_prod_and_slices_of_section (residue T') f e.1 e.2 (i₀ ≫ g) fk haK
  haveI := hiXc
  haveI := hiYc

  have hX := GoodReductionJacobian.AbelianSchemePropertyBundle.bijective_appTop_fibre_of_isPullback h₀ ρ fk i₀ hi₀
  haveI : IsProper fk := (h₀.of_isPullback hi₀).proper
  haveI : QuasiCompact fk := inferInstance
  haveI : IsSeparated fk := inferInstance

  obtain ⟨c, hO1, hO2, hO3X, hO3Y⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_pointDerivations_obstruction_cocycle_of_local_lifts_anyResidueField
      T' T π hπ hker hsmall f₀ L₀ hc₀ h₀ f hs hp g hg e he hI ρ hρ V ι hι hιI 𝒲 m hmf hmμ fk Lk i₀ hi₀ Ue hUe e₁ he₁
      bk yk hbk (fun {n} s => σ n s) (fun {n} s => hσ₁ n s) (fun {n} s => hσ₂ n s)
      p₁ p₂ hp₁ hp₁k hp₂ hp₂k hPk ek hek hekk iX hiX₁ hiX₂ hiXP iY hiY₁ hiY₂ hiYP

  have hbdry : ∀ (a : Γ(pullback f₀ sρ, Ue)) (ξ : Module.Dual (ResidueField T') V),
      ∃ b : (OModulePresheaf.unit (p₁ ≫ fk)).cochain (𝒲.comap bk) 0,
        (OModulePresheaf.unit (p₁ ≫ fk)).d (𝒲.comap bk) 0 b = c.1 a ξ :=
    fun a ξ => AlgebraicGeometry.OModulePresheaf.exists_d_eq_of_d_comap_slice_eq_of_bijective_algebraMap
      fk fk hX hX ek hekk ek hekk p₁ p₂ hPk iX hiX₁ hiX₂ iY hiY₁ hiY₂ (𝒲.comap bk) (c.1 a ξ) (hO2 a ξ) (hO3X a ξ) (hO3Y a ξ)

  obtain ⟨b, hb⟩ : letI := algebraOfHom fk Ue
      ∃ b : ↥(Algebra.PointDerivations (ResidueField T') Γ(pullback f₀ sρ, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (OModulePresheaf.unit (p₁ ≫ fk)).cochain (𝒲.comap bk) 0)),
        ∀ (a : Γ(pullback f₀ sρ, Ue)) (ξ : Module.Dual (ResidueField T') V),
          (OModulePresheaf.unit (p₁ ≫ fk)).d (𝒲.comap bk) 0 (b.1 a ξ) = c.1 a ξ := by
    letI := algebraOfHom fk Ue
    exact exists_pointDerivations_comp_eq _ ((OModulePresheaf.unit (p₁ ≫ fk)).d (𝒲.comap bk) 0) c hbdry

  obtain ⟨m', hm'f, hm'μ⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_mul_lift_of_pointDerivations_coboundary_anyResidueField
      T' T π hπ hker hsmall f₀ L₀ hc₀ h₀ f hs hp g hg e he hI ρ hρ V ι hι hιI 𝒲 m hmf hmμ fk Lk i₀ hi₀ Ue hUe e₁ he₁
      bk yk hbk (fun {n} s => σ n s) (fun {n} s => hσ₁ n s) (fun {n} s => hσ₂ n s)
      p₁ p₂ hp₁ hp₁k hp₂ hp₂k hPk c hO1 b hb

  exact GoodReductionJacobian.RelativeGroupLaw.exists_mul_lift_comp_eq_of_exists_mul_lift
    T' T π hπ hker f₀ L₀ f hs g hg e he m' hm'f hm'μ

end SmallExtensionMulLift

theorem solution
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f)
    (he : Spec.map (CommRingCat.ofHom π) ≫ e.1 = (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ g) :
    ∃ m : pullback f f ⟶ A, m ≫ f = pullback.fst f f ≫ f ∧
      pullback.lift e.1 e.1 rfl ≫ m = e.1 ∧
      pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
          (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition]) ≫ m =
        (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g := by
  exact SmallExtensionMulLift.main T' T π hπ hker hsmall f₀ L₀ hc₀ h₀ f hs hp g hg e he
end S_GoodReductionJacobian_RelativeGroupLaw_exists_mul_lift_of_smallExtension
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd
attribute [-simp] NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_mul_lift_of_smallExtension
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f)
    (he : Spec.map (CommRingCat.ofHom π) ≫ e.1 = (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ g) :
    ∃ m : pullback f f ⟶ A, m ≫ f = pullback.fst f f ≫ f ∧
      pullback.lift e.1 e.1 rfl ≫ m = e.1 ∧
      pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
          (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition]) ≫ m =
        (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mul_lift_of_smallExtension.solution
end
