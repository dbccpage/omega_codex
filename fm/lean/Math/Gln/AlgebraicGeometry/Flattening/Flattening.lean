import Gln.AlgebraicGeometry.Flattening.AlgebraDefs
import Gln.AlgebraicGeometry.Flattening.BlowupStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory

namespace Flatten

theorem mem_iff {S : Scheme.{u}} {I : S.IdealSheafData} {U : S.Opens}
    (h : (I.support : Set S) = (U : Set S)ᶜ) (V : S.affineOpens) {x : S} (hx : x ∈ V.1) :
    x ∈ U ↔ ∃ g ∈ I.ideal V, x ∈ S.basicOpen g := by
  have h1 : x ∈ I.support ↔ x ∉ U := by
    change x ∈ (I.support : Set S) ↔ _
    rw [h]; rfl
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff] at h1
  constructor
  · intro hU
    by_contra hn
    exact h1.1 (fun g hg hx => hn ⟨g, hg, hx⟩) hU
  · rintro ⟨g, hg, hx⟩
    by_contra hn
    exact h1.2 hn g hg hx

theorem res_zero {Y : Scheme.{u}} {N N' : Y.Opens} (hN : IsAffineOpen N) (e : N' ≤ N) {ι : Type u}
    (s : Set ι) (φ : ι → Γ(Y, N)) (h : ∀ y, y ∈ N' ↔ ∃ g ∈ s, y ∈ Y.basicOpen (φ g)) (x : Γ(Y, N)) :
    Y.presheaf.map (homOfLE e).op x = 0 ↔ ∀ g ∈ s, ∃ k : ℕ, φ g ^ k * x = 0 := by
  have le : ∀ g ∈ s, Y.basicOpen (φ g) ≤ N' := fun g hg y hy => (h y).2 ⟨g, hg, hy⟩
  have key : ∀ g (hg : g ∈ s), Y.presheaf.map (homOfLE (le g hg)).op
      (Y.presheaf.map (homOfLE e).op x) = 0 ↔ ∃ k : ℕ, φ g ^ k * x = 0 := by
    intro g hg
    have := hN.isLocalization_basicOpen (φ g)
    have e1 : Y.presheaf.map (homOfLE (le g hg)).op (Y.presheaf.map (homOfLE e).op x) =
        algebraMap Γ(Y, N) Γ(Y, Y.basicOpen (φ g)) x := by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    rw [e1, IsLocalization.map_eq_zero_iff (Submonoid.powers (φ g))]
    constructor
    · rintro ⟨⟨_, k, rfl⟩, hk⟩; exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩; exact ⟨⟨_, k, rfl⟩, hk⟩
  constructor
  · intro h0 g hg
    rw [← key g hg, h0, map_zero]
  · intro H
    refine Y.sheaf.eq_of_locally_eq' (fun g : s => Y.basicOpen (φ g.1)) N'
      (fun g => homOfLE (le g.1 g.2)) ?_ _ _ fun g => ?_
    · intro y hy
      obtain ⟨g, hg, hy⟩ := (h y).1 hy
      exact Opens.mem_iSup.2 ⟨⟨g, hg⟩, hy⟩
    · exact ((key g.1 g.2).2 (H g.1 g.2)).trans (map_zero _).symm

theorem appLE_good {S X : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) [Flat (f ∣_ U)]
    [LocallyOfFinitePresentation (f ∣_ U)] {V : S.Opens} {W : X.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (e : W ≤ f ⁻¹ᵁ V) (e' : W ≤ f ⁻¹ᵁ U) :
    (f.appLE V W e).hom.Flat ∧ (f.appLE V W e).hom.FinitePresentation := by
  have fac : Spec.map (f.appLE V W e) ≫ hV.fromSpec =
      hW.isoSpec.inv ≫ X.homOfLE e' ≫ (f ∣_ U) ≫ U.ι := by
    rw [IsAffineOpen.SpecMap_appLE_fromSpec f hV hW, morphismRestrict_ι, Scheme.homOfLE_ι_assoc,
      IsAffineOpen.isoSpec_inv_ι_assoc]
  have hm : MorphismProperty.monomorphisms _ hV.fromSpec := (inferInstance : Mono hV.fromSpec)
  have : MorphismProperty.HasOfPostcompProperty @Flat.{u} (MorphismProperty.monomorphisms _) :=
    MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
  have : MorphismProperty.HasOfPostcompProperty @LocallyOfFinitePresentation.{u}
      (MorphismProperty.monomorphisms _) :=
    MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
  constructor
  · refine (HasRingHomProperty.Spec_iff (P := @Flat)).1
      (MorphismProperty.of_postcomp @Flat _ _ hm ?_)
    rw [fac]; infer_instance
  · refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).1
      (MorphismProperty.of_postcomp @LocallyOfFinitePresentation _ _ hm ?_)
    rw [fac]; infer_instance

theorem alg (hA : RowAlg.{u}) {A B : CommRingCat.{u}} (φ : A ⟶ B) (hφ : φ.hom.FiniteType)
    (I : Ideal A) (hI : I.FG)
    (h : ∀ g ∈ I, ∃ (C : CommRingCat.{u}) (r : B ⟶ C),
      (letI := r.hom.toAlgebra; IsLocalization.Away (φ g) C) ∧ (φ ≫ r).hom.Flat ∧
        (φ ≫ r).hom.FinitePresentation) :
    ∃ J : Ideal A, J.FG ∧ (∃ k, I ^ k ≤ J) ∧ ∀ {E D : CommRingCat.{u}} (ψ : A ⟶ E) (α : B ⟶ D)
      (β : E ⟶ D), IsPushout φ ψ α β → Inv (J.map ψ.hom) → ∀ K : Ideal D,
      (∀ x, x ∈ K ↔ ∀ g ∈ I, ∃ k : ℕ, β (ψ g) ^ k * x = 0) →
      (β ≫ CommRingCat.ofHom (Ideal.Quotient.mk K)).hom.Flat ∧
        (β ≫ CommRingCat.ofHom (Ideal.Quotient.mk K)).hom.FinitePresentation := by
  let _ := φ.hom.toAlgebra
  have : Algebra.FiniteType A B := hφ
  obtain ⟨J, h1, -, h2, h3⟩ := hA A B I hI fun g hg => by
    obtain ⟨C, r, hl, hf, hp⟩ := h g hg
    let _ := r.hom.toAlgebra
    let _ := (φ ≫ r).hom.toAlgebra
    have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
    have : IsLocalization.Away (algebraMap A B g) C := hl
    have : Module.Flat A C := hf
    have : Algebra.FinitePresentation A C := hp
    let ε := (IsLocalization.algEquiv (Submonoid.powers (algebraMap A B g)) C
      (Localization.Away (algebraMap A B g))).restrictScalars A
    exact ⟨Module.Flat.of_linearEquiv ε.symm.toLinearEquiv, Algebra.FinitePresentation.equiv ε⟩
  refine ⟨J, h1, h2, fun {E D} ψ α β hp hJ K hK => ?_⟩
  let _ := ψ.hom.toAlgebra
  let _ := α.hom.toAlgebra
  let _ := β.hom.toAlgebra
  let _ := (ψ ≫ β).hom.toAlgebra
  have : IsScalarTower A E D := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' (congrArg (·.hom) hp.w.symm)
  have : Algebra.IsPushout A B E D := CommRingCat.isPushout_iff_isPushout.1 hp
  obtain ⟨h4, h5⟩ := h3 E D hJ K hK
  exact ⟨RingHom.flat_algebraMap_iff.2 h4, RingHom.finitePresentation_algebraMap.2 h5⟩

theorem spec_good {R T : CommRingCat.{u}} (φ : R ⟶ T) (h4 : φ.hom.Flat)
    (h5 : φ.hom.FinitePresentation) {Y : Scheme.{u}} (j : Spec R ⟶ Y) [IsOpenImmersion j] :
    Flat (Spec.map φ ≫ j) ∧ LocallyOfFinitePresentation (Spec.map φ ≫ j) := by
  have := (HasRingHomProperty.Spec_iff (P := @Flat)).2 h4
  have := (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 h5
  exact ⟨inferInstance, inferInstance⟩

theorem loc (hA : RowAlg.{u}) {S X : Scheme.{u}} (U : S.Opens) [QuasiCompact U.ι] (f : X ⟶ S)
    [LocallyOfFiniteType f] [Flat (f ∣_ U)] [LocallyOfFinitePresentation (f ∣_ U)]
    (I : S.IdealSheafData) (hI : FinType I) (hs : (I.support : Set S) = (U : Set S)ᶜ)
    (V : S.affineOpens) (W : X.affineOpens) (e : W.1 ≤ f ⁻¹ᵁ V.1) :
    ∃ J : Ideal Γ(S, V.1), J.FG ∧ (∃ k, I.ideal V ^ k ≤ J) ∧ ∀ (S' : Scheme.{u}) (b : S' ⟶ S)
      (V' : S'.affineOpens) (e' : V'.1 ≤ b ⁻¹ᵁ V.1), Inv (J.map (b.appLE V.1 V'.1 e').hom) →
      ∃ N : (pullback f b).affineOpens,
        N.1 = pullback.fst f b ⁻¹ᵁ W.1 ⊓ pullback.snd f b ⁻¹ᵁ V'.1 ∧
        Flat ((overPart f b U).ι.ker.subschemeCover.f N ≫ strictTransform f b U) ∧
        LocallyOfFinitePresentation
          ((overPart f b U).ι.ker.subschemeCover.f N ≫ strictTransform f b U) := by
  obtain ⟨J, h1, h2, h3⟩ := alg hA (f.appLE V.1 W.1 e)
    (HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance V W e) (I.ideal V) (hI V)
    fun g hg => by
      refine ⟨Γ(X, X.basicOpen (f.appLE V.1 W.1 e g)),
        X.presheaf.map (homOfLE (X.basicOpen_le _)).op, W.2.isLocalization_basicOpen _, ?_⟩
      rw [Scheme.Hom.appLE_map]
      refine appLE_good f U V.2 (W.2.basicOpen _) _ ?_
      rw [Scheme.basicOpen_appLE]
      intro x hx
      exact (mem_iff hs V (S.basicOpen_le g hx.2)).2 ⟨g, hg, hx.2⟩
  refine ⟨J, h1, h2, fun S' b V' e' hJ => ?_⟩
  have H := IsPullback.of_hasPullback f b
  have hN : IsAffineOpen (pullback.fst f b ⁻¹ᵁ W.1 ⊓ pullback.snd f b ⁻¹ᵁ V'.1) := by
    have : IsAffine W.1 := W.2
    have : IsAffine V.1 := V.2
    have : IsAffine V'.1 := V'.2
    exact IsAffine.of_isPullback (Scheme.Hom.isPullback_resLE H e' e rfl)
  have hp := (isIso_pushoutSection_iff H e' e rfl).1
    (isIso_pushoutSection_of_isAffineOpen H e' e rfl V.2 V'.2 W.2)
  have : QuasiCompact (overPart f b U).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict (pullback.snd f b ≫ b) U)
      ‹QuasiCompact U.ι›
  obtain ⟨h4, h5⟩ := h3 _ _ _ hp hJ ((overPart f b U).ι.ker.ideal ⟨_, hN⟩) fun x => by
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker, Scheme.Opens.ι_app]
    refine res_zero hN _ (I.ideal V : Set Γ(S, V.1)) _ (fun y => ?_) x
    simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      Scheme.basicOpen_appLE]
    constructor
    · rintro ⟨hU, hy⟩
      obtain ⟨g, hg, hb⟩ := (mem_iff hs V (e' hy.2)).1 hU
      exact ⟨g, hg, hy, hy.2, hb⟩
    · rintro ⟨g, hg, hy, -, hb⟩
      exact ⟨(mem_iff hs V (e' hy.2)).2 ⟨g, hg, hb⟩, hy⟩
  have fac : (overPart f b U).ι.ker.subschemeCover.f ⟨_, hN⟩ ≫ strictTransform f b U =
      Spec.map ((pullback.snd f b).appLE V'.1 _ inf_le_right ≫ CommRingCat.ofHom
        (Ideal.Quotient.mk ((overPart f b U).ι.ker.ideal ⟨_, hN⟩))) ≫ V'.2.fromSpec := by
    rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec _ V'.2 hN,
      ← Category.assoc]
    have e1 := (overPart f b U).ι.ker.subschemeCover_map_subschemeι ⟨_, hN⟩
    rw [Scheme.IdealSheafData.glueDataObjι_ι] at e1
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd f b) e1)
  refine ⟨⟨_, hN⟩, rfl, ?_⟩
  rw [fac]
  exact @spec_good _ _ _ h4 h5 _ _ (IsAffineOpen.isOpenImmersion_fromSpec V'.2)

end Flatten

open Flatten in
theorem rowFlatten (hA : RowAlg.{u}) (hCe : RowCentre.{u}) (hCo : RowComap.{u})
    (hCa : CartierLocalCriterion.{u}) : RowFlatten.{u} := by
  intro S X _ _ U f _ _ hU hf hp
  classical
  obtain ⟨⟨I, hI, hs⟩, hK⟩ := hCe S U hU
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have ex : ∀ x : X, ∃ (V : S.affineOpens) (W : X.affineOpens), x ∈ W.1 ∧ W.1 ≤ f ⁻¹ᵁ V.1 := by
    intro x
    obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
    obtain ⟨_, ⟨W, hW, rfl⟩, hx', hle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (f ⁻¹ᵁ V).1 from hx) (f ⁻¹ᵁ V).2
    exact ⟨⟨V, hV⟩, ⟨W, hW⟩, hx', hle⟩
  choose V W hxW e using ex
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ((W x).1 : Set X))
    (fun x => (W x).1.2) fun x _ => Set.mem_iUnion.2 ⟨x, hxW x⟩
  choose J hJ1 hJ2 hJ3 using fun x => loc hA U f I hI hs (V x) (W x) (e x)
  choose K hK1 hK2 hK3 using fun x => hK I hs (V x) (J x) (hJ1 x) (hJ2 x)
  have hmul : ∀ A B : S.IdealSheafData, FinType A → FinType B → FinType (A * B) :=
    fun A B hA hB V => by rw [Scheme.IdealSheafData.ideal_mul]; exact (hA V).mul (hB V)
  obtain ⟨hP1, hP2⟩ : FinType (∏ x ∈ T, K x) ∧ ((∏ x ∈ T, K x).support : Set S) ⊆ (U : Set S)ᶜ := by
    refine Finset.prod_induction K (fun A => FinType A ∧ (A.support : Set S) ⊆ (U : Set S)ᶜ)
      (fun A B hA hB => ⟨hmul A B hA.1 hB.1, ?_⟩) ⟨fun V => ?_, ?_⟩ fun x _ => ⟨hK1 x, hK3 x⟩
    · rw [Scheme.IdealSheafData.support_mul]; exact Set.union_subset hA.2 hB.2
    · exact Ideal.fg_top _
    · rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
      exact Set.empty_subset _
  refine ⟨I * ∏ x ∈ T, K x, hmul _ _ hI hP1, ?_, fun S' b hb => ?_⟩
  · rw [Scheme.IdealSheafData.support_mul, Closeds.coe_sup, hs]
    exact Set.union_eq_left.2 hP2
  have ex : ∀ z : (overPart f b U).ι.image, ∃ N : (pullback f b).affineOpens,
      (overPart f b U).ι.imageι z ∈ N.1 ∧
      Flat ((overPart f b U).ι.ker.subschemeCover.f N ≫ strictTransform f b U) ∧
      LocallyOfFinitePresentation
        ((overPart f b U).ι.ker.subschemeCover.f N ≫ strictTransform f b U) := by
    intro z
    generalize (overPart f b U).ι.imageι z = y
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ (pullback.fst f b y)))
    have h1 : pullback.snd f b y ∈ b ⁻¹ᵁ (V x).1 := by
      change (pullback.snd f b ≫ b) y ∈ (V x).1
      rw [← pullback.condition]
      exact e x hy
    obtain ⟨V', hy', e', c, hc, hc'⟩ := (hCa _ _).1 hb _ _ h1
    rw [hCo _ _ _ _ (V x) V' e', ← Finset.mul_prod_erase T K hx, mul_left_comm,
      Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hK2, Ideal.map_mul] at hc'
    obtain ⟨N, hN, h2⟩ := hJ3 x S' b V' e' ⟨_, c, hc, hc'⟩
    exact ⟨N, hN ▸ ⟨hy, hy'⟩, h2⟩
  choose N hN h1 h2 using ex
  let 𝒰 : (overPart f b U).ι.image.OpenCover := Scheme.Cover.mkOfCovers _ _
    (fun z => (overPart f b U).ι.ker.subschemeCover.f (N z)) (fun z => ⟨z, by
      have h3 : z ∈ (overPart f b U).ι.ker.subschemeι ⁻¹ᵁ (N z).1 := hN z
      rw [← Scheme.IdealSheafData.opensRange_subschemeCover_map] at h3
      exact h3⟩) fun z => (overPart f b U).ι.ker.subschemeCover.map_prop (N z)
  have : IsZariskiLocalAtSource @Flat.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  exact ⟨IsZariskiLocalAtSource.of_openCover 𝒰 h1, IsZariskiLocalAtSource.of_openCover 𝒰 h2⟩

end FlatteningTheory
