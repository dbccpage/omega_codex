import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.OfIntegralExtension
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ClopenCover
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleLocal
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.StrictLocalization
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.IntegralSchemeVanishing
section
open CategoryTheory Limits DerivedCategory
noncomputable section
namespace EtaleCohomologyTheory
theorem nat_isIso4j {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (α : F ⟶ G) {X Y : C} (e : X ≅ Y)
    [IsIso (α.app X)] : IsIso (α.app Y) := by
  have : α.app Y = F.map e.inv ≫ α.app X ≫ G.map e.hom := by
    rw [← α.naturality, ← Category.assoc, ← F.map_comp]; simp
  rw [this]; infer_instance
section dadj
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F : B ⥤ A} {G : A ⥤ B} (adj : F ⊣ G) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
theorem derivedAdj_unit_app_Q_obj (X : CochainComplex B ℤ) :
    (dAdj adj).unit.app (Q.obj X) = Q.map ((complexAdjunction adj (ComplexShape.up ℤ)).unit.app X) ≫
      G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex _).obj X) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app X) := by
  let : CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (G.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact Adjunction.localization_unit_app (complexAdjunction adj (ComplexShape.up ℤ)) Q (HomologicalComplex.quasiIso B _) Q
    (HomologicalComplex.quasiIso A _) _ _ X
theorem dAdj_unit_isIso4j (h : ∀ b, IsIso (adj.unit.app b)) (K : DerivedCategory B) :
    IsIso ((dAdj adj).unit.app K) := by
  have key : ∀ X : CochainComplex B ℤ, IsIso ((dAdj adj).unit.app (Q.obj X)) := fun X => by
    have : IsIso ((complexAdjunction adj (ComplexShape.up ℤ)).unit.app X) := by
      have : ∀ i, IsIso (((complexAdjunction adj (ComplexShape.up ℤ)).unit.app X).f i) := fun i => h (X.X i)
      exact HomologicalComplex.Hom.isIso_of_components _
    rw [derivedAdj_unit_app_Q_obj]; infer_instance
  have := key (Q.objPreimage K)
  exact nat_isIso4j _ (Q.objObjPreimageIso K)
theorem dAdj_counit_isIso4j (h : ∀ a, IsIso (adj.counit.app a)) (K : DerivedCategory A) :
    IsIso ((dAdj adj).counit.app K) := by
  have key : ∀ X : CochainComplex A ℤ, IsIso ((dAdj adj).counit.app (Q.obj X)) := fun X => by
    have : IsIso ((complexAdjunction adj (ComplexShape.up ℤ)).counit.app X) := by
      have : ∀ i, IsIso (((complexAdjunction adj (ComplexShape.up ℤ)).counit.app X).f i) := fun i => h (X.X i)
      exact HomologicalComplex.Hom.isIso_of_components _
    rw [dAdj_counit_app]; infer_instance
  have := key (Q.objPreimage K)
  exact nat_isIso4j _ (Q.objObjPreimageIso K)
end dadj
section univ
variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
theorem univ_of_unit4j {L : C} {K : D} (φ : F.obj L ⟶ K) [IsIso φ] [IsIso (adj.unit.app L)] : Univ F φ := by
  intro M
  have hb : Function.Bijective fun b : M ⟶ L => F.map b := by
    have e : (fun b : M ⟶ L => F.map b) = (adj.homEquiv M (F.obj L)).symm ∘ (fun b : M ⟶ L => b ≫ adj.unit.app L) := by
      funext b
      simp only [Function.comp_apply]
      apply (adj.homEquiv M (F.obj L)).injective
      rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, adj.unit_naturality]
    rw [e]
    refine (Equiv.bijective _).comp ⟨fun a b hab => (cancel_mono _).1 hab, fun y => ⟨y ≫ inv (adj.unit.app L), by simp⟩⟩
  exact Function.Bijective.comp (g := fun y : F.obj M ⟶ F.obj L => y ≫ φ)
    ⟨fun a b hab => (cancel_mono φ).1 hab, fun y => ⟨y ≫ inv φ, by simp⟩⟩ hb
theorem map_homEquiv_comp_counit {L : C} {K : D} (φ : F.obj L ⟶ K) : F.map (adj.homEquiv L K φ) ≫ adj.counit.app K = φ :=
  (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
theorem univ_isIso_adj {L : C} {K : D} {φ : F.obj L ⟶ K} (h : Univ F φ) : IsIso (adj.homEquiv L K φ) := by
  obtain ⟨b, hb⟩ := (h (G.obj K)).2 (adj.counit.app K)
  dsimp only at hb
  refine ⟨b, ?_, ?_⟩
  · apply (h L).1
    dsimp only
    rw [F.map_comp, Category.assoc, hb, map_homEquiv_comp_counit, F.map_id, Category.id_comp]
  · apply (adj.homEquiv (G.obj K) K).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    rw [F.map_comp, Category.assoc]
    rw [map_homEquiv_comp_counit, hb, F.map_id, Category.id_comp]
theorem isIso_of_univ4j {L : C} {K : D} {φ : F.obj L ⟶ K} (h : Univ F φ) [IsIso (adj.counit.app K)] : IsIso φ := by
  have := univ_isIso_adj adj h
  rw [← map_homEquiv_comp_counit adj φ]; infer_instance
end univ
section zero
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
theorem isZero_mapDerivedCategory_obj (h : ∀ b, IsZero (F.obj b)) (K : DerivedCategory B) : IsZero (F.mapDerivedCategory.obj K) := by
  have e := Q.objObjPreimageIso K
  refine IsZero.of_iso ?_ (F.mapDerivedCategory.mapIso e.symm)
  refine IsZero.of_iso (Y := Q.obj ((F.mapHomologicalComplex _).obj (Q.objPreimage K))) ?_
    (F.mapDerivedCategoryFactors.app _)
  refine Q.map_isZero ?_
  rw [IsZero.iff_id_eq_zero]
  ext i
  exact (h _).eq_of_src _ _
end zero
section add
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [HasFiniteBiproducts C]
  (G : C ⥤ D) [G.Additive] {ι : Type} [Fintype ι] (A : ι → C) (i : ι)
theorem isIso_map_ι4j (h : ∀ j, j ≠ i → IsZero (G.obj (A j))) : IsIso (G.map (biproduct.ι A i)) := by
  refine ⟨G.map (biproduct.π A i), ?_, ?_⟩
  · rw [← G.map_comp, biproduct.ι_π_self, G.map_id]
  · have t := congrArg G.map (biproduct.total (f := A))
    rw [G.map_sum, Finset.sum_eq_single i] at t
    · rw [← G.map_comp, t, G.map_id]
    · intro j _ hj
      have e : G.map (biproduct.π A j) = 0 := (h j hj).eq_of_tgt _ _
      rw [G.map_comp, e, zero_comp]
    · simp
end add
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y : SmallScheme₂}
theorem sh_fibre4j {Ω B : Type} [Field Ω] [IsAlgClosed Ω] [CommRing B] (φ : Ω →+* B) (hφ : φ.IsIntegral)
    [IsLocalRing B] : ∃ r : IsLocalRing.ResidueField B →+* Ω, SH B ∧ (r.comp (IsLocalRing.residue B)).comp φ = RingHom.id Ω := by
  let _ : Algebra Ω B := φ.toAlgebra
  have : Algebra.IsIntegral Ω B := ⟨hφ⟩
  have hH : HenselianLocalRing B := HenselianLocalRing.of_isIntegral_of_isLocalRing (R := Ω)
  let ρ : Ω →+* IsLocalRing.ResidueField B := (IsLocalRing.residue B).comp φ
  let _ : Algebra Ω (IsLocalRing.ResidueField B) := ρ.toAlgebra
  have : Algebra.IsIntegral Ω (IsLocalRing.ResidueField B) := ⟨fun y => by
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨q, hm, hq⟩ := hφ b
    refine ⟨q, hm, ?_⟩
    have := congrArg (IsLocalRing.residue B) hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this⟩
  have hs : Function.Bijective ρ := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := RingEquiv.ofBijective ρ hs
  refine ⟨e.symm.toRingHom, ?_, ?_⟩
  · have : IsAlgClosed (IsLocalRing.ResidueField B) := IsAlgClosed.of_ringEquiv _ _ e
    exact { hH with sep := inferInstance }
  · ext a
    exact e.symm_apply_apply a
theorem exists_isPullback_local_residue_section {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f]
    [Surjective f] (x : Sp Ω ⟶ Y) :
    ∃ (B : Type) (_ : CommRing B) (_ : SH B) (r : IsLocalRing.ResidueField B →+* Ω) (φ : Ω →+* B) (g' : Sp B ⟶ X),
      IsPullback g' (specMapOfRingHom₂ φ) f x ∧ specMapOfRingHom₂ (r.comp (IsLocalRing.residue B)) ≫ specMapOfRingHom₂ φ = 𝟙 _ := by
  let P : SmallScheme₂ := pullback f x
  let p : P ⟶ Sp Ω := pullback.snd f x
  have : IsIntegralHom p := inferInstance
  have : UniversallyInjective p := MorphismProperty.of_isPullback (P := @UniversallyInjective) (IsPullback.of_hasPullback f x) ‹_›
  have : Surjective p := MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback f x) ‹_›
  have : IsAffine P := isAffine_of_isAffineHom p
  let B : Type := Γ(P, ⊤)
  let e : P ≅ Sp B := P.isoSpec
  let ψ : CommRingCat.of Ω ⟶ CommRingCat.of B := Spec.preimage (e.inv ≫ p)
  have hψ : specMapOfRingHom₂ ψ.hom = e.inv ≫ p := Spec.map_preimage _
  have : IsIntegralHom (specMapOfRingHom₂ ψ.hom) := hψ ▸ inferInstance
  have : UniversallyInjective (specMapOfRingHom₂ ψ.hom) :=
    hψ ▸ MorphismProperty.comp_mem (W := @UniversallyInjective) e.inv p inferInstance ‹_›
  have : Surjective (specMapOfRingHom₂ ψ.hom) := hψ ▸ inferInstance
  have hint : ψ.hom.IsIntegral := IsIntegralHom.SpecMap_iff.1 ‹_›
  have hsub : Subsingleton (Sp B) := (specMapOfRingHom₂ ψ.hom).injective.subsingleton
  obtain ⟨y, -⟩ := (specMapOfRingHom₂ ψ.hom).surjective (IsLocalRing.closedPoint Ω)
  have : Nontrivial B := (y : PrimeSpectrum B).nontrivial
  have hloc : IsLocalRing B := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal B
    refine IsLocalRing.of_unique_max_ideal ⟨m, hm, fun I hI => ?_⟩
    exact congrArg PrimeSpectrum.asIdeal (hsub.elim (⟨I, hI.isPrime⟩ : PrimeSpectrum B) ⟨m, hm.isPrime⟩)
  obtain ⟨r, hSH, hr⟩ := sh_fibre4j ψ.hom hint
  refine ⟨B, inferInstance, hSH, r, ψ.hom, e.inv ≫ pullback.fst f x, ?_, ?_⟩
  · have s : IsPullback e.inv (specMapOfRingHom₂ ψ.hom) p (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simpa using hψ.symm⟩
    simpa using s.paste_horiz (IsPullback.of_hasPullback f x)
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]
    simp
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y : SmallScheme₂}
theorem existsUnique_retraction_comap_closedPoint {Ω A : Type} [Field Ω] [IsAlgClosed Ω] [CommRing A] (ψ : Ω →+* A) (hψ : ψ.IsIntegral)
    (p : PrimeSpectrum A) : ∃! ρ : A →+* Ω, ρ.comp ψ = RingHom.id Ω ∧
      PrimeSpectrum.comap ρ (IsLocalRing.closedPoint Ω) = p := by
  have hk : ∀ ρ : A →+* Ω, PrimeSpectrum.comap ρ (IsLocalRing.closedPoint Ω) = p ↔ RingHom.ker ρ = p.asIdeal := by
    intro ρ
    rw [PrimeSpectrum.ext_iff]
    show Ideal.comap ρ (IsLocalRing.maximalIdeal Ω) = _ ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot]
    rfl
  simp only [hk]
  have := p.2
  let τ : Ω →+* A ⧸ p.asIdeal := (Ideal.Quotient.mk p.asIdeal).comp ψ
  let _ : Algebra Ω (A ⧸ p.asIdeal) := τ.toAlgebra
  have : Algebra.IsIntegral Ω (A ⧸ p.asIdeal) := ⟨fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨q, hm, hq⟩ := hψ a
    refine ⟨q, hm, ?_⟩
    have := congrArg (Ideal.Quotient.mk p.asIdeal) hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this⟩
  have hb : Function.Bijective τ := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := RingEquiv.ofBijective τ hb
  let ρ₀ : A →+* Ω := (e.symm : _ →+* _).comp (Ideal.Quotient.mk p.asIdeal)
  have c1 : ρ₀.comp ψ = RingHom.id Ω := by
    ext a
    exact e.symm_apply_apply a
  have c2 : RingHom.ker ρ₀ = p.asIdeal := by
    ext a
    simp only [ρ₀, RingHom.mem_ker, RingHom.comp_apply, RingHom.coe_coe]
    rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨ρ₀, ⟨c1, c2⟩, ?_⟩
  · rintro ρ ⟨h1, h2⟩
    ext a
    have hz : ∀ ρ' : A →+* Ω, ρ'.comp ψ = RingHom.id Ω → RingHom.ker ρ' = p.asIdeal → ∀ ρ'' : A →+* Ω,
        ρ''.comp ψ = RingHom.id Ω → RingHom.ker ρ'' = p.asIdeal → ρ' a = ρ'' a := by
      intro r1 e1 k1 r2 e2 k2
      have m : a - ψ (r1 a) ∈ RingHom.ker r1 := by
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        exact (congr($e1 (r1 a))).symm
      rw [k1, ← k2, RingHom.mem_ker, map_sub, sub_eq_zero] at m
      rw [m]
      exact (congr($e2 (r1 a))).symm
    exact hz ρ h1 h2 ρ₀ c1 c2
theorem finite_discrete_existsUnique_section {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : X ⟶ Sp Ω) [IsFinite f] :
    Finite X ∧ DiscreteTopology X ∧ ∀ q : X, ∃! x : {x : Sp Ω ⟶ X // x ≫ f = 𝟙 _}, x.1 (IsLocalRing.closedPoint Ω) = q := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let A : Type := Γ(X, ⊤)
  let e : X ≅ Sp A := X.isoSpec
  let ψ : CommRingCat.of Ω ⟶ CommRingCat.of A := Spec.preimage (e.inv ≫ f)
  have hψ : specMapOfRingHom₂ ψ.hom = e.inv ≫ f := Spec.map_preimage _
  have : IsFinite (specMapOfRingHom₂ ψ.hom) := hψ ▸ inferInstance
  have hfin : ψ.hom.Finite := (IsFinite.SpecMap_iff _).1 ‹_›
  let _ : Algebra Ω A := ψ.hom.toAlgebra
  have : Module.Finite Ω A := hfin
  have : IsArtinianRing A := IsArtinianRing.of_finite Ω A
  have hd : DiscreteTopology (Sp A) := inferInstanceAs (DiscreteTopology (PrimeSpectrum A))
  have hf : Finite (Sp A) := inferInstanceAs (Finite (PrimeSpectrum A))
  refine ⟨Finite.of_injective e.hom e.hom.homeomorph.injective, e.hom.homeomorph.isEmbedding.discreteTopology, fun q => ?_⟩
  have hint : ψ.hom.IsIntegral := hfin.to_isIntegral
  obtain ⟨ρ, ⟨h1, h2⟩, hu⟩ := existsUnique_retraction_comap_closedPoint ψ.hom hint (e.hom q)
  have hs : ∀ r : A →+* Ω, r.comp ψ.hom = RingHom.id Ω → specMapOfRingHom₂ r ≫ specMapOfRingHom₂ ψ.hom = 𝟙 _ := fun r h => by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
    simp
  refine ⟨⟨specMapOfRingHom₂ ρ ≫ e.inv, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, ← hψ]; exact hs ρ h1
  · show e.inv (specMapOfRingHom₂ ρ (IsLocalRing.closedPoint Ω)) = q
    have : specMapOfRingHom₂ ρ (IsLocalRing.closedPoint Ω) = e.hom q := h2
    rw [this, ← Scheme.Hom.comp_apply]
    simp
  · rintro ⟨x, hx⟩ h3
    dsimp only at h3
    let r : CommRingCat.of A ⟶ CommRingCat.of Ω := Spec.preimage (x ≫ e.hom)
    have hr : specMapOfRingHom₂ r.hom = x ≫ e.hom := Spec.map_preimage _
    have c1 : r.hom.comp ψ.hom = RingHom.id Ω := by
      have e0 : Spec.map (ψ ≫ r) = Spec.map (𝟙 _) := by
        rw [Spec.map_comp, Spec.map_id]
        show Spec.map (Spec.preimage (x ≫ e.hom)) ≫ Spec.map (Spec.preimage (e.inv ≫ f)) = _
        rw [Spec.map_preimage, Spec.map_preimage, Category.assoc, e.hom_inv_id_assoc, hx]
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective e0)
    have c2 : PrimeSpectrum.comap r.hom (IsLocalRing.closedPoint Ω) = e.hom q := by
      have : specMapOfRingHom₂ r.hom (IsLocalRing.closedPoint Ω) = e.hom q := by
        rw [hr]
        refine (Scheme.Hom.comp_apply x e.hom _).trans ?_
        rw [h3]
      exact this
    have := hu r.hom ⟨c1, c2⟩
    apply Subtype.ext
    dsimp only
    rw [← cancel_mono e.hom, ← hr, this, Category.assoc, e.inv_hom_id, Category.comp_id]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TensorProduct
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem acycMap_of_isIso (e : X ⟶ Y) [IsIso e] : AcycMap Λ e := fun K _ =>
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cart_isCartesianOfDegree e K)).acyc

theorem am_comp4i {g : X ⟶ Y} {h : Y ⟶ Z} (hg : AcycMap Λ g) (hh : AcycMap Λ h) : AcycMap Λ (g ≫ h) := by
  intro K hK
  rw [← DerivedArrowOver.tr_comp_cart_eq_cart K g h (g ≫ h) rfl]
  exact (hg.acyc (DerivedArrowOver.tr_isCartesianOfDegree K g h (g ≫ h) rfl) ((DerivedArrowOver.cart_isCartesianOfDegree h K).bdd hK)).comp (hh K hK) rfl (by omega)

theorem am_cancel4i {g : X ⟶ Y} {h : Y ⟶ Z} (hg : AcycMap Λ g) (hgh : AcycMap Λ (g ≫ h)) : AcycMap Λ h := by
  intro K hK
  have := hgh K hK
  rw [← DerivedArrowOver.tr_comp_cart_eq_cart K g h (g ≫ h) rfl] at this
  exact DerivedArrowOver.Acyc.of_comp_left rfl (by omega) this (hg.acyc (DerivedArrowOver.tr_isCartesianOfDegree K g h _ rfl) ((DerivedArrowOver.cart_isCartesianOfDegree h K).bdd hK))

section loc
variable {A B : Type} [CommRing A] [SH A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra A Ω] (hΩ : ∀ a ∈ maximalIdeal A, algebraMap A Ω a = 0)
include hΩ

theorem acycMap_includeRight_of_isLocalRing [IsLocalRing B] [Nontrivial (Ω ⊗[A] B)] :
    AcycMap Λ (specMapOfRingHom₂ (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B).toRingHom) := by
  haveI := tens_local4i (B := B) hΩ
  haveI := tensorProduct_strictlyHenselian (B := B) hΩ
  haveI := tens_localHom4i (B := B) hΩ
  haveI : IsSepClosed (ResidueField (Ω ⊗[A] B)) := SH.sep
  haveI : SH B := sh_of_integral4i (A := A)
  have h1 : AcycMap Λ (specMapOfRingHom₂ ((RingHom.id (ResidueField (Ω ⊗[A] B))).comp (residue (Ω ⊗[A] B)))) :=
    acycMap_sh _ (RingHom.id _)
  have h2 := acycMap_sh (Λ := Λ) B (ResidueField.map (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B).toRingHom)
  refine am_cancel4i h1 ?_
  have : specMapOfRingHom₂ ((RingHom.id _).comp (residue (Ω ⊗[A] B))) ≫ specMapOfRingHom₂ (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B).toRingHom =
      specMapOfRingHom₂ ((ResidueField.map (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B).toRingHom).comp (residue B)) := by
    rw [specMapOfRingHom₂, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp]; congr 1
  rw [this]; exact h2

theorem acycMap_includeRight : AcycMap Λ (specMapOfRingHom₂ (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B).toRingHom) := by
  intro K hK
  set j := specMapOfRingHom₂ (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B).toRingHom with hj
  haveI : IsQuasiCompactSeparated (Sp B) := ⟨inferInstance, inferInstance⟩
  haveI : IsQuasiCompactSeparated (Sp (Ω ⊗[A] B)) := ⟨inferInstance, inferInstance⟩
  refine acyc_of_components (R := B) (𝟙 _) (DerivedArrowOver.cartesianArrow j K) ((DerivedArrowOver.cart_isCartesianOfDegree j K).bdd hK) hK ?_
  intro 𝔭 A₁ A₁' i i' fa z sq hpb φ' hφ'
  have hc : φ'.IsCartesianOfDegree := by
    have : (φ'.comp (DerivedArrowOver.cartesianArrow i K) (i' ≫ j) 0 sq.w.symm).IsCartesianOfDegree := by
      rw [hφ']; exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (by omega)
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ this (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine AcycMap.acyc ?_ hc ((DerivedArrowOver.cart_isCartesianOfDegree i K).bdd hK)
  let B₁ := Localization (idemCompl 𝔭)
  haveI : IsLocalRing B₁ := idemCompl_local4i 𝔭 (A := A)
  haveI : Algebra.IsIntegral A B₁ := idemCompl_integral4i 𝔭
  haveI : IsIso z := hpb.flip.isIso_fst_of_isIso
  have hQ := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A Ω B)
  have hQ₁ := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A Ω B₁)
  have norms_le_uniformBound := sq.paste_horiz hQ
  have hi : i = z ≫ specMapOfRingHom₂ (algebraMap B B₁) := by simpa using hpb.w
  have hg : specMapOfRingHom₂ (algebraMap B B₁) ≫ specMapOfRingHom₂ (algebraMap A B) = specMapOfRingHom₂ (algebraMap A B₁) := by
    rw [specMapOfRingHom₂, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp, IsScalarTower.algebraMap_eq A B B₁]; rfl
  have hw : i ≫ specMapOfRingHom₂ (algebraMap A B) = z ≫ specMapOfRingHom₂ (algebraMap A B₁) := by rw [hi, Category.assoc, hg]
  haveI : Nontrivial (Ω ⊗[A] B₁) := by
    haveI := isLocalHom_of_integral4i (A := A) (B := B₁)
    haveI := isLocalHom_of_kill4i hΩ
    obtain ⟨p, -, -⟩ := Scheme.exists_preimage_of_isPullback hQ₁ (closedPoint Ω) (closedPoint B₁) (by
      show PrimeSpectrum.comap _ _ = PrimeSpectrum.comap _ _
      rw [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, IsLocalRing.comap_closedPoint,
        IsLocalRing.comap_closedPoint])
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨p⟩
  let e : A₁' ⟶ Sp (Ω ⊗[A] B₁) := hQ₁.lift (i' ≫ Spec.map _) (fa ≫ z) (by
    rw [Category.assoc, Category.assoc, ← hw]; exact norms_le_uniformBound.w)
  let e' : Sp (Ω ⊗[A] B₁) ⟶ A₁' := norms_le_uniformBound.lift (Spec.map _) (Spec.map _ ≫ inv z) (by
    rw [hw, Category.assoc, IsIso.inv_hom_id_assoc]; exact hQ₁.w)
  have he : e ≫ specMapOfRingHom₂ (Algebra.TensorProduct.includeRight : B₁ →ₐ[A] Ω ⊗[A] B₁).toRingHom = fa ≫ z := hQ₁.lift_snd _ _ _
  haveI : IsIso e := ⟨⟨e', norms_le_uniformBound.hom_ext (by simp [e, e']) (by simp [e, e']; try (rw [← Category.assoc, he]; simp)),
    hQ₁.hom_ext (by simp [e, e']) (by simp [e, e'])⟩⟩
  have hfa : fa = e ≫ specMapOfRingHom₂ (Algebra.TensorProduct.includeRight : B₁ →ₐ[A] Ω ⊗[A] B₁).toRingHom ≫ inv z := by
    rw [← Category.assoc, he, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hfa]
  exact am_comp4i (acycMap_of_isIso e) (am_comp4i (acycMap_includeRight_of_isLocalRing hΩ) (acycMap_of_isIso _))

end loc

theorem exists_spec_model4i {A : Type} [CommRing A] {X' : SmallScheme₂} (p' : X' ⟶ Sp A) [IsAffine X'] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (e : X' ≅ Sp B), p' = e.hom ≫ specMapOfRingHom₂ (algebraMap A B) := by
  refine ⟨Γ(X', ⊤), inferInstance, ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p'.appTop).hom.toAlgebra,
    X'.isoSpec, ?_⟩
  have h := Scheme.isoSpec_hom_naturality p'
  rw [Scheme.isoSpec_Spec_hom] at h
  symm
  rw [specMapOfRingHom₂, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc]
  erw [h]
  rw [Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

theorem acycMap_special_geometric_fibre {A : Type} [CommRing A] [SH A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (r : ResidueField A →+* Ω) {X' XΩ : SmallScheme₂} (p' : X' ⟶ Sp A) [IsIntegralHom p'] {k' : XΩ ⟶ X'}
    {q : XΩ ⟶ Sp Ω} (sq : IsPullback k' q p' (specMapOfRingHom₂ (r.comp (residue A)))) : AcycMap Λ k' := by
  haveI : IsAffine X' := isAffine_of_isAffineHom p'
  obtain ⟨B, _, _, e, he⟩ := exists_spec_model4i p'
  letI : Algebra A Ω := (r.comp (residue A)).toAlgebra
  have hΩ : ∀ a ∈ maximalIdeal A, algebraMap A Ω a = 0 := fun a ha => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff a).2 ha, map_zero]
  have hs : specMapOfRingHom₂ (algebraMap A B) = e.inv ≫ p' := by rw [he, Iso.inv_hom_id_assoc]
  have hI : IsIntegralHom (specMapOfRingHom₂ (algebraMap A B)) := hs ▸ inferInstance
  haveI : Algebra.IsIntegral A B := ⟨fun x => (IsIntegralHom.SpecMap_iff.1 hI) x⟩
  have hQ := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A Ω B)
  have hw1 : k' ≫ p' = q ≫ specMapOfRingHom₂ (r.comp (residue A)) := sq.w
  let f1 : XΩ ⟶ Sp (Ω ⊗[A] B) := hQ.lift q (k' ≫ e.hom) (by
    rw [Category.assoc]; erw [← he]; exact hw1.symm)
  let f2 : Sp (Ω ⊗[A] B) ⟶ XΩ := sq.lift (Spec.map _ ≫ e.inv) (Spec.map _) (by
    rw [Category.assoc, ← hs]; exact hQ.w.symm)
  have h1 : f1 ≫ Spec.map _ = k' ≫ e.hom := hQ.lift_snd _ _ _
  have h1' : f1 ≫ Spec.map _ = q := hQ.lift_fst _ _ _
  have h2 : f2 ≫ k' = Spec.map _ ≫ e.inv := sq.lift_fst _ _ _
  have h2' : f2 ≫ q = Spec.map _ := sq.lift_snd _ _ _
  haveI : IsIso f1 := ⟨⟨f2, sq.hom_ext (by rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc,
      e.hom_inv_id, Category.comp_id, Category.id_comp]) (by rw [Category.assoc, h2', h1', Category.id_comp]),
    hQ.hom_ext (by rw [Category.assoc, h1', h2', Category.id_comp]) (by rw [Category.assoc, h1, ← Category.assoc, h2,
      Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp])⟩⟩
  have hk : k' = f1 ≫ specMapOfRingHom₂ (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B).toRingHom ≫ e.inv := by
    rw [← Category.assoc, h1, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [hk]
  exact am_comp4i (acycMap_of_isIso f1) (am_comp4i (acycMap_includeRight hΩ) (acycMap_of_isIso e.inv))

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem IsBC.isBC_congr_base₂ {X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g₁ g₂ : S' ⟶ S} (hg : g₁ = g₂)
    {n : ℤ} {K : D Λ X} {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'} {φ' : DerivedArrowOver p' n K' L'} {φ : DerivedArrowOver p n K L}
    {ψ : DerivedArrowOver g' 0 K' K} {χ : DerivedArrowOver g₁ 0 L' L} (H : IsBC φ' φ ψ χ) : ∃ χ' : DerivedArrowOver g₂ 0 L' L, IsBC φ' φ ψ χ' := by
  subst hg; exact ⟨χ, H⟩

theorem IsBC.exists_isBC_congr {X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g₁ g₂ : X' ⟶ X} {g : S' ⟶ S} (hg : g₁ = g₂)
    {n : ℤ} {K : D Λ X} {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'} {φ' : DerivedArrowOver p' n K' L'} {φ : DerivedArrowOver p n K L}
    {ψ : DerivedArrowOver g₁ 0 K' K} {χ : DerivedArrowOver g 0 L' L} (H : IsBC φ' φ ψ χ) : ∃ ψ' : DerivedArrowOver g₂ 0 K' K, IsBC φ' φ ψ' χ := by
  subst hg; exact ⟨ψ, H⟩

theorem acyc_of_isBC_affine_base {S : SmallScheme₂} {p : X ⟶ S} [IsIntegralHom p] {n : ℤ} {K : D Λ X} {L : D Λ S} {φ : DerivedArrowOver p n K L}
    (hφ : φ.IsPush) (hK : Bdd K) {A : Type} [CommRing A] [SH A] {h : Sp A ⟶ S}
    {X' : SmallScheme₂} {p' : X' ⟶ Sp A} {g' : X' ⟶ X} {K' : D Λ X'} {L' : D Λ (Sp A)} {φ' : DerivedArrowOver p' n K' L'}
    {ψ : DerivedArrowOver g' 0 K' K} {χ : DerivedArrowOver h 0 L' L} (H : IsBC φ' φ ψ χ) : φ'.Acyc := by
  let Ω := AlgebraicClosure (ResidueField A)
  let r : ResidueField A →+* Ω := algebraMap _ _
  let ι : Sp Ω ⟶ Sp A := specMapOfRingHom₂ (r.comp (residue A))
  obtain ⟨R, v, _, y, hy⟩ := Scheme.exists_Spec_apply_eq ((ι ≫ h).base (closedPoint Ω))
  have hr : Set.range (ι ≫ h).base ⊆ Set.range v.base := by
    rintro _ ⟨z, rfl⟩; rw [Subsingleton.elim z (closedPoint Ω)]; exact ⟨y, hy⟩
  let xV : Sp Ω ⟶ Spec R := IsOpenImmersion.lift v (ι ≫ h) hr
  have hxV : xV ≫ v = ι ≫ h := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨A0, _, _, s, r0, hs, hs2, -⟩ := exists_strLoc (X := Spec R) ⟨Ω, xV⟩
  have sqV := IsPullback.of_hasPullback p v
  obtain ⟨φV, HV⟩ := exists_isBC_cart sqV φ
  have pV : φV.IsPush := baseChangeAlong_etale (Λ := Λ) p v φV φ _ _ HV hK hφ
  haveI : IsAffine (pullback p v) := isAffine_of_isAffineHom (pullback.snd p v)
  haveI : IsQuasiCompactSeparated (pullback p v) := ⟨inferInstance, inferInstance⟩
  haveI : IsQuasiCompactSeparated (Spec R) := ⟨inferInstance, inferInstance⟩
  have sq0 := IsPullback.of_hasPullback (pullback.snd p v) s
  obtain ⟨φ0, H0⟩ := exists_isBC_cart sq0 φV
  have hKV : Bdd ((derivedEtalePullback Λ (pullback.fst p v)).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hK
  have p0 : φ0.IsPush := bcAlong_of_isProEt (Λ := Λ) (pullback.snd p v) s hs φ0 φV _ _ H0 hKV pV
  have sqΩ := IsPullback.of_hasPullback (pullback.snd (pullback.snd p v) s) (specMapOfRingHom₂ (r0.comp (residue A0)))
  obtain ⟨φΩ, HΩ⟩ := exists_isBC_cart sqΩ φ0
  have Htot := HΩ.trans4i (H0.trans4i HV)
  have hmap : specMapOfRingHom₂ (r0.comp (residue A0)) ≫ s ≫ v = ι ≫ h := by rw [← Category.assoc, hs2, hxV]
  obtain ⟨χt, Ht⟩ := IsBC.isBC_congr_base₂ hmap Htot
  have hw : (pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst p v) ≫ p =
      (pullback.snd (pullback.snd (pullback.snd p v) s) (specMapOfRingHom₂ (r0.comp (residue A0))) ≫ ι) ≫ h := by
    rw [Category.assoc]; exact Ht.sq.w
  let k' := H.sq.lift _ _ hw
  have hk1 : k' ≫ g' = _ := H.sq.lift_fst _ _ hw
  have hk2 : k' ≫ p' = _ := H.sq.lift_snd _ _ hw
  have sqk : IsPullback k' (pullback.snd (pullback.snd (pullback.snd p v) s) (specMapOfRingHom₂ (r0.comp (residue A0)))) p' ι :=
    IsPullback.of_right (hk1.symm ▸ Ht.sq) hk2 H.sq
  obtain ⟨ψt, Ht'⟩ := IsBC.exists_isBC_congr hk1.symm Ht
  obtain ⟨ψ2, χ2, H2⟩ := H.descend4i sqk Ht'
  have hL : Bdd L := hφ.bdd hK
  haveI : IsSepClosed Ω := inferInstance
  have hχ2 : χ2.Acyc := (acycMap_sh A r).acyc H2.c₂ (H.c₂.bdd hL)
  haveI : IsIntegralHom p' := MorphismProperty.of_isPullback H.sq ‹IsIntegralHom p›
  have hψ2 : ψ2.Acyc := (acycMap_special_geometric_fibre r p' sqk).acyc H2.c₁ (H.c₁.bdd hK)
  have hLV : Bdd ((derivedEtalePullback Λ v).obj L) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hL
  have hχ0 := (acycMap_sh (Λ := Λ) A0 r0).acyc (HΩ.c₂) ((H0.c₂).bdd hLV)
  have hK0 : Bdd ((derivedEtalePullback Λ (pullback.fst (pullback.snd p v) s)).obj ((derivedEtalePullback Λ (pullback.fst p v)).obj K)) :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hKV
  have hψ0 := (acycMap_special_geometric_fibre r0 (pullback.snd (pullback.snd p v) s) sqΩ).acyc HΩ.c₁ hK0
  have aΩ : φΩ.Acyc := (acyc_iff_of_square rfl HΩ.sq.w.symm HΩ.w.symm hψ0 hχ0).2 p0.acyc
  exact (acyc_iff_of_square rfl H2.sq.w.symm H2.w.symm hψ2 hχ2).1 aΩ

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem baseChangeAlong_integral {S S' : SmallScheme₂} (p : X ⟶ S) [IsIntegralHom p] (g : S' ⟶ S) : BCAlong Λ p g := by
  intro X' p' g' n K L K' L' φ' φ ψ χ H hK hφ
  haveI : IsIntegralHom p' := MorphismProperty.of_isPullback H.sq ‹IsIntegralHom p›
  have hK' : Bdd K' := H.c₁.bdd hK
  have hL' : Bdd L' := H.c₂.bdd (hφ.bdd hK)
  refine DerivedArrowOver.isPush_of_cover φ' hK' fun s => ?_
  obtain ⟨R, v, _, y, hy⟩ := Scheme.exists_Spec_apply_eq s
  have sq := IsPullback.of_hasPullback p' v
  obtain ⟨φ'', H''⟩ := exists_isBC_cart sq φ'
  refine ⟨_, _, v, inferInstance, _, _, _, _, φ'', _, _, ⟨y, hy⟩, H'', ?_⟩
  haveI : IsAffine (pullback p' v) := isAffine_of_isAffineHom (pullback.snd p' v)
  haveI : IsQuasiCompactSeparated (pullback p' v) := ⟨inferInstance, inferInstance⟩
  haveI : IsQuasiCompactSeparated (Spec R) := ⟨inferInstance, inferInstance⟩
  refine DerivedArrowOver.isPush_of_strLoc φ'' ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hK') ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hL') (fun _ => True)
    (fun M hM => isZero_of_small M fun x _ => hM x trivial) ?_
  intro x _ A _ _ g3 r _ _ _ X3 p3 g3' K3 L3 φ3 ψ3 χ3 H3
  exact acyc_of_isBC_affine_base hφ hK (H3.trans4i (H''.trans4i H))

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem isLE_push_integral4h (f : X ⟶ Y) [IsIntegralHom f] (F : Sh Λ X) {L : D Λ Y}
    {φ : DerivedArrowOver f 0 ((singleTerm₂ Λ X).obj F) L} (hφ : φ.IsPush) : L.IsLE 0 := by
  refine isLE_of_small L 0 fun x _ => ?_
  rw [isLE_iff_hypercohomology]
  intro n hn
  have sq := IsPullback.of_hasPullback f x.x
  obtain ⟨φ', hBC⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := baseChangeAlong_integral f x.x φ' φ _ _ hBC (bounded_single₂ F) hφ
  haveI : ((derivedEtalePullback Λ (pullback.fst f x.x)).obj ((singleTerm₂ Λ X).obj F)).IsLE 0 := mapDerivedCategory_isLE₂ _ _ 0
  haveI := subsingleton_HH_of_isIntegralHom (pullback.snd f x.x) ((derivedEtalePullback Λ (pullback.fst f x.x)).obj ((singleTerm₂ Λ X).obj F))
    ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (bounded_single₂ F)) n hn
  exact (hp.acyc n n (by omega)).1.subsingleton

section calc4h
variable {f : X ⟶ Y}

theorem ofSh_comp_ofD_single_map {F : Sh Λ X} {G G' : Sh Λ Y} (c : (pb Λ f).obj G ⟶ F) (g : G' ⟶ G) :
    (DerivedArrowOver.ofSh c).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map g)) f 0 = DerivedArrowOver.ofSh ((pb Λ f).map g ≫ c) := by
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp _ _ (Category.comp_id f)]
  congr 1
  have h := congr_app (pbComp_id_right Λ f (Category.comp_id f)) G'
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at h
  have h' := h.trans (Category.comp_id _)
  have e : (pbComp Λ f (𝟙 Y) f (Category.comp_id f)).inv.app G' ≫ (pb Λ f).map ((etalePullbackIdIso Λ Y).hom.app G') = 𝟙 _ := by
    rw [← h', Iso.inv_hom_id_app]
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, e]
  erw [Category.id_comp]

theorem ofD_single_map_comp_ofSh {F F' : Sh Λ X} {G : Sh Λ Y} (a : F ⟶ F') (c : (pb Λ f).obj G ⟶ F) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).comp (DerivedArrowOver.ofSh c) f 0 = DerivedArrowOver.ofSh (c ≫ a) := by
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp _ _ (Category.id_comp f)]
  congr 1
  have h := congr_app (pbComp_id_left Λ f (Category.id_comp f)) G
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
  have h' := h.trans (Category.comp_id _)
  have e : (pbComp Λ (𝟙 X) f f (Category.id_comp f)).inv.app G ≫ (etalePullbackIdIso Λ X).hom.app ((pb Λ f).obj G) = 𝟙 _ := by
    rw [← h', Iso.inv_hom_id_app]
  have n := (etalePullbackIdIso Λ X).hom.naturality c
  simp only [Functor.id_map] at n
  rw [← Category.assoc ((pb Λ (𝟙 X)).map c), n, ← Category.assoc, ← Category.assoc, e]
  erw [Category.id_comp]

theorem ofD₀_comp₀4h {K K' K'' : D Λ Y} (a : K' ⟶ K) (b : K'' ⟶ K') :
    (DerivedArrowOver.ofD₀ a).comp (DerivedArrowOver.ofD₀ b) (𝟙 Y) 0 = DerivedArrowOver.ofD₀ (b ≫ a) := by
  unfold DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp _ _ (add_zero 0), ShiftedHom.mk₀_comp_mk₀]

theorem ofD₀_zero4h {K K' : D Λ Y} : DerivedArrowOver.ofD₀ (0 : K' ⟶ K) = 0 := by
  unfold DerivedArrowOver.ofD₀
  rw [ShiftedHom.mk₀_zero]
  exact map_zero (DerivedArrowOver.ofDEquiv K K' 0)

theorem ofD_single_map_injective {G G' : Sh Λ Y} {a b : G ⟶ G'} (h : DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map a) = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map b)) : a = b := by
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofD_degreeZero_single_map] at h
  exact (cancel_epi _).1 (DerivedArrowOver.ofSh_bij.1 h)

theorem exists_eq_ofD_single_map {G G' : Sh Λ Y} (ψ : DerivedArrowOver (𝟙 Y) 0 ((singleTerm₂ Λ Y).obj G') ((singleTerm₂ Λ Y).obj G)) :
    ∃ g : G ⟶ G', ψ = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map g) := by
  obtain ⟨a, rfl⟩ := DerivedArrowOver.ofSh_bij.2 ψ
  refine ⟨(etalePullbackIdIso Λ Y).inv.app G ≫ a, ?_⟩
  rw [DerivedArrowOver.ofD_degreeZero_single_map, Iso.hom_inv_id_app_assoc]

theorem counit_isPush_of_isPush {F : Sh Λ X} {H : Sh Λ Y} (b : (pb Λ f).obj H ⟶ F) (h : (DerivedArrowOver.ofSh b).IsPush) :
    (DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ f).counit.app F)).IsPush := by
  obtain ⟨ψ, hψ⟩ := (h 0 0 rfl ((singleTerm₂ Λ Y).obj ((push Λ f).obj F))).2 (DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ f).counit.app F))
  obtain ⟨g, rfl⟩ := exists_eq_ofD_single_map ψ
  dsimp only at hψ
  rw [ofSh_comp_ofD_single_map] at hψ
  have hg : (pb Λ f).map g ≫ b = (etalePullbackPushAdj Λ f).counit.app F := DerivedArrowOver.ofSh_bij.1 hψ
  let t : H ⟶ (push Λ f).obj F := (etalePullbackPushAdj Λ f).homEquiv _ _ b
  have ht : (pb Λ f).map t ≫ (etalePullbackPushAdj Λ f).counit.app F = b := by
    have := (etalePullbackPushAdj Λ f).homEquiv_counit (X := H) (Y := F) (g := t)
    rw [← this]
    exact Equiv.symm_apply_apply _ _
  have i1 : g ≫ t = 𝟙 _ := by
    apply ((etalePullbackPushAdj Λ f).homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, ht, hg,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have i2 : t ≫ g = 𝟙 _ := by
    apply ofD_single_map_injective
    apply (h 0 0 rfl _).1
    dsimp only
    rw [ofSh_comp_ofD_single_map, ofSh_comp_ofD_single_map, Functor.map_comp, Category.assoc, hg, ht, CategoryTheory.Functor.map_id, Category.id_comp]
  haveI : IsIso g := ⟨t, i1, i2⟩
  have hc : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map g)).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance)
  rw [← hg, ← ofSh_comp_ofD_single_map]
  exact h.comp hc (Category.comp_id f) (by omega)

theorem counit_isPush_of_isIntegralHom (f : X ⟶ Y) [IsIntegralHom f] (F : Sh Λ X) :
    (DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ f).counit.app F)).IsPush := by
  obtain ⟨L, φ, hge, hp⟩ := DerivedArrowOver.exists_push f ((singleTerm₂ Λ X).obj F) 0
  haveI := isLE_push_integral4h f F hp
  obtain ⟨H, α, hα⟩ := exists_single_isCartesianOfDegree L 0
  have hψ : (φ.comp α f 0).IsPush := hp.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 hα) (Category.comp_id f) (by omega)
  obtain ⟨b, hb⟩ := DerivedArrowOver.ofSh_bij.2 (φ.comp α f 0)
  rw [← hb] at hψ
  exact counit_isPush_of_isPush b hψ

end calc4h

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem assoc₀4h {f : X ⟶ Y} {K : D Λ X} {L M N : D Λ Y} (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver (𝟙 Y) 0 L M) (χ : DerivedArrowOver (𝟙 Y) 0 M N) :
    (φ.comp ψ f 0).comp χ f 0 = φ.comp (ψ.comp χ (𝟙 Y) 0) f 0 :=
  DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id f) (Category.comp_id _) (Category.comp_id f) (by omega) (by omega) (by omega)

theorem assoc₁4h {f : X ⟶ Y} {K K' : D Λ X} {L : D Λ Y} {M : D Λ Y} (α : DerivedArrowOver (𝟙 X) 0 K K') (φ : DerivedArrowOver f 0 K' L)
    (ψ : DerivedArrowOver (𝟙 Y) 0 L M) : (α.comp φ f 0).comp ψ f 0 = α.comp (φ.comp ψ f 0) f 0 :=
  DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp f) (Category.comp_id f) (Category.comp_id f) (by omega) (by omega) (by omega)

theorem epi_push_map_of_isIntegralHom (f : X ⟶ Y) [IsIntegralHom f] {F₂ F₃ : Sh Λ X} (a : F₂ ⟶ F₃) [Epi a] :
    Epi ((push Λ f).map a) := by
  let S : ShortComplex (Sh Λ X) := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
  have hS : S.ShortExact :=
    { exact := S.exact_of_f_is_kernel (kernelIsKernel a)
      mono_f := inferInstanceAs (Mono (kernel.ι a))
      epi_g := ‹Epi a› }
  obtain ⟨L₁, L₂, L₃, T', φ₁, φ₂, φ₃, A, p₁, p₂, p₃⟩ := (Tri.ofSES hS).exists_push f (bounded_single₂ _) (bounded_single₂ _)
  haveI := isLE_push_integral4h f S.X₁ p₁
  have hc₂ := counit_isPush_of_isIntegralHom (Λ := Λ) f F₂
  have hc₃ := counit_isPush_of_isIntegralHom (Λ := Λ) f F₃
  obtain ⟨θ₂, hθ₂⟩ := (hc₂ 0 0 rfl L₂).2 φ₂
  obtain ⟨θ₃, hθ₃⟩ := (hc₃ 0 0 rfl L₃).2 φ₃
  dsimp only at hθ₂ hθ₃
  have isCartesian_three_of_one_two : θ₃.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp (Category.comp_id f) (by omega) (hθ₃ ▸ p₃) hc₃)
  have natu : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).comp (DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ f).counit.app F₂)) f 0 =
      (DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ f).counit.app F₃)).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map ((push Λ f).map a))) f 0 := by
    rw [ofD_single_map_comp_ofSh, ofSh_comp_ofD_single_map]
    exact congrArg _ ((etalePullbackPushAdj Λ f).counit.naturality a).symm
  have nat2 : θ₃.comp T'.b (𝟙 Y) 0 = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map ((push Λ f).map a))).comp θ₂ (𝟙 Y) 0 := by
    apply (hc₃ 0 0 rfl L₂).1
    dsimp only
    rw [← assoc₀4h, hθ₃, ← assoc₀4h, ← natu, assoc₁4h, hθ₂]
    exact A.b.symm
  refine Preadditive.epi_of_cancel_zero _ fun {J} q hq => ?_
  have hξ : ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map q)).comp θ₃ (𝟙 Y) 0).comp T'.b (𝟙 Y) 0 = 0 := by
    rw [assoc₀4h, nat2, ← assoc₀4h, ofD₀_comp₀4h, ← Functor.map_comp, hq, Functor.map_zero, ofD₀_zero4h, DerivedArrowOver.zero_comp]
  obtain ⟨y, hy⟩ := T'.triangle_coexact_third (𝟙 Y) (-1) 0 (by omega) _ _ hξ
  have y0 : y = 0 := DerivedArrowOver.eq_zero_of_le y 0 0 (by omega)
  rw [y0, DerivedArrowOver.zero_comp] at hy
  have x0 : DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map q) = 0 :=
    (isCartesian_three_of_one_two.bij (𝟙 Y) (𝟙 Y) (Category.comp_id _) 0 0 (by omega) _).1 (by
      dsimp only; rw [← hy, DerivedArrowOver.zero_comp])
  apply ofD_single_map_injective
  rw [x0, Functor.map_zero, ofD₀_zero4h]

instance push_exact (f : X ⟶ Y) [IsIntegralHom f] : PreservesFiniteColimits (push Λ f) := by
  haveI : (push Λ f).PreservesEpimorphisms := ⟨fun a _ => epi_push_map_of_isIntegralHom f a⟩
  haveI : PreservesFiniteLimits (push Λ f) := inferInstance
  haveI := (push Λ f).preservesHomology_of_preservesEpis_and_kernels
  exact (push Λ f).preservesFiniteColimits_of_preservesHomology

theorem exists_push_integral (f : X ⟶ Y) [IsIntegralHom f] (K : D Λ X) : ∃ (L : D Λ Y) (φ : DerivedArrowOver f 0 K L), φ.IsPush ∧
    (∀ a, K.IsGE a → L.IsGE a) ∧ ∀ b, K.IsLE b → L.IsLE b :=
  exists_push_of_exact4i f K

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y}
theorem isPush_iff_univ4j (φ : DerivedArrowOver f n K L) : φ.IsPush ↔ Univ (derivedEtalePullback Λ f) φ.hom := by
  have ofD_bij : ∀ (K L : D Λ Y) (n : ℤ), Function.Bijective (ofD : ShiftedHom L K n → DerivedArrowOver (𝟙 Y) n K L) :=
    fun K L n => (ofDEquiv K L n).bijective
  constructor
  · intro h M
    have hb := h 0 n (add_zero n) M
    have e : (fun b : M ⟶ L => (derivedEtalePullback Λ f).map b ≫ φ.hom) =
        (fun ψ : DerivedArrowOver (𝟙 Y) 0 L M => φ.comp ψ f n) ∘ (fun b : M ⟶ L => ofD (ShiftedHom.mk₀ 0 rfl b)) := by
      funext b
      simp only [Function.comp_apply]
      have := comp_ofD_hom φ (ShiftedHom.mk₀ 0 rfl b) (add_zero n)
      rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp] at this
      exact this.symm
    rw [e]
    exact hb.comp ((ofD_bij L M 0).comp (ShiftedHom.homEquiv 0 rfl).bijective)
  · intro h m k hk M
    have hu := univ_comp_iso _ (univ_shift _ h m) ((shiftFunctorAdd' (D Λ X) n m k hk).symm.app K) M
    rw [← Function.Bijective.of_comp_iff _ (ofD_bij L M m)]
    have e2 : ((fun ψ : DerivedArrowOver (𝟙 Y) m L M => φ.comp ψ f k) ∘ ofD) = (fun b : ShiftedHom M L m =>
        (derivedEtalePullback Λ f).map b ≫ (((derivedEtalePullback Λ f).commShiftIso m).hom.app L ≫ φ.hom⟦m⟧') ≫
          ((shiftFunctorAdd' (D Λ X) n m k hk).symm.app K).hom) := by
      funext b
      simp only [Function.comp_apply]
      refine (comp_ofD_hom φ b hk).trans ?_
      simp only [ShiftedHom.comp, ShiftedHom.map, Category.assoc, Iso.app_hom, Iso.symm_hom]
    rw [e2]; exact hu
theorem isPush_of_unit4j [PreservesFiniteColimits (push Λ f)] {φ : DerivedArrowOver f n K L} (hc : φ.IsCartesianOfDegree)
    (hu : IsIso ((dAdj (etalePullbackPushAdj Λ f)).unit.app L)) : φ.IsPush := by
  have : IsIso φ.hom := hc
  exact (isPush_iff_univ4j φ).2 (univ_of_unit4j (dAdj (etalePullbackPushAdj Λ f)) φ.hom)
theorem isCartesianOfDegree_of_counit4j [PreservesFiniteColimits (push Λ f)] {φ : DerivedArrowOver f n K L} (hp : φ.IsPush)
    (hu : ∀ K' : D Λ X, IsIso ((dAdj (etalePullbackPushAdj Λ f)).counit.app K')) : φ.IsCartesianOfDegree := by
  have := hu (K⟦n⟧)
  exact isIso_of_univ4j (dAdj (etalePullbackPushAdj Λ f)) ((isPush_iff_univ4j φ).1 hp)
theorem IsPush.nonempty_iso_derived_push_of_isPush [PreservesFiniteColimits (push Λ f)] {φ : DerivedArrowOver f n K L} (hp : φ.IsPush) :
    Nonempty (L ≅ (push Λ f).mapDerivedCategory.obj (K⟦n⟧)) :=
  have := univ_isIso_adj (dAdj (etalePullbackPushAdj Λ f)) ((isPush_iff_univ4j φ).1 hp)
  ⟨asIso ((dAdj (etalePullbackPushAdj Λ f)).homEquiv L (K⟦n⟧) φ.hom)⟩
end DerivedArrowOver
open DerivedArrowOver
theorem isZero_of_isZero_single_obj {F : Sh Λ X} (h : IsZero ((singleTerm₂ Λ X).obj F)) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  apply (singleTerm₂ Λ X).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact h.eq_of_src _ _
theorem isZero_pullback_of_isZero_derivedPullback_single (f : X ⟶ Y) {F : Sh Λ Y} (h : IsZero ((derivedEtalePullback Λ f).obj ((singleTerm₂ Λ Y).obj F))) :
    IsZero ((pb Λ f).obj F) :=
  isZero_of_isZero_single_obj (h.of_iso (((pb Λ f).mapDerivedCategorySingleFunctor 0).app F).symm)
section closed
variable {i : Z ⟶ X} [IsClosedImmersion i]
theorem pullback_closed4j {Ω : Type} [Field Ω] (x : Sp Ω ⟶ Z) : IsPullback x (𝟙 _) i (x ≫ i) := by
  have s : IsPullback x (𝟙 _) (𝟙 Z) x := IsPullback.of_vert_isIso ⟨by simp⟩
  have t : IsPullback (𝟙 Z) (𝟙 Z) i i := IsKernelPair.id_of_mono i
  simpa using s.paste_horiz t
theorem isIso_counit_closed4j (G : Sh Λ Z) : IsIso ((etalePullbackPushAdj Λ i).counit.app G) := by
  have hφ := DerivedArrowOver.counit_isPush (f := i) G
  rw [← ofSh_isCartesianOfDegree]
  apply DerivedArrowOver.isCartesianOfDegree_of_small
  intro x _
  obtain ⟨φ', h⟩ := exists_isBC (pullback_closed4j x.x) (ofSh ((etalePullbackPushAdj Λ i).counit.app G))
    (cartesianArrow x.x _) (cartesianArrow (x.x ≫ i) _) (cart_isCartesianOfDegree _ _) (cart_isCartesianOfDegree _ _)
  have hp := baseChangeAlong_integral i (x.x ≫ i) φ' _ _ _ h (bounded_single₂ _) hφ
  have hc := (isPush_iff_isCartesianOfDegree φ').1 hp
  rw [← h.w]
  exact hc.comp (cart_isCartesianOfDegree _ _) _ _
theorem isZero_pb_push_of_not_mem_range (x : GPt X) (hx : x.pt ∉ Set.range i) (G : Sh Λ Z) :
    IsZero ((pb Λ x.x).obj ((push Λ i).obj G)) := by
  have hφ := DerivedArrowOver.counit_isPush (f := i) G
  apply isZero_pullback_of_isZero_derivedPullback_single
  have sq := IsPullback.of_hasPullback i x.x
  obtain ⟨φ', h⟩ := exists_isBC sq (ofSh ((etalePullbackPushAdj Λ i).counit.app G))
    (cartesianArrow (pullback.fst i x.x) _) (cartesianArrow x.x _) (cart_isCartesianOfDegree _ _) (cart_isCartesianOfDegree _ _)
  have hp := baseChangeAlong_integral i x.x φ' _ _ _ h (bounded_single₂ _) hφ
  have he : IsEmpty (pullback i x.x : SmallScheme₂) := ⟨fun w => hx ⟨pullback.fst i x.x w, by
    have e := congr($(sq.w) w)
    simp only [Scheme.Hom.comp_apply] at e
    refine e.trans ?_
    exact congrArg x.x (Subsingleton.elim _ _)⟩⟩
  have hz : ∀ M : D Λ (pullback i x.x), IsZero M := fun M => isZero_of_small M fun y => (he.false y.pt).elim
  have hu := (isPush_iff_univ4j φ').1 hp
  rw [IsZero.iff_id_eq_zero]
  exact (hu _).1 ((hz _).eq_of_tgt _ _)
end closed
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
open DerivedArrowOver
theorem isCartesianOfDegree_of_section_baseChange {T P : SmallScheme₂} {s : T ⟶ P} {p' : P ⟶ T} {g' : P ⟶ X} {f : X ⟶ Y} {x : T ⟶ Y}
    (hs : s ≫ p' = 𝟙 T) (sq : g' ≫ f = p' ≫ x) {J : D Λ T} {K' : D Λ P} {K : D Λ X} {A' B' : D Λ T} {A B : D Λ Y}
    (σ : DerivedArrowOver s 0 J K') (hσ : σ.IsCartesianOfDegree) (φ' : DerivedArrowOver p' 0 K' A') (φ : DerivedArrowOver f 0 K A) (ψ : DerivedArrowOver g' 0 K' K) (hψ : ψ.IsCartesianOfDegree)
    (χ : DerivedArrowOver x 0 A' A) (χB : DerivedArrowOver x 0 B' B) (hχB : χB.IsCartesianOfDegree)
    (w : φ'.comp χ (g' ≫ f) 0 sq.symm = ψ.comp φ (g' ≫ f) 0) (ι : DerivedArrowOver (𝟙 Y) 0 A B)
    (hι : (φ.comp ι f 0).IsCartesianOfDegree)
    (hc : ∀ ι' : DerivedArrowOver (𝟙 T) 0 A' B', ((σ.comp φ' (𝟙 T) 0 hs).comp ι' (𝟙 T) 0).IsCartesianOfDegree → ι'.IsCartesianOfDegree)
    (E : T ⟶ Y) (hE : x ≫ 𝟙 Y = E) : (χ.comp ι E 0 hE).IsCartesianOfDegree := by
  have hE' : x = E := by simpa using hE
  subst hE'
  obtain ⟨ι', h'⟩ := (hχB.bij (𝟙 T) x (by simp) 0 0 rfl A').2 (χ.comp ι x 0 hE)
  dsimp only at h'
  rw [← h']
  refine IsCartesianOfDegree.comp (hc ι' ?_) hχB _ _
  refine IsCartesianOfDegree.of_comp (ψ := χB) (fg := x) (k := 0) (by simp) (by omega) ?_ hχB
  have e1 := DerivedArrowOver.comp_assoc (σ.comp φ' (𝟙 T) 0 hs) ι' χB (ef := 𝟙 T) (fg := x) (efg := x) (a := 0) (b := 0) (c := 0)
    (by simp) (by simp) (by simp) rfl rfl rfl
  rw [e1, h']
  have e2 := DerivedArrowOver.comp_assoc (σ.comp φ' (𝟙 T) 0 hs) χ ι (ef := x) (fg := x) (efg := x) (a := 0) (b := 0) (c := 0)
    (by simp) hE (by simp) rfl rfl rfl
  rw [← e2]
  have e3 := DerivedArrowOver.comp_assoc σ φ' χ (ef := 𝟙 T) (fg := g' ≫ f) (efg := x) (a := 0) (b := 0) (c := 0)
    hs sq.symm (by simp) rfl rfl rfl
  rw [e3, w]
  have e4 := DerivedArrowOver.comp_assoc σ ψ φ (ef := s ≫ g') (fg := g' ≫ f) (efg := x) (a := 0) (b := 0) (c := 0)
    rfl rfl (by rw [Category.assoc, sq, ← Category.assoc, hs, Category.id_comp]) rfl rfl rfl
  rw [← e4]
  have e5 := DerivedArrowOver.comp_assoc (σ.comp ψ (s ≫ g') 0) φ ι (ef := x) (fg := f) (efg := x) (a := 0) (b := 0) (c := 0)
    (by rw [Category.assoc, sq, ← Category.assoc, hs, Category.id_comp]) (by simp) (by simp) rfl rfl rfl
  rw [e5]
  exact (hσ.comp hψ rfl rfl).comp hι _ _
theorem isIso_unit_homeo4j (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f] [Surjective f] (F : Sh Λ Y) :
    IsIso ((etalePullbackPushAdj Λ f).unit.app F) := by
  set a := (etalePullbackPushAdj Λ f).unit.app F with ha
  have hφ := DerivedArrowOver.counit_isPush (f := f) ((pb Λ f).obj F)
  set φ := ofSh ((etalePullbackPushAdj Λ f).counit.app ((pb Λ f).obj F)) with hφd
  have hι : (φ.comp (ofD₀ ((singleTerm₂ Λ Y).map a)) f 0).IsCartesianOfDegree := by
    rw [ofD_degreeZero_single_map, hφd, ofSh_comp _ _ (by simp), ofSh_isCartesianOfDegree]
    have t : (pb Λ f).map a ≫ (etalePullbackPushAdj Λ f).counit.app ((pb Λ f).obj F) = 𝟙 _ :=
      (etalePullbackPushAdj Λ f).left_triangle_components F
    have t2 : (pb Λ f).map ((etalePullbackIdIso Λ Y).hom.app F ≫ a) ≫ (etalePullbackPushAdj Λ f).counit.app ((pb Λ f).obj F) =
        (pb Λ f).map ((etalePullbackIdIso Λ Y).hom.app F) := by
      rw [CategoryTheory.Functor.map_comp, Category.assoc, t]; exact Category.comp_id _
    erw [t2]
    infer_instance
  have hc : (ofD₀ ((singleTerm₂ Λ Y).map a)).IsCartesianOfDegree := by
    apply DerivedArrowOver.isCartesianOfDegree_of_small
    intro x _
    obtain ⟨B, _, hSH, r, ψ, g', sq, hs⟩ := exists_isPullback_local_residue_section f x.x
    obtain ⟨φ', h⟩ := exists_isBC sq φ (cartesianArrow g' _) (cartesianArrow x.x _) (cart_isCartesianOfDegree _ _) (cart_isCartesianOfDegree _ _)
    have hp := baseChangeAlong_integral f x.x φ' _ _ _ h (bounded_single₂ _) hφ
    have hbd : Bdd ((derivedEtalePullback Λ g').obj ((singleTerm₂ Λ X).obj ((pb Λ f).obj F))) := (cart_isCartesianOfDegree _ _).bdd (bounded_single₂ _)
    have hα := (acycMap_sh (Λ := Λ) B r _ hbd).comp hp.acyc (ef := 𝟙 _) (d := 0) hs (by omega)
    refine isCartesianOfDegree_of_section_baseChange hs sq.w (cartesianArrow _ _) (cart_isCartesianOfDegree _ _) φ' φ (cartesianArrow g' _) (cart_isCartesianOfDegree _ _) (cartesianArrow x.x _)
      (cartesianArrow x.x _) (cart_isCartesianOfDegree _ _) h.w _ hι (fun ι' h1 => ?_) _ _
    have h2 := (DerivedArrowOver.isCartesianOfDegree_iff_acyc _).1 h1
    exact (DerivedArrowOver.isCartesianOfDegree_iff_acyc _).2 (Acyc.of_comp_left _ _ h2 hα)
  rw [ofD_degreeZero_single_map, ofSh_isCartesianOfDegree] at hc
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ ((etalePullbackIdIso Λ Y).hom.app F) a _ hc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
open DerivedArrowOver
theorem DerivedArrowOver.IsCartesianOfDegree.isPush_of_homeo {f : X ⟶ Y} [IsIntegralHom f] [UniversallyInjective f] [Surjective f] {n : ℤ}
    {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (h : φ.IsCartesianOfDegree) : φ.IsPush :=
  isPush_of_unit4j h (dAdj_unit_isIso4j _ (isIso_unit_homeo4j f) L)
theorem isIso_of_small4j {K L : D Λ X} (a : L ⟶ K) (h : ∀ x : GPt X, x.Small → IsIso ((derivedEtalePullback Λ x.x).map a)) : IsIso a := by
  rw [← ofD₀_isCartesianOfDegree]
  apply DerivedArrowOver.isCartesianOfDegree_of_small
  intro x hx
  have key : ∀ (E : Sp x.Ω ⟶ X) (hE : x.x ≫ 𝟙 X = E), ((cartesianArrow x.x K).comp (ofD₀ a) E 0 hE).IsCartesianOfDegree := by
    intro E hE
    obtain rfl : E = x.x := by simpa using hE.symm
    have := h x hx
    have e := comp_ofD_hom (cartesianArrow x.x K) (ShiftedHom.mk₀ 0 rfl a) (add_zero 0)
    show IsIso (((cartesianArrow x.x K).comp (ofD (ShiftedHom.mk₀ 0 rfl a)) x.x 0 hE).hom)
    have h2 : (cartesianArrow x.x K).hom = ShiftedHom.mk₀ 0 rfl (𝟙 _) := rfl
    rw [e, ShiftedHom.map_mk₀, h2, ShiftedHom.mk₀_comp_mk₀, Category.comp_id, ShiftedHom.mk₀]
    infer_instance
  exact key _ rfl
theorem lift_closed4j {Ω : Type} [Field Ω] {i : Z ⟶ X} [IsClosedImmersion i] (x : Sp Ω ⟶ X)
    (h : x (IsLocalRing.closedPoint Ω) ∈ Set.range i) : ∃ y : Sp Ω ⟶ Z, y ≫ i = x := by
  obtain ⟨z, hz⟩ := h
  have : Surjective (pullback.fst x i) := ⟨fun t => by
    obtain rfl : t = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
    obtain ⟨w, h1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := x) (g := i) (IsLocalRing.closedPoint Ω) z hz.symm
    exact ⟨w, h1⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst x i)
  exact ⟨inv (pullback.fst x i) ≫ pullback.snd x i, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩
section closed
variable {i : Z ⟶ X} [IsClosedImmersion i] {n : ℤ} {K : D Λ Z} {L : D Λ X} {φ : DerivedArrowOver i n K L}
theorem counit_isIso_closed4j (K' : D Λ Z) : IsIso ((dAdj (etalePullbackPushAdj Λ i)).counit.app K') :=
  dAdj_counit_isIso4j _ isIso_counit_closed4j K'
theorem DerivedArrowOver.IsPush.isCartesianOfDegree_closed (h : φ.IsPush) : φ.IsCartesianOfDegree := isCartesianOfDegree_of_counit4j h counit_isIso_closed4j
theorem isZero_derivedEtalePullback_push_of_not_mem (K' : D Λ Z) (x : GPt X) (hx : x.pt ∉ Set.range i) :
    IsZero ((derivedEtalePullback Λ x.x).obj ((push Λ i).mapDerivedCategory.obj K')) :=
  (isZero_mapDerivedCategory_obj (push Λ i ⋙ pb Λ x.x) (fun G => isZero_pb_push_of_not_mem_range x hx G) K').of_iso
    ((dComp (push Λ i) (pb Λ x.x)).app K')
theorem DerivedArrowOver.IsPush.vanOn_closed (h : φ.IsPush) : VanOn L (Set.range i)ᶜ := by
  intro x hx
  obtain ⟨e⟩ := h.nonempty_iso_derived_push_of_isPush
  exact (isZero_derivedEtalePullback_push_of_not_mem _ x hx).of_iso ((derivedEtalePullback Λ x.x).mapIso e)
theorem DerivedArrowOver.IsCartesianOfDegree.isPush_closed (h : φ.IsCartesianOfDegree) (hv : VanOn L (Set.range i)ᶜ) : φ.IsPush := by
  refine isPush_of_unit4j h (isIso_of_small4j _ fun x _ => ?_)
  by_cases hx : x.pt ∈ Set.range i
  · obtain ⟨y, hy⟩ := lift_closed4j (i := i) x.x hx
    set u := (dAdj (etalePullbackPushAdj Λ i)).unit.app L
    have := counit_isIso_closed4j (i := i) ((derivedEtalePullback Λ i).obj L)
    have t : (derivedEtalePullback Λ i).map u ≫ (dAdj (etalePullbackPushAdj Λ i)).counit.app ((derivedEtalePullback Λ i).obj L) = 𝟙 _ :=
      (dAdj (etalePullbackPushAdj Λ i)).left_triangle_components L
    have : IsIso ((derivedEtalePullback Λ i).map u) := by
      have : IsIso ((derivedEtalePullback Λ i).map u ≫ (dAdj (etalePullbackPushAdj Λ i)).counit.app ((derivedEtalePullback Λ i).obj L)) := t ▸ inferInstance
      exact IsIso.of_isIso_comp_right _ ((dAdj (etalePullbackPushAdj Λ i)).counit.app ((derivedEtalePullback Λ i).obj L))
    have e := (derivedPullbackCompIso Λ y i x.x hy).hom.naturality u
    simp only [Functor.comp_map] at e
    have : IsIso ((derivedPullbackCompIso Λ y i x.x hy).hom.app L ≫ (derivedEtalePullback Λ x.x).map u) := e ▸ inferInstance
    exact IsIso.of_isIso_comp_left ((derivedPullbackCompIso Λ y i x.x hy).hom.app L) _
  · have h1 := hv x hx
    have h2 := isZero_derivedEtalePullback_push_of_not_mem ((derivedEtalePullback Λ i).obj L) x hx
    exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩
end closed
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem bijective_pi_map {ι : Type*} {A B : ι → Type*} (f : ∀ i, A i → B i) (h : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (fun (z : ∀ i, A i) i => f i (z i)) :=
  ⟨fun _ _ e => funext fun i => (h i).1 (congr_fun e i),
    fun y => ⟨fun i => ((h i).2 (y i)).choose, funext fun i => ((h i).2 (y i)).choose_spec⟩⟩
theorem ofD₀_surj4j {K L : D Λ X} (b : DerivedArrowOver (𝟙 X) 0 K L) : ∃ t : L ⟶ K, b = DerivedArrowOver.ofD₀ t := by
  obtain ⟨v, rfl⟩ := (DerivedArrowOver.ofDEquiv K L 0).surjective b
  obtain ⟨t, rfl⟩ := (ShiftedHom.homEquiv (X := L) (Y := K) (0 : ℤ) rfl).surjective v
  exact ⟨t, rfl⟩
theorem isIso_map_of_comp4j {f : X ⟶ Y} {K : D Λ X} {L L' : D Λ Y} (φ : DerivedArrowOver f 0 K L') (a : L ⟶ L') (hφ : φ.IsCartesianOfDegree)
    (h : (φ.comp (DerivedArrowOver.ofD₀ a) f 0).IsCartesianOfDegree) : IsIso ((derivedEtalePullback Λ f).map a) := by
  have e := DerivedArrowOver.comp_ofD_hom φ (ShiftedHom.mk₀ 0 rfl a) (add_zero 0)
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp] at e
  have : IsIso φ.hom := hφ
  have : IsIso ((derivedEtalePullback Λ f).map a ≫ φ.hom) := e ▸ h
  exact IsIso.of_isIso_comp_right _ φ.hom
theorem isIso_derivedPullback_map_of_factor {V : SmallScheme₂} {y : V ⟶ X} {i : X ⟶ Y} {x : V ⟶ Y} (hy : y ≫ i = x) {L L' : D Λ Y} (a : L ⟶ L')
    (h : IsIso ((derivedEtalePullback Λ i).map a)) : IsIso ((derivedEtalePullback Λ x).map a) := by
  have e := (derivedPullbackCompIso Λ y i x hy).hom.naturality a
  simp only [Functor.comp_map] at e
  have : IsIso ((derivedPullbackCompIso Λ y i x hy).hom.app L ≫ (derivedEtalePullback Λ x).map a) := e ▸ inferInstance
  exact IsIso.of_isIso_comp_left ((derivedPullbackCompIso Λ y i x hy).hom.app L) _
theorem existsUnique_cartesian_comp_eq_of_ext0 {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    {M : D Λ Y} {M' : D Λ X} (χ : DerivedArrowOver j 0 M' M) (hχ : χ.IsCartesianOfDegree) (n : ℤ) (b : DerivedArrowOver (𝟙 X) n M' K) :
    ∃! a : DerivedArrowOver (𝟙 Y) n M L, χ.comp a j n = b.comp φ j n := by
  have sq : IsPullback j (𝟙 X) (𝟙 Y) j := IsPullback.of_vert_isIso ⟨by simp⟩
  have key : ∀ (E : X ⟶ Y) (h1 : j ≫ 𝟙 Y = E) (h2 : 𝟙 X ≫ j = E),
      ∃! a : DerivedArrowOver (𝟙 Y) n M L, χ.comp a E n h1 = b.comp φ E n h2 := by
    rintro E rfl h2
    exact h.bij sq χ hχ n b
  exact key j (by simp) (by simp)
theorem HH_disjoint_union_bijective {ι : Type} [Finite ι] {U : ι → SmallScheme₂} (u : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (u i)]
    (cov : ∀ x, ∃! i, x ∈ Set.range (u i)) (K : D Λ X) (n : ℤ) :
    Function.Bijective fun (c : EtaleHypercohomology K n) (i : ι) => (DerivedArrowOver.cartesianArrow (u i) K).act c n := by
  classical
  cases nonempty_fintype ι
  choose A φ hφ _ using fun i => exists_isExt0 (Λ := Λ) (u i) (done Λ (U i))
  have hb := fun i => existsUnique_cartesian_comp_eq_of_ext0 (hφ i) (DerivedArrowOver.u (u i)) (DerivedArrowOver.cst_isCartesianOfDegree _) 0 (DerivedArrowOver.id _)
  choose β hβ hβu using hb
  simp only [DerivedArrowOver.id_comp] at hβ
  have ht := fun i => ofD₀_surj4j (β i)
  choose t ht using ht
  have hs : IsIso (biproduct.desc t) := by
    refine isIso_of_small4j _ fun x _ => ?_
    obtain ⟨i, hi, hu⟩ := cov x.pt
    have hz : ∀ j, j ≠ i → IsZero ((derivedEtalePullback Λ x.x).obj (A j)) := fun j hj =>
      (hφ j).2 x fun hx => hj (hu j hx)
    have h1 := isIso_map_ι4j (derivedEtalePullback Λ x.x) A i hz
    have hr : Set.range x.x ⊆ Set.range (u i) := by
      rintro _ ⟨w, rfl⟩
      have : w = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
      rw [this]; exact hi
    have h2 : IsIso ((derivedEtalePullback Λ (u i)).map (t i)) := by
      refine isIso_map_of_comp4j (DerivedArrowOver.u (u i)) (t i) (DerivedArrowOver.cst_isCartesianOfDegree _) ?_
      rw [← ht, hβ]
      exact (hφ i).1
    have h3 := isIso_derivedPullback_map_of_factor (IsOpenImmersion.lift_fac (u i) x.x hr) (t i) h2
    have e : (derivedEtalePullback Λ x.x).map (biproduct.ι A i) ≫ (derivedEtalePullback Λ x.x).map (biproduct.desc t) = (derivedEtalePullback Λ x.x).map (t i) := by
      rw [← CategoryTheory.Functor.map_comp, biproduct.ι_desc]
    have : IsIso ((derivedEtalePullback Λ x.x).map (biproduct.ι A i) ≫ (derivedEtalePullback Λ x.x).map (biproduct.desc t)) := e ▸ h3
    exact IsIso.of_isIso_comp_left ((derivedEtalePullback Λ x.x).map (biproduct.ι A i)) _
  have hH : Function.Bijective fun (c : EtaleHypercohomology K n) i => c.comp (β i) (𝟙 X) n := by
    have hΨ : Function.Bijective fun (v : done Λ X ⟶ K⟦n⟧) i => DerivedArrowOver.ofD (n := n) (K := K) (L := A i) (t i ≫ v) := by
      have b1 : Function.Bijective fun (v : done Λ X ⟶ K⟦n⟧) => biproduct.desc t ≫ v :=
        ⟨fun a b e => (cancel_epi _).1 e, fun y => ⟨inv (biproduct.desc t) ≫ y, by simp⟩⟩
      have b2 : Function.Bijective fun (w : (⨁ A) ⟶ K⟦n⟧) i => biproduct.ι A i ≫ w :=
        ⟨fun a b e => biproduct.hom_ext' _ _ fun i => congr_fun e i,
          fun y => ⟨biproduct.desc y, funext fun i => biproduct.ι_desc _ _⟩⟩
      have b3 := bijective_pi_map (fun i => (DerivedArrowOver.ofD : ShiftedHom (A i) K n → DerivedArrowOver (𝟙 X) n K (A i)))
        (fun i => (DerivedArrowOver.ofDEquiv K (A i) n).bijective)
      have := b3.comp (b2.comp b1)
      convert this using 1
      funext v i
      simp
    refine (Function.Bijective.of_comp_iff _ (DerivedArrowOver.ofDEquiv K (done Λ X) n).bijective).1 ?_
    convert hΨ using 1
    funext v i
    show (DerivedArrowOver.ofD v).comp (β i) (𝟙 X) n = DerivedArrowOver.ofD (t i ≫ v)
    rw [ht i]
    show (DerivedArrowOver.ofD v).comp (DerivedArrowOver.ofD (ShiftedHom.mk₀ 0 rfl (t i))) (𝟙 X) n = _
    rw [DerivedArrowOver.ofD_comp v _ (add_zero n), ShiftedHom.mk₀_comp]
  have hP := fun i => (hφ i).1.bij (𝟙 (U i)) (u i) (by simp) n n (add_zero n) ((derivedEtalePullback Λ (u i)).obj K)
  have hC : ∀ i, Function.Bijective fun a : DerivedArrowOver (𝟙 X) n K (A i) => (DerivedArrowOver.cartesianArrow (u i) K).comp a (u i) n := fun i => by
    have hE := fun b => existsUnique_cartesian_comp_eq_of_ext0 (hφ i) (DerivedArrowOver.cartesianArrow (u i) K) (DerivedArrowOver.cart_isCartesianOfDegree _ _) n b
    refine ⟨fun a a' e => ?_, fun y => ?_⟩
    · dsimp only at e
      obtain ⟨b, hb⟩ := (hP i).2 ((DerivedArrowOver.cartesianArrow (u i) K).comp a (u i) n)
      dsimp only at hb
      exact (hE b).unique hb.symm (e.symm.trans hb.symm)
    · obtain ⟨b, rfl⟩ := (hP i).2 y
      obtain ⟨a, ha, -⟩ := hE b
      exact ⟨a, ha⟩
  have e : (fun (z : ∀ i, EtaleHypercohomology ((derivedEtalePullback Λ (u i)).obj K) n) i => (z i).comp (φ i) (u i) n) ∘
        (fun (c : EtaleHypercohomology K n) (i : ι) => (DerivedArrowOver.cartesianArrow (u i) K).act c n) =
      (fun (z : ∀ i, DerivedArrowOver (𝟙 X) n K (A i)) i => (DerivedArrowOver.cartesianArrow (u i) K).comp (z i) (u i) n) ∘
        (fun (c : EtaleHypercohomology K n) i => c.comp (β i) (𝟙 X) n) := by
    funext c i
    show ((DerivedArrowOver.cartesianArrow (u i) K).act c n).comp (φ i) (u i) n = (DerivedArrowOver.cartesianArrow (u i) K).comp (c.comp (β i) (𝟙 X) n) (u i) n
    rw [← hβ i, ← DerivedArrowOver.comp_assoc _ (DerivedArrowOver.u (u i)) (β i) (ef := u i) (fg := u i) (efg := u i) (a := n) (b := 0) (c := n)
      (by simp) (by simp) (by simp) (add_zero n) rfl (add_zero n), DerivedArrowOver.act_comp_u _ _ (zero_add n)]
    exact DerivedArrowOver.comp_assoc _ c (β i) (ef := u i) (fg := 𝟙 X) (efg := u i) (a := n) (b := n) (c := n)
      (by simp) (by simp) (by simp) (zero_add n) (add_zero n) (add_zero n)
  have h2 := (bijective_pi_map _ hC).comp hH
  rw [← e] at h2
  exact (Function.Bijective.of_comp_iff' (bijective_pi_map _ hP) _).1 h2
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem section_universalHomeomorph_of_subsingleton {Ω : Type} [Field Ω] {U : SmallScheme₂} (y : Sp Ω ⟶ U) (h : U ⟶ Sp Ω) [IsSeparated h] (hs : y ≫ h = 𝟙 _)
    (hU : Subsingleton U) : IsIntegralHom y ∧ UniversallyInjective y ∧ Surjective y := by
  have h1 : IsIntegralHom (y ≫ h) := by rw [hs]; infer_instance
  have h2 : Mono (y ≫ h) := by rw [hs]; infer_instance
  have : Mono y := mono_of_mono y h
  refine ⟨IsIntegralHom.of_comp y h, inferInstance, ⟨fun w => ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ _⟩⟩⟩
theorem HH_finite_scheme_bijective_points {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : X ⟶ Sp Ω) [IsFinite f] (K : D Λ X) (n : ℤ) :
    Finite {x : Sp Ω ⟶ X // x ≫ f = 𝟙 _} ∧
    Function.Bijective fun (c : EtaleHypercohomology K n) (x : {x : Sp Ω ⟶ X // x ≫ f = 𝟙 _}) => (DerivedArrowOver.cartesianArrow x.1 K).act c n := by
  obtain ⟨hX, hd, hp⟩ := finite_discrete_existsUnique_section f
  let S := {x : Sp Ω ⟶ X // x ≫ f = 𝟙 _}
  let pt : S → X := fun x => x.1 (IsLocalRing.closedPoint Ω)
  have hinj : Function.Injective pt := fun a b e => (hp (pt b)).unique e rfl
  have hS : Finite S := Finite.of_injective pt hinj
  refine ⟨hS, ?_⟩
  let O : S → X.Opens := fun x => ⟨{pt x}, isOpen_discrete _⟩
  let u : ∀ x, (O x : SmallScheme₂) ⟶ X := fun x => (O x).ι
  have hr : ∀ x, Set.range (u x) = {pt x} := fun x => Scheme.Opens.range_ι (O x)
  have cov : ∀ q, ∃! x, q ∈ Set.range (u x) := fun q => by
    simp only [hr, Set.mem_singleton_iff]
    obtain ⟨x, h1, h2⟩ := hp q
    exact ⟨x, h1.symm, fun y hy => h2 y hy.symm⟩
  have h1 := HH_disjoint_union_bijective u cov K n
  have hsub : ∀ x, Set.range x.1 ⊆ Set.range (u x) := fun x => by
    rintro _ ⟨w, rfl⟩
    rw [hr]
    have : w = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
    rw [this]; rfl
  let y : ∀ x : S, Sp Ω ⟶ (O x : SmallScheme₂) := fun x => IsOpenImmersion.lift (u x) x.1 (hsub x)
  have hy : ∀ x : S, y x ≫ u x = x.1 := fun x => IsOpenImmersion.lift_fac _ _ _
  have hO : ∀ x, Subsingleton (O x : SmallScheme₂) := fun x => ⟨fun a b => (u x).injective (by
    have ha : u x a ∈ Set.range (u x) := ⟨a, rfl⟩
    have hb : u x b ∈ Set.range (u x) := ⟨b, rfl⟩
    rw [hr] at ha hb
    exact ha.trans hb.symm)⟩
  have hacyc : ∀ x : S, (DerivedArrowOver.tr K (y x) (u x) x.1 (hy x)).Acyc := fun x => by
    obtain ⟨a, b, c⟩ := section_universalHomeomorph_of_subsingleton (y x) (u x ≫ f) (by rw [← Category.assoc, hy]; exact x.2) (hO x)
    exact ((DerivedArrowOver.tr_isCartesianOfDegree K _ _ _ _).isPush_of_homeo).acyc
  have h2 := bijective_pi_map _ fun x : S => hacyc x n n (zero_add n)
  convert h2.comp h1 using 1
  funext c x
  simp only [Function.comp_apply]
  rw [DerivedArrowOver.act_act _ _ c (hy x) (zero_add n) (zero_add n) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart]
end EtaleCohomologyTheory
end
end
