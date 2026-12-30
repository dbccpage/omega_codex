import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericPropertiesOfModels

theorem holdsGenericallyOnBase_mono₂ {S : Type} [CommRing S] {P Q : ∀ (κ : Type) [Field κ], (S →+* κ) → Prop} (h : HoldsGenericallyOnBase S P)
    (H : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : S →+* κ), P κ φ → Q κ φ) : HoldsGenericallyOnBase S Q := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun κ _ _ φ hφ => H κ φ (h κ φ hφ)⟩

theorem holdsGenericallyOnBase_and₂ {S : Type} [CommRing S] [IsDomain S] {P Q : ∀ (κ : Type) [Field κ], (S →+* κ) → Prop}
    (hP : HoldsGenericallyOnBase S P) (hQ : HoldsGenericallyOnBase S Q) : HoldsGenericallyOnBase S fun κ _ φ => P κ φ ∧ Q κ φ := by
  obtain ⟨s, hs, h⟩ := hP
  obtain ⟨t, ht, h'⟩ := hQ
  refine ⟨s * t, mul_ne_zero hs ht, fun κ _ _ φ hφ => ?_⟩
  rw [map_mul] at hφ
  exact ⟨h κ φ (left_ne_zero_of_mul hφ), h' κ φ (right_ne_zero_of_mul hφ)⟩

theorem holdsGenericallyOnBase_forall_finite {S : Type} [CommRing S] [IsDomain S] {ι : Type*} [Finite ι]
    {P : ι → ∀ (κ : Type) [Field κ], (S →+* κ) → Prop} (h : ∀ i, HoldsGenericallyOnBase S (P i)) :
    HoldsGenericallyOnBase S fun κ _ φ => ∀ i, P i κ φ := by
  cases nonempty_fintype ι
  choose s hs H using h
  refine ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => hs i, fun κ _ _ φ hφ i => H i κ φ ?_⟩
  rw [map_prod] at hφ
  exact Finset.prod_ne_zero_iff.1 hφ i (Finset.mem_univ i)

theorem holdsGenericallyOnBase_forall_mem {S : Type} [CommRing S] [IsDomain S] {α : Type*} (G : Finset α)
    {P : α → ∀ (κ : Type) [Field κ], (S →+* κ) → Prop} (h : ∀ g ∈ G, HoldsGenericallyOnBase S (P g)) :
    HoldsGenericallyOnBase S fun κ _ φ => ∀ g ∈ G, P g κ φ :=
  holdsGenericallyOnBase_mono₂ (holdsGenericallyOnBase_forall_finite (ι := G) (P := fun g => P g.1) fun g => h g.1 g.2) fun _ _ _ _ H g hg => H ⟨g, hg⟩

theorem holdsOnGenericFibres_mono {S : Type} [CommRing S] {Z : SmallScheme₂} {h : Z ⟶ Sp S}
    {P Q : ∀ (κ : Type) [Field κ] (Z' : SmallScheme₂), (S →+* κ) → (Z' ⟶ Sp κ) → (Z' ⟶ Z) → Prop} (hP : HoldsOnGenericFibres h P)
    (H : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : S →+* κ) (Z' : SmallScheme₂) (h' : Z' ⟶ Sp κ) (e : Z' ⟶ Z),
      IsPullback e h' h (specMapOfRingHom₂ φ) → P κ Z' φ h' e → Q κ Z' φ h' e) : HoldsOnGenericFibres h Q :=
  holdsGenericallyOnBase_mono₂ hP fun κ _ _ φ H' Z' h' e sq => H κ φ Z' h' e sq (H' Z' h' e sq)

theorem appLE_sq {A B C D : SmallScheme₂} (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C) (g' : C ⟶ D) (w : f ≫ g = f' ≫ g')
    (U : D.Opens) (V : B.Opens) (V₂ : C.Opens) (W : A.Opens) (h₁ : V ≤ g ⁻¹ᵁ U) (h₂ : W ≤ f ⁻¹ᵁ V)
    (h₃ : V₂ ≤ g' ⁻¹ᵁ U) (h₄ : W ≤ f' ⁻¹ᵁ V₂) :
    g.appLE U V h₁ ≫ f.appLE V W h₂ = g'.appLE U V₂ h₃ ≫ f'.appLE V₂ W h₄ := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  have : ∀ (k : A ⟶ D) (hk : k = f' ≫ g') (e : W ≤ k ⁻¹ᵁ U) (e' : W ≤ (f' ≫ g') ⁻¹ᵁ U),
      k.appLE U W e = (f' ≫ g').appLE U W e' := by
    intro k hk e e'; subst hk; rfl
  exact this _ w _ _

theorem appLE_sq_apply {A B C D : SmallScheme₂} (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C) (g' : C ⟶ D) (w : f ≫ g = f' ≫ g')
    (U : D.Opens) (V : B.Opens) (V₂ : C.Opens) (W : A.Opens) (h₁ : V ≤ g ⁻¹ᵁ U) (h₂ : W ≤ f ⁻¹ᵁ V)
    (h₃ : V₂ ≤ g' ⁻¹ᵁ U) (h₄ : W ≤ f' ⁻¹ᵁ V₂) (x : Γ(D, U)) :
    f.appLE V W h₂ (g.appLE U V h₁ x) = f'.appLE V₂ W h₄ (g'.appLE U V₂ h₃ x) := by
  have := congrArg (fun k => k.hom x) (appLE_sq f g f' g' w U V V₂ W h₁ h₂ h₃ h₄)
  simpa using this

theorem appLE_comp_structureMap {A : Type} [CommRing A] {Y Z : SmallScheme₂} (h : Z ⟶ Sp A) (q : Y ⟶ Z) (g : Y ⟶ Sp A) (w : q ≫ h = g)
    (U : Z.Opens) (V : Y.Opens) (hV : V ≤ q ⁻¹ᵁ U) : (q.appLE U V hV).hom.comp (sectionsStructureHom h U) = sectionsStructureHom g V := by
  subst w
  have key : ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ h.appLE ⊤ U le_top) ≫ q.appLE U V hV =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (q ≫ h).appLE ⊤ V le_top := by
    rw [Category.assoc]
    congr 1
    exact Scheme.Hom.appLE_comp_appLE q h ⊤ U V (fun _ _ => trivial) hV
  exact congrArg CommRingCat.Hom.hom key

theorem spec_top {S A : Type} [CommRing S] [CommRing A] (φ : S →+* A) (e : (⊤ : (Sp A).Opens) ≤ (specMapOfRingHom₂ φ) ⁻¹ᵁ ⊤) :
    (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ (specMapOfRingHom₂ φ).appLE ⊤ ⊤ e =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
  rw [Scheme.ΓSpecIso_inv_naturality]
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
  have : (homOfLE e).op = 𝟙 (Opposite.op (⊤ : (Sp A).Opens)) := rfl
  erw [this, CategoryTheory.Functor.map_id, Category.comp_id]

theorem appLE_comp_structureMap_baseChange {S A : Type} [CommRing S] [CommRing A] {φ : S →+* A} {Z Z' : SmallScheme₂} {h : Z ⟶ Sp S}
    {h' : Z' ⟶ Sp A} {e : Z' ⟶ Z} (w : e ≫ h = h' ≫ specMapOfRingHom₂ φ) (U : Z.Opens) (V : Z'.Opens) (hV : V ≤ e ⁻¹ᵁ U) :
    (e.appLE U V hV).hom.comp (sectionsStructureHom h U) = (sectionsStructureHom h' V).comp φ := by
  have k := appLE_sq e h h' (specMapOfRingHom₂ φ) w ⊤ U ⊤ V (fun _ _ => trivial) hV (fun _ _ => trivial) (fun _ _ => trivial)
  have k2 : ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ h.appLE ⊤ U (fun _ _ => trivial)) ≫ e.appLE U V hV =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ h'.appLE ⊤ V (fun _ _ => trivial) := by
    rw [Category.assoc, k, ← Category.assoc]
    exact (congrArg (· ≫ h'.appLE ⊤ V (fun _ _ => trivial)) (spec_top φ (fun _ _ => trivial))).trans
      (Category.assoc _ _ _)
  exact congrArg CommRingCat.Hom.hom k2

theorem isRingBaseChange_exists_desc₂ {S A B C T : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    {φ : S →+* A} {j : S →+* B} {k : A →+* C} {m : B →+* C} (H : IsRingBaseChange φ j k m) (χ₁ : A →+* T) (χ₂ : B →+* T)
    (w : χ₁.comp φ = χ₂.comp j) : ∃ χ : C →+* T, χ.comp k = χ₁ ∧ χ.comp m = χ₂ := by
  refine ⟨(H.desc (CommRingCat.ofHom χ₁) (CommRingCat.ofHom χ₂) (by ext x; exact congrArg (· x) w)).hom, ?_, ?_⟩
  · exact congrArg CommRingCat.Hom.hom (H.inl_desc _ _ _)
  · exact congrArg CommRingCat.Hom.hom (H.inr_desc _ _ _)

theorem isRingBaseChange_hom_ext₂ {S A B C T : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    {φ : S →+* A} {j : S →+* B} {k : A →+* C} {m : B →+* C} (H : IsRingBaseChange φ j k m) (χ χ' : C →+* T)
    (h₁ : χ.comp k = χ'.comp k) (h₂ : χ.comp m = χ'.comp m) : χ = χ' := by
  have := H.hom_ext (k := CommRingCat.ofHom χ) (l := CommRingCat.ofHom χ') (by ext x; exact congrArg (· x) h₁)
    (by ext x; exact congrArg (· x) h₂)
  exact congrArg CommRingCat.Hom.hom this

theorem quasiSeparated_of_isAffineHom {X Y : SmallScheme₂} [IsQuasiCompactSeparated X] (p : Y ⟶ X) [IsAffineHom p] : IsQuasiCompactSeparated Y := by
  refine ⟨⟨by simpa using QuasiCompact.isCompact_preimage (f := p) _ isOpen_univ isCompact_univ⟩, ⟨?_⟩⟩
  rw [terminal.hom_ext (terminal.from Y) (p ≫ terminal.from X)]
  infer_instance

theorem quasiSeparated_of_isPullback {R S : Type} [CommRing R] [CommRing S] {X Z : SmallScheme₂} [IsQuasiCompactSeparated X] {f : X ⟶ Sp R} {ρ : R →+* S}
    {a : Z ⟶ X} {h : Z ⟶ Sp S} (sq : IsPullback a h f (specMapOfRingHom₂ ρ)) : IsQuasiCompactSeparated Z := by
  have ha : IsAffineHom a := MorphismProperty.of_isPullback sq.flip inferInstance
  exact quasiSeparated_of_isAffineHom a

theorem locallyOfFiniteType_of_isPullback {R S : Type} [CommRing R] [CommRing S] {X Z : SmallScheme₂} {f : X ⟶ Sp R} [LocallyOfFiniteType f]
    {ρ : R →+* S} {a : Z ⟶ X} {h : Z ⟶ Sp S} (sq : IsPullback a h f (specMapOfRingHom₂ ρ)) : LocallyOfFiniteType h :=
  MorphismProperty.of_isPullback sq inferInstance

theorem locallyOfFiniteType_of_smoothOfRelativeDimension {R : Type} [CommRing R] {X : SmallScheme₂} (f : X ⟶ Sp R) (n : ℕ) [SmoothOfRelativeDimension n f] :
    LocallyOfFiniteType f := by
  haveI := SmoothOfRelativeDimension.smooth n f
  infer_instance

example {X Y : SmallScheme₂} (p : Y ⟶ X) [IsFinite p] : IsAffineHom p := inferInstance

end GenericPropertiesOfModels
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericPropertiesOfModels

theorem sup_img {Z Z' : SmallScheme₂} (e : Z' ⟶ Z) (U : Z.Opens) (G : Finset Γ(Z, U)) [DecidableEq Γ(Z', e ⁻¹ᵁ U)] :
    ⨆ g ∈ G.image (e.app U), Z'.basicOpen g = e ⁻¹ᵁ (⨆ g ∈ G, Z.basicOpen g) := by
  rw [Finset.iSup_finset_image]
  simp only [Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen]

theorem sup_le_U {Z : SmallScheme₂} (U : Z.Opens) (G : Finset Γ(Z, U)) : ⨆ g ∈ G, Z.basicOpen g ≤ U :=
  iSup₂_le fun g _ => Z.basicOpen_le g

section
variable {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra S ℂ] [FaithfulSMul S ℂ]
  {Z ZC : SmallScheme₂} [IsQuasiCompactSeparated Z] {h : Z ⟶ Sp S} [LocallyOfFiniteType h] {hC : ZC ⟶ Sp ℂ} {eC : ZC ⟶ Z}
  (pb : IsPullback eC hC h (specMapOfRingHom₂ (algebraMap S ℂ)))
include pb

theorem cov_gen (hL : GLe) {ι : Type*} (U : ι → Z.Opens) (hcov : ⨆ i, eC ⁻¹ᵁ U i = ⊤) :
    HoldsOnGenericFibres h fun _ _ _ _ _ e => ⨆ i, e ⁻¹ᵁ U i = ⊤ := by
  have := hL S Z ZC h hC eC pb ⊤ (⨆ i, U i) (by rw [Scheme.Hom.preimage_iSup, hcov]; exact le_top)
  refine holdsOnGenericFibres_mono this fun κ _ _ φ Z' h' e _ H => ?_
  rw [← Scheme.Hom.preimage_iSup]
  exact top_le_iff.1 (le_trans (fun x _ => show x ∈ e ⁻¹ᵁ ⊤ from trivial) H)

theorem aff_gen (hA : AffineOpenOnGenericFibres) (U : Z.Opens) (g : Γ(Z, U)) (isAffineOpen_coverInter : IsAffineOpen (ZC.basicOpen (eC.app U g))) :
    HoldsOnGenericFibres h fun _ _ Z' _ _ e => IsAffineOpen (Z'.basicOpen (e.app U g)) := by
  rw [← Scheme.preimage_basicOpen] at isAffineOpen_coverInter
  refine holdsOnGenericFibres_mono (hA S Z ZC h hC eC pb _ isAffineOpen_coverInter) fun κ _ _ φ Z' h' e _ H => ?_
  rwa [← Scheme.preimage_basicOpen]

theorem sup_gen (hL : GLe) (U : Z.Opens) (W : Z.Opens) (hW : W ≤ U) (hsup : eC ⁻¹ᵁ W = eC ⁻¹ᵁ U) :
    HoldsOnGenericFibres h fun _ _ _ _ _ e => e ⁻¹ᵁ W = e ⁻¹ᵁ U := by
  refine holdsOnGenericFibres_mono (hL S Z ZC h hC eC pb U W hsup.ge) fun κ _ _ φ Z' h' e _ H => ?_
  exact le_antisymm (Scheme.Hom.preimage_mono _ hW) H

theorem fin_gen (hI : SectionsCommuteWithGenericBaseChange) (hR : IntegralityDescendsFromComplex) (U : Z.Opens) (G : Finset Γ(Z, U)) (M : ℕ) (r : Fin M → Γ(Z, U))
    (isAffineOpen_coverInter : ∀ g ∈ G, IsAffineOpen (ZC.basicOpen (eC.app U g)))
    (hsup : (⨆ g ∈ G, ZC.basicOpen (eC.app U g)) = eC ⁻¹ᵁ U)
    (hfin : (MvPolynomial.eval₂Hom (sectionsStructureHom hC (eC ⁻¹ᵁ U)) fun j => eC.app U (r j)).Finite) :
    HoldsOnGenericFibres h fun κ _ Z' φ h' e => (MvPolynomial.eval₂Hom (sectionsStructureHom h' (e ⁻¹ᵁ U)) fun j => e.app U (r j)).Finite := by
  have hft : (sectionsStructureHom hC (eC ⁻¹ᵁ U)).FiniteType := by
    have : sectionsStructureHom hC (eC ⁻¹ᵁ U) = (MvPolynomial.eval₂Hom (sectionsStructureHom hC (eC ⁻¹ᵁ U)) fun j => eC.app U (r j)).comp
        (algebraMap ℂ (MvPolynomial (Fin M) ℂ)) := by
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_comp_C]
    rw [this]
    exact hfin.to_finiteType.comp (RingHom.finiteType_algebraMap.2 inferInstance)
  classical
  obtain ⟨B, j, hj, hjft, hT, hBC, hgen⟩ := hI S Z ZC h hC eC pb U G (Finset.univ.image r) isAffineOpen_coverInter hsup hft
  obtain ⟨r', hr'⟩ : ∃ r' : Fin M → B, ∀ k, (r' k : Γ(Z, U)) = r k := ⟨fun k => ⟨r k, hT _ (by simp)⟩, fun _ => rfl⟩
  have hfin' : (MvPolynomial.eval₂Hom (sectionsStructureHom hC (eC ⁻¹ᵁ U)) fun i => ((eC.app U).hom.comp B.subtype) (r' i)).Finite := by
    simp only [RingHom.comp_apply, Subring.coe_subtype, hr']
    exact hfin
  have H := (hR S B _ j (sectionsStructureHom hC (eC ⁻¹ᵁ U)) ((eC.app U).hom.comp B.subtype) hBC).2 M r' hjft hfin'
  refine holdsGenericallyOnBase_mono₂ (holdsGenericallyOnBase_and₂ hgen H) fun κ _ _ φ HH Z' h' e sq => ?_
  have := HH.2 _ _ _ (HH.1 Z' h' e sq)
  simpa only [RingHom.comp_apply, Subring.coe_subtype, hr'] using this

end
end GenericPropertiesOfModels
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericPropertiesOfModels

theorem unit_iff {X : SmallScheme₂} {D V : X.Opens} (hV : V ≤ D) (s : Γ(X, D)) :
    IsUnit (restrictSection₂ hV s) ↔ V ≤ X.basicOpen s := by
  constructor
  · intro hu
    have := X.basicOpen_of_isUnit hu
    rw [Scheme.basicOpen_res] at this
    exact inf_eq_left.1 this
  · intro hle
    have hu := X.toRingedSpace.isUnit_res_basicOpen s
    have : restrictSection₂ hV s = X.presheaf.map (homOfLE hle).op (X.presheaf.map (homOfLE (X.basicOpen_le s)).op s) := by
      simp only [restrictSection₂]
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    rw [this]
    exact hu.map _

theorem ideal_sq {A B C D : SmallScheme₂} (f : A ⟶ B) (q : B ⟶ D) (q' : A ⟶ C) (e : C ⟶ D) (w : f ≫ q = q' ≫ e)
    (U : D.Opens) (V : B.Opens) (W : A.Opens) (h₁ : V ≤ q ⁻¹ᵁ U) (h₂ : W ≤ f ⁻¹ᵁ V) (h₄ : W ≤ q' ⁻¹ᵁ (e ⁻¹ᵁ U))
    (G : Finset Γ(D, U)) [DecidableEq Γ(C, e ⁻¹ᵁ U)] :
    ((Ideal.span (G : Set Γ(D, U))).map (q.appLE U V h₁).hom).map (f.appLE V W h₂).hom =
      (Ideal.span ((G.image (e.app U) : Finset _) : Set Γ(C, e ⁻¹ᵁ U))).map (q'.appLE (e ⁻¹ᵁ U) W h₄).hom := by
  rw [Ideal.map_map, Finset.coe_image, ← Ideal.map_span, Ideal.map_map]
  congr 1
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE]
  exact congrArg CommRingCat.Hom.hom (appLE_sq f q q' e w U V (e ⁻¹ᵁ U) W h₁ h₂ le_rfl h₄)

theorem elem_sq {A B C D : SmallScheme₂} (f : A ⟶ B) (q : B ⟶ D) (q' : A ⟶ C) (e : C ⟶ D) (w : f ≫ q = q' ≫ e)
    (U : D.Opens) (V : B.Opens) (W : A.Opens) (h₁ : V ≤ q ⁻¹ᵁ U) (h₂ : W ≤ f ⁻¹ᵁ V) (h₄ : W ≤ q' ⁻¹ᵁ (e ⁻¹ᵁ U))
    (x : Γ(D, U)) : f.appLE V W h₂ (q.appLE U V h₁ x) = q'.appLE (e ⁻¹ᵁ U) W h₄ (e.app U x) := by
  rw [Scheme.Hom.app_eq_appLE]
  exact appLE_sq_apply f q q' e w U V (e ⁻¹ᵁ U) W h₁ h₂ le_rfl h₄ x

section
variable {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra S ℂ] [FaithfulSMul S ℂ]
  {Y YC : SmallScheme₂} [IsQuasiCompactSeparated Y] {g : Y ⟶ Sp S} [LocallyOfFiniteType g] {gC : YC ⟶ Sp ℂ} {eC : YC ⟶ Y}
  (pb : IsPullback eC gC g (specMapOfRingHom₂ (algebraMap S ℂ)))
include pb

theorem eq_gen (hL : GLe) (A B : Y.Opens) (hAB : eC ⁻¹ᵁ A = eC ⁻¹ᵁ B) :
    HoldsOnGenericFibres g fun _ _ _ _ _ e => e ⁻¹ᵁ A = e ⁻¹ᵁ B :=
  holdsGenericallyOnBase_mono₂ (holdsGenericallyOnBase_and₂ (hL S Y YC g gC eC pb A B hAB.le) (hL S Y YC g gC eC pb B A hAB.ge))
    fun _ _ _ _ H Z' h' e sq => le_antisymm (H.1 Z' h' e sq) (H.2 Z' h' e sq)

theorem int_gen (hF : FlatBaseChangeSections) (hR : IntegralityDescendsFromComplex) (Vm : Y.Opens) (I : Ideal Γ(Y, Vm)) (a : Γ(Y, Vm)) (VC : YC.Opens)
    (hVC : VC = eC ⁻¹ᵁ Vm) (hle : VC ≤ eC ⁻¹ᵁ Vm)
    (hC : EtaleDuality.IsIntegralOverIdealPow (I.map (eC.appLE Vm VC hle).hom) 2 (eC.appLE Vm VC hle a)) :
    HoldsOnGenericFibres g fun κ _ Y' φ g' e => ∀ (V' : Y'.Opens) (hV' : V' ≤ e ⁻¹ᵁ Vm),
      EtaleDuality.IsIntegralOverIdealPow (I.map (e.appLE Vm V' hV').hom) 2 (e.appLE Vm V' hV' a) := by
  subst hVC
  have hBC := hF S Y YC g gC eC pb Vm
  have e1 : eC.appLE Vm (eC ⁻¹ᵁ Vm) hle = eC.app Vm := (Scheme.Hom.app_eq_appLE _).symm
  rw [e1] at hC
  have H := (hR S Γ(Y, Vm) _ (sectionsStructureHom g Vm) (sectionsStructureHom gC (eC ⁻¹ᵁ Vm)) (eC.app Vm).hom hBC).1 I 2 a hC
  refine holdsGenericallyOnBase_mono₂ H fun κ _ _ φ H Y' g' e sq V' hV' => H _ (sectionsStructureHom g' V') _ ?_
  exact appLE_comp_structureMap_baseChange sq.w Vm V' hV'

end
end GenericPropertiesOfModels
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericPropertiesOfModels

theorem le_sq {A B C D : SmallScheme₂} (f : A ⟶ B) (q : B ⟶ D) (q' : A ⟶ C) (e : C ⟶ D) (w : f ≫ q = q' ≫ e)
    {U : D.Opens} {V : B.Opens} (hV : V ≤ q ⁻¹ᵁ U) : f ⁻¹ᵁ V ≤ q' ⁻¹ᵁ (e ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← w, Scheme.Hom.comp_preimage]
  exact Scheme.Hom.preimage_mono _ hV

theorem appLE_res {Y Z : SmallScheme₂} (q : Y ⟶ Z) (U : Z.Opens) {V W : Y.Opens} (hle : W ≤ V) (m : V ≤ q ⁻¹ᵁ U)
    (x : Γ(Z, U)) : Y.presheaf.map (homOfLE hle).op (q.appLE U V m x) = q.appLE U W (hle.trans m) x := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem restr_mem {S A A' : Type} [CommRing S] [CommRing A] [CommRing A'] (ψ : A →+* A') (B : Subring A)
    (B' : Subring A') (j : S →+* B) (j' : S →+* B') (w : ∀ r, ψ (j r) = j' r) (s : Finset B)
    (hs : @Algebra.adjoin S B _ _ j.toAlgebra (s : Set B) = ⊤) (hsm : ∀ x ∈ s, ψ x ∈ B') (b : B) : ψ b ∈ B' := by
  letI := j.toAlgebra
  have hb : b ∈ Algebra.adjoin S (s : Set B) := hs ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact hsm x hx
  | algebraMap r => exact (w r).symm ▸ (j' r).2
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | mul x y _ _ hx hy => simpa using mul_mem hx hy

end GenericPropertiesOfModels
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericPropertiesOfModels
section
variable {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra S ℂ] [FaithfulSMul S ℂ]
  {Z ZC : SmallScheme₂} [IsQuasiCompactSeparated Z] {h : Z ⟶ Sp S} [LocallyOfFiniteType h] {hC : ZC ⟶ Sp ℂ} {eC : ZC ⟶ Z}
  (pb : IsPullback eC hC h (specMapOfRingHom₂ (algebraMap S ℂ)))
include pb

theorem pts_gen (hI : SectionsCommuteWithGenericBaseChange) (hP : ChevalleyFixedPointsOverBoundary) (U : Z.Opens) (G : Finset Γ(Z, U))
    (haffU : ∀ g ∈ G, IsAffineOpen (ZC.basicOpen (eC.app U g)))
    (hsupU : (⨆ g ∈ G, ZC.basicOpen (eC.app U g)) = eC ⁻¹ᵁ U) (hftU : (sectionsStructureHom hC (eC ⁻¹ᵁ U)).FiniteType)
    {N : Type} [Finite N] {Y YC : N → SmallScheme₂} [∀ ν, IsQuasiCompactSeparated (Y ν)] {g : ∀ ν, Y ν ⟶ Sp S}
    [∀ ν, LocallyOfFiniteType (g ν)] {gC : ∀ ν, YC ν ⟶ Sp ℂ} {eYC : ∀ ν, YC ν ⟶ Y ν}
    (pbY : ∀ ν, IsPullback (eYC ν) (gC ν) (g ν) (specMapOfRingHom₂ (algebraMap S ℂ)))
    (q₁ q₂ : ∀ ν, Y ν ⟶ Z) (hq₁ : ∀ ν, q₁ ν ≫ h = g ν) (hq₂ : ∀ ν, q₂ ν ≫ h = g ν)
    (Vm : ∀ ν, (Y ν).Opens) (l₁ : ∀ ν, Vm ν ≤ q₁ ν ⁻¹ᵁ U) (l₂ : ∀ ν, Vm ν ≤ q₂ ν ⁻¹ᵁ U)
    (GV : ∀ ν, Finset Γ(Y ν, Vm ν))
    (haffV : ∀ ν, ∀ x ∈ GV ν, IsAffineOpen ((YC ν).basicOpen ((eYC ν).app _ x)))
    (hsupV : ∀ ν, (⨆ x ∈ GV ν, (YC ν).basicOpen ((eYC ν).app _ x)) = eYC ν ⁻¹ᵁ Vm ν)
    (hftV : ∀ ν, (sectionsStructureHom (gC ν) (eYC ν ⁻¹ᵁ Vm ν)).FiniteType)
    (q₁C q₂C : ∀ ν, YC ν ⟶ ZC) (w₁C : ∀ ν, eYC ν ≫ q₁ ν = q₁C ν ≫ eC) (w₂C : ∀ ν, eYC ν ≫ q₂ ν = q₂C ν ≫ eC)
    (hyp : ∀ χ : Γ(ZC, eC ⁻¹ᵁ U) →+* ℂ, χ.comp (sectionsStructureHom hC _) = RingHom.id ℂ → (∀ x ∈ G, χ (eC.app U x) = 0) →
      ∃ (ν : N) (χ' : Γ(YC ν, eYC ν ⁻¹ᵁ Vm ν) →+* ℂ),
        χ'.comp ((q₁C ν).appLE _ _ (le_sq _ _ _ _ (w₁C ν) (l₁ ν))).hom = χ ∧
        χ'.comp ((q₂C ν).appLE _ _ (le_sq _ _ _ _ (w₂C ν) (l₂ ν))).hom = χ) :
    HoldsGenericallyOnBase S fun κ _ φ => ∀ (Z' : SmallScheme₂) (h' : Z' ⟶ Sp κ) (e : Z' ⟶ Z), IsPullback e h' h (specMapOfRingHom₂ φ) →
      ∀ (Y' : N → SmallScheme₂) (g' : ∀ ν, Y' ν ⟶ Sp κ) (eY : ∀ ν, Y' ν ⟶ Y ν), (∀ ν, IsPullback (eY ν) (g' ν) (g ν) (specMapOfRingHom₂ φ)) →
      ∀ (q₁' q₂' : ∀ ν, Y' ν ⟶ Z'), (∀ ν, q₁' ν ≫ h' = g' ν) → (∀ ν, q₂' ν ≫ h' = g' ν) →
      ∀ (_ : ∀ ν, eY ν ≫ q₁ ν = q₁' ν ≫ e) (_ : ∀ ν, eY ν ≫ q₂ ν = q₂' ν ≫ e) (V' : ∀ ν, (Y' ν).Opens),
      (∀ ν, eY ν ⁻¹ᵁ Vm ν ≤ V' ν) → ∀ (m₁ : ∀ ν, V' ν ≤ q₁' ν ⁻¹ᵁ (e ⁻¹ᵁ U))
        (m₂ : ∀ ν, V' ν ≤ q₂' ν ⁻¹ᵁ (e ⁻¹ᵁ U)),
      ∀ χ : Γ(Z', e ⁻¹ᵁ U) →+* κ, χ.comp (sectionsStructureHom h' _) = RingHom.id κ → (∀ x ∈ G, χ (e.app U x) = 0) →
      ∃ (ν : N) (χ' : Γ(Y' ν, V' ν) →+* κ), χ'.comp ((q₁' ν).appLE _ _ (m₁ ν)).hom = χ ∧
        χ'.comp ((q₂' ν).appLE _ _ (m₂ ν)).hom = χ := by
  classical
  obtain ⟨B, j, hj, hjft, hT, hBC, hgen⟩ := hI S Z ZC h hC eC pb U G G haffU hsupU hftU
  obtain ⟨s, hs⟩ := hjft.out
  have hV := fun ν => hI S (Y ν) (YC ν) (g ν) (gC ν) (eYC ν) (pbY ν) (Vm ν) (GV ν)
    ((s.image fun b => (q₁ ν).appLE U (Vm ν) (l₁ ν) b.1) ∪ (s.image fun b => (q₂ ν).appLE U (Vm ν) (l₂ ν) b.1))
    (haffV ν) (hsupV ν) (hftV ν)
  choose BV jV hjV hjVft hTV hBCV hgenV using hV
  have key : ∀ ν (q : Y ν ⟶ Z) (_ : q ≫ h = g ν) (l : Vm ν ≤ q ⁻¹ᵁ U) (r : S),
      (q.appLE U (Vm ν) l) (j r : Γ(Z, U)) = (jV ν r : Γ(Y ν, Vm ν)) := by
    intro ν q hq l r
    have e1 := congrArg (· r) hj
    have e2 := congrArg (· r) (appLE_comp_structureMap h q (g ν) hq U (Vm ν) l)
    have e3 := congrArg (· r) (hjV ν)
    simp only [RingHom.comp_apply, Subring.coe_subtype] at e1 e2 e3
    rw [e1, e2]; exact e3.symm
  have mem₁ : ∀ ν (b : B), (q₁ ν).appLE U (Vm ν) (l₁ ν) b.1 ∈ BV ν := fun ν =>
    restr_mem ((q₁ ν).appLE U (Vm ν) (l₁ ν)).hom B (BV ν) j (jV ν) (key ν _ (hq₁ ν) (l₁ ν)) s hs
      (fun x hx => hTV ν _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
  have mem₂ : ∀ ν (b : B), (q₂ ν).appLE U (Vm ν) (l₂ ν) b.1 ∈ BV ν := fun ν =>
    restr_mem ((q₂ ν).appLE U (Vm ν) (l₂ ν)).hom B (BV ν) j (jV ν) (key ν _ (hq₂ ν) (l₂ ν)) s hs
      (fun x hx => hTV ν _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  let r₁ : ∀ ν, B →+* BV ν := fun ν =>
    (((q₁ ν).appLE U (Vm ν) (l₁ ν)).hom.comp B.subtype).codRestrict (BV ν) (mem₁ ν)
  let r₂ : ∀ ν, B →+* BV ν := fun ν =>
    (((q₂ ν).appLE U (Vm ν) (l₂ ν)).hom.comp B.subtype).codRestrict (BV ν) (mem₂ ν)
  have hr₁ : ∀ ν, (r₁ ν).comp j = jV ν := fun ν => RingHom.ext fun r => Subtype.ext (key ν _ (hq₁ ν) (l₁ ν) r)
  have hr₂ : ∀ ν, (r₂ ν).comp j = jV ν := fun ν => RingHom.ext fun r => Subtype.ext (key ν _ (hq₂ ν) (l₂ ν) r)
  have H := hP S B j (G.subtype (· ∈ B)) N (fun ν => BV ν) r₁ r₂ hjft (fun ν => by rw [hr₁]; exact hjVft ν)
    (fun ν => by rw [hr₁, hr₂]) (by
      intro χ hχ hG
      obtain ⟨χC, hχC1, hχC2⟩ := isRingBaseChange_exists_desc₂ hBC (RingHom.id ℂ) χ (by rw [hχ]; rfl)
      have hCv : ∀ x ∈ G, χC (eC.app U x) = 0 := fun x hx => by
        have := congrArg (· ⟨x, hT x hx⟩) hχC2
        simp only [RingHom.comp_apply, Subring.coe_subtype] at this
        rw [this]; exact hG _ (Finset.mem_subtype.2 hx)
      obtain ⟨ν, χ', h1, h2⟩ := hyp χC hχC1 hCv
      refine ⟨ν, (χ'.comp ((eYC ν).app (Vm ν)).hom).comp (BV ν).subtype, ?_, ?_⟩
      · ext b
        have e1 := elem_sq (eYC ν) (q₁ ν) (q₁C ν) eC (w₁C ν) U (Vm ν) _ (l₁ ν) le_rfl
          (le_sq _ _ _ _ (w₁C ν) (l₁ ν)) b.1
        rw [← Scheme.Hom.app_eq_appLE] at e1
        have e2 := congrArg (· (eC.app U b.1)) h1
        have e3 := congrArg (· b) hχC2
        simp only [RingHom.comp_apply, Subring.coe_subtype] at e2 e3
        show χ' ((eYC ν).app (Vm ν) ((q₁ ν).appLE U (Vm ν) (l₁ ν) b.1)) = χ b
        rw [e1, e2, e3]
      · ext b
        have e1 := elem_sq (eYC ν) (q₂ ν) (q₂C ν) eC (w₂C ν) U (Vm ν) _ (l₂ ν) le_rfl
          (le_sq _ _ _ _ (w₂C ν) (l₂ ν)) b.1
        rw [← Scheme.Hom.app_eq_appLE] at e1
        have e2 := congrArg (· (eC.app U b.1)) h2
        have e3 := congrArg (· b) hχC2
        simp only [RingHom.comp_apply, Subring.coe_subtype] at e2 e3
        show χ' ((eYC ν).app (Vm ν) ((q₂ ν).appLE U (Vm ν) (l₂ ν) b.1)) = χ b
        rw [e1, e2, e3])
  refine holdsGenericallyOnBase_mono₂ (holdsGenericallyOnBase_and₂ hgen (holdsGenericallyOnBase_and₂ H (holdsGenericallyOnBase_forall_finite hgenV))) ?_
  intro κ _ _ φ HH Z' h' e sq Y' g' eY sqY q₁' q₂' hq₁' hq₂' w₁ w₂ V' hV' m₁ m₂ χ hχ hG
  obtain ⟨HU, HP, HV⟩ := HH
  have bcU := HU Z' h' e sq
  have hχ₀ : (χ.comp ((e.app U).hom.comp B.subtype)).comp j = φ := by
    ext r
    have e1 := congrArg (· r) hj
    have e2 := congrArg (· r) (appLE_comp_structureMap_baseChange sq.w U (e ⁻¹ᵁ U) le_rfl)
    have e3 := congrArg (· (φ r)) hχ
    rw [← Scheme.Hom.app_eq_appLE] at e2
    simp only [RingHom.comp_apply, Subring.coe_subtype, RingHom.id_apply] at e1 e2 e3 ⊢
    rw [e1, e2, e3]
  obtain ⟨ν, χ'', h1, h2⟩ := HP _ hχ₀ (fun x hx => hG _ (Finset.mem_subtype.1 hx))
  have baseChangePeriodVector := HV ν (Y' ν) (g' ν) (eY ν) (sqY ν)
  have hc : (RingHom.id κ).comp φ = χ''.comp (jV ν) := by
    rw [← hr₁ ν, ← RingHom.comp_assoc, h1, hχ₀]; rfl
  obtain ⟨χp, hp1, hp2⟩ := isRingBaseChange_exists_desc₂ baseChangePeriodVector (RingHom.id κ) χ'' hc
  refine ⟨ν, χp.comp ((Y' ν).presheaf.map (homOfLE (hV' ν)).op).hom, ?_, ?_⟩
  · refine isRingBaseChange_hom_ext₂ bcU _ _ ?_ ?_
    · rw [hχ]
      ext r
      have e1 := appLE_res (q₁' ν) (e ⁻¹ᵁ U) (hV' ν) (m₁ ν) (sectionsStructureHom h' _ r)
      have e2 := congrArg (· r) (appLE_comp_structureMap h' (q₁' ν) (g' ν) (hq₁' ν) (e ⁻¹ᵁ U) _ ((hV' ν).trans (m₁ ν)))
      have e3 := congrArg (· r) hp1
      simp only [RingHom.comp_apply, RingHom.id_apply] at e2 e3 ⊢
      rw [e1, e2, e3]
    · ext b
      have e1 := appLE_res (q₁' ν) (e ⁻¹ᵁ U) (hV' ν) (m₁ ν) (e.app U b.1)
      have e2 := elem_sq (eY ν) (q₁ ν) (q₁' ν) e (w₁ ν) U (Vm ν) _ (l₁ ν) le_rfl ((hV' ν).trans (m₁ ν)) b.1
      rw [← Scheme.Hom.app_eq_appLE] at e2
      have e3 := congrArg (· (r₁ ν b)) hp2
      have e4 := congrArg (· b) h1
      simp only [RingHom.comp_apply, Subring.coe_subtype] at e3 e4 ⊢
      rw [e1, ← e2]; exact e3.trans e4
  · refine isRingBaseChange_hom_ext₂ bcU _ _ ?_ ?_
    · rw [hχ]
      ext r
      have e1 := appLE_res (q₂' ν) (e ⁻¹ᵁ U) (hV' ν) (m₂ ν) (sectionsStructureHom h' _ r)
      have e2 := congrArg (· r) (appLE_comp_structureMap h' (q₂' ν) (g' ν) (hq₂' ν) (e ⁻¹ᵁ U) _ ((hV' ν).trans (m₂ ν)))
      have e3 := congrArg (· r) hp1
      simp only [RingHom.comp_apply, RingHom.id_apply] at e2 e3 ⊢
      rw [e1, e2, e3]
    · ext b
      have e1 := appLE_res (q₂' ν) (e ⁻¹ᵁ U) (hV' ν) (m₂ ν) (e.app U b.1)
      have e2 := elem_sq (eY ν) (q₂ ν) (q₂' ν) e (w₂ ν) U (Vm ν) _ (l₂ ν) le_rfl ((hV' ν).trans (m₂ ν)) b.1
      rw [← Scheme.Hom.app_eq_appLE] at e2
      have e3 := congrArg (· (r₂ ν b)) hp2
      have e4 := congrArg (· b) h2
      simp only [RingHom.comp_apply, Subring.coe_subtype] at e3 e4 ⊢
      rw [e1, ← e2]; exact e3.trans e4
end
end GenericPropertiesOfModels
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericPropertiesOfModels

theorem restrict_comp_structureMap₂ {A : Type} [CommRing A] {Y : SmallScheme₂} (g : Y ⟶ Sp A) {V W : Y.Opens} (hle : W ≤ V) :
    (Y.presheaf.map (homOfLE hle).op).hom.comp (sectionsStructureHom g V) = sectionsStructureHom g W := by
  have key : ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appLE ⊤ V (fun _ _ => trivial)) ≫
      Y.presheaf.map (homOfLE hle).op = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appLE ⊤ W (fun _ _ => trivial) := by
    rw [Category.assoc]
    congr 1
    erw [Scheme.Hom.appLE_map]
  exact congrArg CommRingCat.Hom.hom key

theorem finiteType_of_eval_finite {A : Type} [CommRing A] {M : ℕ} (k : ℂ →+* A) (r : Fin M → A)
    (hfin : (MvPolynomial.eval₂Hom k r).Finite) : k.FiniteType := by
  have : k = (MvPolynomial.eval₂Hom k r).comp (algebraMap ℂ (MvPolynomial (Fin M) ℂ)) := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_comp_C]
  rw [this]
  exact hfin.to_finiteType.comp (RingHom.finiteType_algebraMap.2 inferInstance)

theorem quasiAffine_cpt {Z : SmallScheme₂} {U : Z.Opens} {G : Finset Γ(Z, U)} (hQ : IsAffineBasicOpenCover U G) : IsCompact (U : Set Z) := by
  rw [← hQ.2]
  simp only [TopologicalSpace.Opens.coe_iSup]
  exact G.isCompact_biUnion fun g hg => (hQ.1 g hg).isCompact

theorem finiteType_sections_basicOpen (hG : GaloisCoverSectionInvariants) {ZC YC : SmallScheme₂} [IsQuasiCompactSeparated ZC] [IsQuasiCompactSeparated YC] (hC : ZC ⟶ Sp ℂ) (gC : YC ⟶ Sp ℂ) (q : YC ⟶ ZC)
    (hq : q ≫ hC = gC) [IsFinite q] [Etale q] [Surjective q] {Δ : Type} [Group Δ] [Finite Δ]
    (σ : Δ → (YC ⟶ YC)) (hσ : IsGal q σ) (UC : ZC.Opens) (GC : Finset Γ(ZC, UC)) (hQ : IsAffineBasicOpenCover UC GC)
    (hft : (sectionsStructureHom hC UC).FiniteType) (β : Γ(YC, q ⁻¹ᵁ UC)) (W : YC.Opens) (hW : W = YC.basicOpen β) :
    (sectionsStructureHom gC W).FiniteType := by
  subst hW
  have : IsNoetherianRing Γ(ZC, UC) := by
    letI := (sectionsStructureHom hC UC).toAlgebra
    have : Algebra.FiniteType ℂ Γ(ZC, UC) := hft
    exact Algebra.FiniteType.isNoetherianRing ℂ _
  have hfin := (hG ZC YC q Δ σ hσ UC).2.2 GC hQ this
  have hloc := isLocalization_basicOpen_of_qcqs (U := q ⁻¹ᵁ UC)
    (QuasiCompact.isCompact_preimage (f := q) _ UC.2 (quasiAffine_cpt hQ)) (IsQuasiSeparated.of_quasiSeparatedSpace _) β
  have hftl : (YC.presheaf.map (homOfLE (YC.basicOpen_le β)).op).hom.FiniteType := by
    have := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers β) Γ(YC, YC.basicOpen β)
    exact RingHom.finiteType_algebraMap.2 this
  have e : sectionsStructureHom gC (YC.basicOpen β) = (YC.presheaf.map (homOfLE (YC.basicOpen_le β)).op).hom.comp
      ((q.app UC).hom.comp (sectionsStructureHom hC UC)) := by
    rw [Scheme.Hom.app_eq_appLE, appLE_comp_structureMap hC q gC hq UC _ le_rfl, restrict_comp_structureMap₂]
  rw [e]
  exact hftl.comp (hfin.to_finiteType.comp hft)

theorem isAffineOpen_basicOpen_appLE {ZC YC : SmallScheme₂} (q : YC ⟶ ZC) [IsAffineHom q] (UC : ZC.Opens) (β : Γ(YC, q ⁻¹ᵁ UC)) (W : YC.Opens)
    (hW : W = YC.basicOpen β) (hle : W ≤ q ⁻¹ᵁ UC) (x : Γ(ZC, UC)) (hx : IsAffineOpen (ZC.basicOpen x)) :
    IsAffineOpen (YC.basicOpen (q.appLE UC W hle x)) := by
  rw [Scheme.basicOpen_appLE, hW]
  have hD : q ⁻¹ᵁ ZC.basicOpen x ≤ q ⁻¹ᵁ UC := Scheme.Hom.preimage_mono _ (ZC.basicOpen_le x)
  have := (hx.preimage q).basicOpen (restrictSection₂ hD β)
  rwa [Scheme.basicOpen_res, inf_comm] at this

theorem iSup_basicOpen_appLE {ZC YC : SmallScheme₂} (q : YC ⟶ ZC) (UC : ZC.Opens) (W : YC.Opens) (hle : W ≤ q ⁻¹ᵁ UC)
    (G : Finset Γ(ZC, UC)) (hsup : ⨆ x ∈ G, ZC.basicOpen x = UC) :
    ⨆ x ∈ G, YC.basicOpen (q.appLE UC W hle x) = W := by
  simp only [Scheme.basicOpen_appLE]
  rw [← inf_iSup₂_eq]
  have : ⨆ i ∈ G, q ⁻¹ᵁ ZC.basicOpen i = q ⁻¹ᵁ UC := by
    have e : ⨆ i ∈ G, q ⁻¹ᵁ ZC.basicOpen i = q ⁻¹ᵁ (⨆ x ∈ G, ZC.basicOpen x) := by
      simp only [Scheme.Hom.preimage_iSup]
    rw [e, hsup]
  rw [this]
  exact inf_eq_left.2 hle

end GenericPropertiesOfModels
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericPropertiesOfModels

theorem basicOpen_appLE_eq_preimage {A B C D : SmallScheme₂} (f : A ⟶ B) (q : B ⟶ D) (q' : A ⟶ C) (e : C ⟶ D) (w : f ≫ q = q' ≫ e)
    (U : D.Opens) (hle : q' ⁻¹ᵁ (e ⁻¹ᵁ U) ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U)) (β : Γ(B, q ⁻¹ᵁ U)) :
    A.basicOpen (f.appLE (q ⁻¹ᵁ U) (q' ⁻¹ᵁ (e ⁻¹ᵁ U)) hle β) = f ⁻¹ᵁ B.basicOpen β := by
  rw [Scheme.basicOpen_appLE]
  exact inf_eq_right.2 ((Scheme.Hom.preimage_mono f (B.basicOpen_le β)).trans (le_sq f q q' e w le_rfl))

theorem act_pull {Y Y' Z Z' : SmallScheme₂} (eY : Y' ⟶ Y) (q : Y ⟶ Z) (q' : Y' ⟶ Z') (e : Z' ⟶ Z) (σ : Y ⟶ Y)
    (σ' : Y' ⟶ Y') (wσ : eY ≫ σ = σ' ≫ eY) (U : Z.Opens) (h1 : q ⁻¹ᵁ U ≤ σ ⁻¹ᵁ (q ⁻¹ᵁ U))
    (h2 : q' ⁻¹ᵁ (e ⁻¹ᵁ U) ≤ σ' ⁻¹ᵁ (q' ⁻¹ᵁ (e ⁻¹ᵁ U))) (h3 : q' ⁻¹ᵁ (e ⁻¹ᵁ U) ≤ eY ⁻¹ᵁ (q ⁻¹ᵁ U))
    (t : Γ(Y, q ⁻¹ᵁ U)) :
    σ'.appLE _ _ h2 (eY.appLE _ _ h3 t) - eY.appLE _ _ h3 t = eY.appLE _ _ h3 (σ.appLE _ _ h1 t - t) := by
  rw [map_sub, appLE_sq_apply eY σ σ' eY wσ _ _ _ _ h1 h3 h3 h2]

section
variable {l : ℕ} {R : Type} [CommRing R] {X : SmallScheme₂} {f : X ⟶ Sp R}
  {ω : Coc X} {𝒞 : Type} {c : 𝒞 → Cor l f ω} {S : Type} [CommRing S] {ρ : R →+* S} {Z : SmallScheme₂} {h : Z ⟶ Sp S}
  {a : Z ⟶ X}

def modelInvertibleOpen (m : FibreModelData c ρ h a) (i : Fin m.M) (ν : m.N i) : (m.y i ν).Y.Opens :=
  (m.y i ν).Y.basicOpen (m.β₁ i ν) ⊓ (m.y i ν).Y.basicOpen (m.β₂ i ν)
theorem modV_le_preimage_fst (m : FibreModelData c ρ h a) (i : Fin m.M) (ν : m.N i) : modelInvertibleOpen m i ν ≤ (m.y i ν).q₁ ⁻¹ᵁ m.U i :=
  inf_le_left.trans ((m.y i ν).Y.basicOpen_le _)
theorem modV_le_preimage_snd (m : FibreModelData c ρ h a) (i : Fin m.M) (ν : m.N i) : modelInvertibleOpen m i ν ≤ (m.y i ν).q₂ ⁻¹ᵁ m.U i :=
  inf_le_right.trans ((m.y i ν).Y.basicOpen_le _)
def modelActionDifference (m : FibreModelData c ρ h a) (i : Fin m.M) (ν : m.N i) (δ : (c (m.x i ν)).Δ) : Γ((m.y i ν).Y, (m.y i ν).q₁ ⁻¹ᵁ m.U i) :=
  (m.y i ν).actionOnPreimageFunctions (m.U i) δ (m.t i ν δ) - m.t i ν δ
def modelBoundaryIdeal (m : FibreModelData c ρ h a) (i : Fin m.M) (ν : m.N i) : Ideal Γ((m.y i ν).Y, modelInvertibleOpen m i ν) :=
  (Ideal.span (m.G i : Set Γ(Z, m.U i))).map ((m.y i ν).q₁.appLE _ _ (modV_le_preimage_fst m i ν)).hom

theorem quasiSeparated_model_cover [IsQuasiCompactSeparated X] (m : FibreModelData c ρ h a) (i : Fin m.M) (ν : m.N i) : IsQuasiCompactSeparated (m.y i ν).Y := by
  have := quasiSeparated_of_isAffineHom (c (m.x i ν)).p₁
  exact quasiSeparated_of_isPullback (m.y i ν).sq

theorem locallyOfFiniteType_model_cover (n : ℕ) [SmoothOfRelativeDimension n f] (m : FibreModelData c ρ h a) (i : Fin m.M) (ν : m.N i) : LocallyOfFiniteType (m.y i ν).g := by
  have := locallyOfFiniteType_of_smoothOfRelativeDimension f n
  exact locallyOfFiniteType_of_isPullback (m.y i ν).sq
end
end GenericPropertiesOfModels
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericPropertiesOfModels
section
variable {l : ℕ} {R : Type} [CommRing R] {X : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {𝒞 : Type} {c : 𝒞 → Cor l f ω}
  {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra S ℂ] [FaithfulSMul S ℂ] {ρ : R →+* S}
  {Z ZC : SmallScheme₂} {h : Z ⟶ Sp S} {a : Z ⟶ X} {hC : ZC ⟶ Sp ℂ} {eC : ZC ⟶ Z} {m : FibreModelData c ρ h a}

theorem nu_gen [IsQuasiCompactSeparated X] (n : ℕ) [SmoothOfRelativeDimension n f] (hF : FlatBaseChangeSections) (hL : GLe) (hR : IntegralityDescendsFromComplex)
    (FC : m.Fib (algebraMap S ℂ) hC eC) (OK : FC.BaseChangedFibreProperties) (i : Fin m.M) (ν : m.N i) :
    HoldsOnGenericFibres (m.y i ν).g fun _ _ Y' _ _ eY =>
      eY ⁻¹ᵁ (m.y i ν).Y.basicOpen (m.β₁ i ν) = eY ⁻¹ᵁ (m.y i ν).Y.basicOpen (m.β₂ i ν) ∧
      (∀ δ, δ ∉ (c (m.x i ν)).Δ' →
        eY ⁻¹ᵁ (m.y i ν).Y.basicOpen (m.β₁ i ν) ≤ eY ⁻¹ᵁ (m.y i ν).Y.basicOpen (modelActionDifference m i ν δ)) ∧
      ∀ x ∈ m.G i, ∀ (V' : Y'.Opens) (hV' : V' ≤ eY ⁻¹ᵁ modelInvertibleOpen m i ν),
        EtaleDuality.IsIntegralOverIdealPow ((modelBoundaryIdeal m i ν).map (eY.appLE _ V' hV').hom) 2
          (eY.appLE _ V' hV' ((m.y i ν).q₂.appLE _ _ (modV_le_preimage_snd m i ν) x)) := by
  classical
  have := quasiSeparated_model_cover m i ν
  have := locallyOfFiniteType_model_cover n m i ν
  obtain ⟨dC, hdC, -⟩ := OK.loc i
  have pbY := FC.sqY i ν
  have hV1 : (dC ν).V = FC.eY i ν ⁻¹ᵁ (m.y i ν).Y.basicOpen (m.β₁ i ν) := by
    rw [← (dC ν).e₁, (hdC ν).1, basicOpen_appLE_eq_preimage _ _ _ _ (FC.eY₁ i ν)]
  have hV2 : (dC ν).V = FC.eY i ν ⁻¹ᵁ (m.y i ν).Y.basicOpen (m.β₂ i ν) := by
    rw [← (dC ν).e₂, (hdC ν).2.1, basicOpen_appLE_eq_preimage _ _ _ _ (FC.eY₂ i ν)]
  have HE := eq_gen pbY hL _ _ (hV1.symm.trans hV2)
  have HF : ∀ δ, HoldsOnGenericFibres (m.y i ν).g fun _ _ _ _ _ eY => δ ∉ (c (m.x i ν)).Δ' →
      eY ⁻¹ᵁ (m.y i ν).Y.basicOpen (m.β₁ i ν) ≤ eY ⁻¹ᵁ (m.y i ν).Y.basicOpen (modelActionDifference m i ν δ) := by
    intro δ
    by_cases hδ : δ ∈ (c (m.x i ν)).Δ'
    · exact ⟨1, one_ne_zero, fun _ _ _ _ _ _ _ _ _ h => absurd hδ h⟩
    · have hu := (hdC ν).2.2 δ hδ _ rfl
      simp only [CorrespondenceBaseChange₃.actionOnPreimageFunctions] at hu
      rw [act_pull _ _ _ _ _ _ (FC.eYσ i ν δ) _
        (by rw [← Scheme.Hom.comp_preimage, (m.y i ν).σq]), unit_iff, Scheme.basicOpen_appLE] at hu
      refine holdsOnGenericFibres_mono (hL S _ _ _ _ _ pbY _ _ ?_) fun _ _ _ _ _ _ _ _ H _ => H
      rw [← hV1]
      exact hu.trans inf_le_right
  have HI : ∀ x ∈ m.G i, HoldsOnGenericFibres (m.y i ν).g fun _ _ Y' _ _ eY => ∀ (V' : Y'.Opens) (hV' : V' ≤ eY ⁻¹ᵁ modelInvertibleOpen m i ν),
      EtaleDuality.IsIntegralOverIdealPow ((modelBoundaryIdeal m i ν).map (eY.appLE _ V' hV').hom) 2
        (eY.appLE _ V' hV' ((m.y i ν).q₂.appLE _ _ (modV_le_preimage_snd m i ν) x)) := by
    intro x hx
    have hint := (dC ν).int _ (Finset.mem_image_of_mem (eC.app (m.U i)) hx)
    have hVC : (dC ν).V = FC.eY i ν ⁻¹ᵁ modelInvertibleOpen m i ν := by
      rw [modelInvertibleOpen, Scheme.Hom.preimage_inf, ← hV1, ← hV2, inf_idem]
    have hC' : EtaleDuality.IsIntegralOverIdealPow ((modelBoundaryIdeal m i ν).map ((FC.eY i ν).appLE _ _ hVC.le).hom) 2
        ((FC.eY i ν).appLE _ _ hVC.le ((m.y i ν).q₂.appLE _ _ (modV_le_preimage_snd m i ν) x)) := by
      rw [modelBoundaryIdeal, ideal_sq _ _ _ _ (FC.eY₁ i ν) _ _ _ (modV_le_preimage_fst m i ν) hVC.le (dC ν).le₁,
        elem_sq _ _ _ _ (FC.eY₂ i ν) _ _ _ (modV_le_preimage_snd m i ν) hVC.le (dC ν).le₂]
      exact hint
    exact int_gen pbY hF hR _ _ _ _ hVC hVC.le hC'
  exact holdsGenericallyOnBase_mono₂ (holdsGenericallyOnBase_and₂ HE (holdsGenericallyOnBase_and₂ (holdsGenericallyOnBase_forall_finite HF) (holdsGenericallyOnBase_forall_mem _ HI)))
    fun _ _ _ _ H Y' g' eY sq => ⟨H.1 Y' g' eY sq, fun δ hδ => H.2.1 δ Y' g' eY sq hδ,
      fun x hx => H.2.2 x hx Y' g' eY sq⟩
end
end GenericPropertiesOfModels
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericPropertiesOfModels
section
variable {l : ℕ} {R : Type} [CommRing R] {X : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {𝒞 : Type} {c : 𝒞 → Cor l f ω}
  {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra S ℂ] [FaithfulSMul S ℂ] {ρ : R →+* S}
  {Z ZC : SmallScheme₂} {h : Z ⟶ Sp S} {a : Z ⟶ X} {hC : ZC ⟶ Sp ℂ} {eC : ZC ⟶ Z} {m : FibreModelData c ρ h a}

theorem isPullback_complexFibre (FC : m.Fib (algebraMap S ℂ) hC eC) (sq : IsPullback a h f (specMapOfRingHom₂ ρ)) :
    IsPullback (eC ≫ a) hC f (specMapOfRingHom₂ ((algebraMap S ℂ).comp ρ)) := by
  have e : specMapOfRingHom₂ ((algebraMap S ℂ).comp ρ) = specMapOfRingHom₂ (algebraMap S ℂ) ≫ specMapOfRingHom₂ ρ := by
    unfold specMapOfRingHom₂; rw [CommRingCat.ofHom_comp, Spec.map_comp]
  rw [e]
  exact IsPullback.paste_horiz FC.sq sq

theorem vC_eq (FC : m.Fib (algebraMap S ℂ) hC eC) (i : Fin m.M) (ν : m.N i)
    (d : ChartLocalData (FC.y i ν) (eC ⁻¹ᵁ m.U i) (m.G' eC i))
    (h1 : d.β₁ = (FC.eY i ν).appLE _ _ (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, FC.eY₁])
      (m.β₁ i ν))
    (h2 : d.β₂ = (FC.eY i ν).appLE _ _ (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, FC.eY₂])
      (m.β₂ i ν)) : d.V = FC.eY i ν ⁻¹ᵁ modelInvertibleOpen m i ν := by
  have hV1 : d.V = FC.eY i ν ⁻¹ᵁ (m.y i ν).Y.basicOpen (m.β₁ i ν) := by
    rw [← d.e₁, h1, basicOpen_appLE_eq_preimage _ _ _ _ (FC.eY₁ i ν)]
  have hV2 : d.V = FC.eY i ν ⁻¹ᵁ (m.y i ν).Y.basicOpen (m.β₂ i ν) := by
    rw [← d.e₂, h2, basicOpen_appLE_eq_preimage _ _ _ _ (FC.eY₂ i ν)]
  rw [modelInvertibleOpen, Scheme.Hom.preimage_inf, ← hV1, ← hV2, inf_idem]

theorem model_fixed_points_over_boundary [IsQuasiCompactSeparated X] (n : ℕ) [SmoothOfRelativeDimension n f] (hI : SectionsCommuteWithGenericBaseChange) (hP : ChevalleyFixedPointsOverBoundary) (hG : GaloisCoverSectionInvariants) (hB : GaloisDataBaseChange)
    (sq : IsPullback a h f (specMapOfRingHom₂ ρ)) (FC : m.Fib (algebraMap S ℂ) hC eC) (OK : FC.BaseChangedFibreProperties) (i : Fin m.M) :
    HoldsGenericallyOnBase S fun κ _ φ => ∀ (Z' : SmallScheme₂) (h' : Z' ⟶ Sp κ) (e : Z' ⟶ Z), IsPullback e h' h (specMapOfRingHom₂ φ) →
      ∀ (Y' : m.N i → SmallScheme₂) (g' : ∀ ν, Y' ν ⟶ Sp κ) (eY : ∀ ν, Y' ν ⟶ (m.y i ν).Y),
      (∀ ν, IsPullback (eY ν) (g' ν) (m.y i ν).g (specMapOfRingHom₂ φ)) →
      ∀ (q₁' q₂' : ∀ ν, Y' ν ⟶ Z'), (∀ ν, q₁' ν ≫ h' = g' ν) → (∀ ν, q₂' ν ≫ h' = g' ν) →
      ∀ (_ : ∀ ν, eY ν ≫ (m.y i ν).q₁ = q₁' ν ≫ e) (_ : ∀ ν, eY ν ≫ (m.y i ν).q₂ = q₂' ν ≫ e)
        (V' : ∀ ν, (Y' ν).Opens),
      (∀ ν, eY ν ⁻¹ᵁ modelInvertibleOpen m i ν ≤ V' ν) → ∀ (m₁ : ∀ ν, V' ν ≤ q₁' ν ⁻¹ᵁ (e ⁻¹ᵁ m.U i))
        (m₂ : ∀ ν, V' ν ≤ q₂' ν ⁻¹ᵁ (e ⁻¹ᵁ m.U i)),
      ∀ χ : Γ(Z', e ⁻¹ᵁ m.U i) →+* κ, χ.comp (sectionsStructureHom h' _) = RingHom.id κ → (∀ x ∈ m.G i, χ (e.app _ x) = 0) →
      ∃ (ν : m.N i) (χ' : Γ(Y' ν, V' ν) →+* κ), χ'.comp ((q₁' ν).appLE _ _ (m₁ ν)).hom = χ ∧
        χ'.comp ((q₂' ν).appLE _ _ (m₂ ν)).hom = χ := by
  classical
  have : Finite (m.N i) := m.fin i
  have : IsQuasiCompactSeparated Z := quasiSeparated_of_isPullback sq
  have := locallyOfFiniteType_of_smoothOfRelativeDimension f n
  have : LocallyOfFiniteType h := locallyOfFiniteType_of_isPullback sq
  have : IsQuasiCompactSeparated ZC := quasiSeparated_of_isPullback FC.sq
  have hQY : ∀ ν, IsQuasiCompactSeparated (m.y i ν).Y := fun ν => quasiSeparated_model_cover m i ν
  have hLY : ∀ ν, LocallyOfFiniteType (m.y i ν).g := fun ν => locallyOfFiniteType_model_cover n m i ν
  have hQYC : ∀ ν, IsQuasiCompactSeparated (FC.y i ν).Y := fun ν => quasiSeparated_of_isPullback (FC.sqY i ν)
  obtain ⟨dC, hdC, ptsC⟩ := OK.loc i
  have hVC := fun ν => vC_eq FC i ν (dC ν) (hdC ν).1 (hdC ν).2.1
  have hW : ∀ ν, FC.eY i ν ⁻¹ᵁ modelInvertibleOpen m i ν = (FC.y i ν).Y.basicOpen (dC ν).β₁ := fun ν => by
    rw [(dC ν).e₁, hVC ν]
  have hBC := fun ν => hB l n R X f ω 𝒞 c (m.x i ν) ℂ ((algebraMap S ℂ).comp ρ) ZC hC (eC ≫ a) (FC.y i ν)
    (isPullback_complexFibre FC sq)
  have hfin : ∀ ν, IsFinite (FC.y i ν).q₁ := fun ν => MorphismProperty.of_isPullback (hBC ν).1 inferInstance
  have het : ∀ ν, Etale (FC.y i ν).q₁ := fun ν => MorphismProperty.of_isPullback (hBC ν).1 inferInstance
  have hsu : ∀ ν, Surjective (FC.y i ν).q₁ := fun ν =>
    MorphismProperty.of_isPullback (hBC ν).1 (c (m.x i ν)).surjective_fst₂
  have hsupU : (⨆ g ∈ m.G i, ZC.basicOpen (eC.app _ g)) = eC ⁻¹ᵁ m.U i := by
    have := OK.sup i; rw [FibreModelData.G', Finset.iSup_finset_image] at this; exact this
  have e1 : ∀ ν (x : Γ(Z, m.U i)), (FC.eY i ν).app (modelInvertibleOpen m i ν) ((m.y i ν).q₁.appLE _ _ (modV_le_preimage_fst m i ν) x) =
      (FC.y i ν).q₁.appLE _ _ (le_sq _ _ _ _ (FC.eY₁ i ν) (modV_le_preimage_fst m i ν)) (eC.app _ x) := fun ν x => by
    rw [Scheme.Hom.app_eq_appLE, elem_sq _ _ _ _ (FC.eY₁ i ν)]
  refine pts_gen FC.sq hI hP (m.U i) (m.G i) (fun g hg => OK.aff i _ (Finset.mem_image_of_mem _ hg)) hsupU
    (finiteType_of_eval_finite _ _ (OK.fin i)) (FC.sqY i) (fun ν => (m.y i ν).q₁) (fun ν => (m.y i ν).q₂)
    (fun ν => (m.y i ν).q₁h) (fun ν => (m.y i ν).q₂h) (modelInvertibleOpen m i) (modV_le_preimage_fst m i) (modV_le_preimage_snd m i)
    (fun ν => (m.G i).image fun x => (m.y i ν).q₁.appLE _ _ (modV_le_preimage_fst m i ν) x) ?_ ?_ ?_
    (fun ν => (FC.y i ν).q₁) (fun ν => (FC.y i ν).q₂) (FC.eY₁ i) (FC.eY₂ i) ?_
  · intro ν x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
    rw [e1]
    exact isAffineOpen_basicOpen_appLE _ _ _ _ (hW ν) _ _ (OK.aff i _ (Finset.mem_image_of_mem _ hg))
  · intro ν
    rw [Finset.iSup_finset_image]
    simp only [e1]
    have := iSup_basicOpen_appLE (FC.y i ν).q₁ _ _ (le_sq _ _ _ _ (FC.eY₁ i ν) (modV_le_preimage_fst m i ν)) (m.G' eC i) (OK.sup i)
    rw [FibreModelData.G', Finset.iSup_finset_image] at this
    exact this
  · intro ν
    exact finiteType_sections_basicOpen hG hC (FC.y i ν).g (FC.y i ν).q₁ (FC.y i ν).q₁h (FC.y i ν).σ (hBC ν).2.2.1 _ (m.G' eC i)
      ⟨OK.aff i, OK.sup i⟩ (finiteType_of_eval_finite _ _ (OK.fin i)) (dC ν).β₁ _ (hW ν)
  · intro χ hχ hG0
    obtain ⟨ν, χ', h1, h2⟩ := ptsC χ hχ (fun g' hg' => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'; exact hG0 g hg)
    refine ⟨ν, χ'.comp ((FC.y i ν).Y.presheaf.map (homOfLE (hVC ν).le).op).hom, ?_, ?_⟩
    · ext x
      simp only [RingHom.comp_apply]
      rw [appLE_res]
      exact congrArg (· x) h1
    · ext x
      simp only [RingHom.comp_apply]
      rw [appLE_res]
      exact congrArg (· x) h2

end
end GenericPropertiesOfModels
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GenericPropertiesOfModels
section
variable {l : ℕ} {R : Type} [CommRing R] {X : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {𝒞 : Type} {c : 𝒞 → Cor l f ω}
  {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra S ℂ] [FaithfulSMul S ℂ] {ρ : R →+* S}
  {Z ZC : SmallScheme₂} {h : Z ⟶ Sp S} {a : Z ⟶ X} {hC : ZC ⟶ Sp ℂ} {eC : ZC ⟶ Z} {m : FibreModelData c ρ h a}

theorem loc_gen [IsQuasiCompactSeparated X] (n : ℕ) [SmoothOfRelativeDimension n f] (hF : FlatBaseChangeSections) (hL : GLe) (hI : SectionsCommuteWithGenericBaseChange) (hR : IntegralityDescendsFromComplex)
    (hP : ChevalleyFixedPointsOverBoundary) (hG : GaloisCoverSectionInvariants) (hB : GaloisDataBaseChange) (sq : IsPullback a h f (specMapOfRingHom₂ ρ)) (FC : m.Fib (algebraMap S ℂ) hC eC)
    (OK : FC.BaseChangedFibreProperties) (i : Fin m.M) :
    HoldsGenericallyOnBase S fun κ _ φ => ∀ (Z' : SmallScheme₂) (h' : Z' ⟶ Sp κ) (e : Z' ⟶ Z) (F : m.Fib φ h' e),
      ∃ d : ∀ ν, ChartLocalData (F.y i ν) (e ⁻¹ᵁ m.U i) (m.G' e i),
      (∀ ν, (d ν).β₁ = (F.eY i ν).appLE _ _ (by
          rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₁]) (m.β₁ i ν) ∧
        (d ν).β₂ = (F.eY i ν).appLE _ _ (by
          rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₂]) (m.β₂ i ν) ∧
        ∀ δ, δ ∉ (c (m.x i ν)).Δ' → ∀ t' : Γ((F.y i ν).Y, (F.y i ν).q₁ ⁻¹ᵁ (e ⁻¹ᵁ m.U i)),
          t' = (F.eY i ν).appLE _ _ (by
            rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₁]) (m.t i ν δ) →
          IsUnit (restrictSection₂ (d ν).le₁ ((F.y i ν).actionOnPreimageFunctions (e ⁻¹ᵁ m.U i) δ t' - t'))) ∧
      ∀ χ : Γ(Z', e ⁻¹ᵁ m.U i) →+* κ, χ.comp (sectionsStructureHom h' _) = RingHom.id κ → (∀ g ∈ m.G' e i, χ g = 0) →
        ∃ (ν : m.N i) (χ' : Γ((F.y i ν).Y, (d ν).V) →+* κ),
          χ'.comp ((F.y i ν).q₁.appLE _ _ (d ν).le₁).hom = χ ∧
          χ'.comp ((F.y i ν).q₂.appLE _ _ (d ν).le₂).hom = χ := by
  classical
  have : Finite (m.N i) := m.fin i
  have Hnu := fun ν => nu_gen n hF hL hR FC OK i ν
  refine holdsGenericallyOnBase_mono₂ (holdsGenericallyOnBase_and₂ (model_fixed_points_over_boundary n hI hP hG hB sq FC OK i) (holdsGenericallyOnBase_forall_finite Hnu)) ?_
  intro κ _ _ φ H Z' h' e F
  have key : ∀ ν, ∃ d : ChartLocalData (F.y i ν) (e ⁻¹ᵁ m.U i) (m.G' e i),
      d.V = F.eY i ν ⁻¹ᵁ (m.y i ν).Y.basicOpen (m.β₁ i ν) ∧
      d.β₁ = (F.eY i ν).appLE _ _ (by
          rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₁]) (m.β₁ i ν) ∧
      d.β₂ = (F.eY i ν).appLE _ _ (by
          rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₂]) (m.β₂ i ν) ∧
      ∀ δ, δ ∉ (c (m.x i ν)).Δ' → ∀ t' : Γ((F.y i ν).Y, (F.y i ν).q₁ ⁻¹ᵁ (e ⁻¹ᵁ m.U i)),
        t' = (F.eY i ν).appLE _ _ (by
          rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₁]) (m.t i ν δ) →
        IsUnit (restrictSection₂ d.le₁ ((F.y i ν).actionOnPreimageFunctions (e ⁻¹ᵁ m.U i) δ t' - t')) := by
    intro ν
    obtain ⟨E, Fr, I⟩ := H.2 ν (F.y i ν).Y (F.y i ν).g (F.eY i ν) (F.sqY i ν)
    have b1 := basicOpen_appLE_eq_preimage (F.eY i ν) _ _ _ (F.eY₁ i ν) (m.U i) (by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₁]) (m.β₁ i ν)
    have b2 := basicOpen_appLE_eq_preimage (F.eY i ν) _ _ _ (F.eY₂ i ν) (m.U i) (by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₂]) (m.β₂ i ν)
    have hVm : F.eY i ν ⁻¹ᵁ modelInvertibleOpen m i ν = F.eY i ν ⁻¹ᵁ (m.y i ν).Y.basicOpen (m.β₁ i ν) := by
      rw [modelInvertibleOpen, Scheme.Hom.preimage_inf, ← E, inf_idem]
    have le₁ := (F.y i ν).Y.basicOpen_le ((F.eY i ν).appLE ((m.y i ν).q₁ ⁻¹ᵁ m.U i)
      ((F.y i ν).q₁ ⁻¹ᵁ (e ⁻¹ᵁ m.U i)) (by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₁]) (m.β₁ i ν))
    have le₂ := (b1.trans (E.trans b2.symm)).le.trans ((F.y i ν).Y.basicOpen_le _)
    have hfree : ∀ δ, δ ∉ (c (m.x i ν)).Δ' → IsUnit (restrictSection₂ le₁ ((F.y i ν).actionOnPreimageFunctions (e ⁻¹ᵁ m.U i) δ
        ((F.eY i ν).appLE ((m.y i ν).q₁ ⁻¹ᵁ m.U i) ((F.y i ν).q₁ ⁻¹ᵁ (e ⁻¹ᵁ m.U i))
          (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₁])
          (m.t i ν δ)) - (F.eY i ν).appLE ((m.y i ν).q₁ ⁻¹ᵁ m.U i) ((F.y i ν).q₁ ⁻¹ᵁ (e ⁻¹ᵁ m.U i)) (by
          rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₁]) (m.t i ν δ))) := by
      intro δ hδ
      simp only [CorrespondenceBaseChange₃.actionOnPreimageFunctions]
      rw [act_pull _ _ _ _ _ _ (F.eYσ i ν δ) _ (by rw [← Scheme.Hom.comp_preimage, (m.y i ν).σq]), unit_iff]
      exact (le_inf le₁ (b1.le.trans (Fr δ hδ))).trans (Scheme.basicOpen_appLE _ _ _ _ _).ge
    refine ⟨⟨_, le₁, le₂, _, _, rfl, b2.trans (E.symm.trans b1.symm), ?_, fun δ hδ => ⟨_, hfree δ hδ⟩⟩,
      b1, rfl, rfl, fun δ hδ t' ht' => ht' ▸ hfree δ hδ⟩
    intro g' hg'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hg'
    have := I x hx _ (b1.le.trans hVm.ge)
    rw [modelBoundaryIdeal, ideal_sq _ _ _ _ (F.eY₁ i ν) _ _ _ (modV_le_preimage_fst m i ν) _ le₁,
      elem_sq _ _ _ _ (F.eY₂ i ν) _ _ _ (modV_le_preimage_snd m i ν) _ le₂] at this
    exact this
  choose d hdV hd1 hd2 hdf using key
  refine ⟨d, fun ν => ⟨hd1 ν, hd2 ν, hdf ν⟩, fun χ hχ hG0 => ?_⟩
  exact H.1 Z' h' e F.sq (fun ν => (F.y i ν).Y) (fun ν => (F.y i ν).g) (F.eY i) (F.sqY i)
    (fun ν => (F.y i ν).q₁) (fun ν => (F.y i ν).q₂) (fun ν => (F.y i ν).q₁h) (fun ν => (F.y i ν).q₂h)
    (F.eY₁ i) (F.eY₂ i) (fun ν => (d ν).V)
    (fun ν => by rw [hdV ν, modelInvertibleOpen, Scheme.Hom.preimage_inf]; exact inf_le_left)
    (fun ν => (d ν).le₁) (fun ν => (d ν).le₂) χ hχ (fun x hx => hG0 _ (Finset.mem_image_of_mem _ hx))
end
end GenericPropertiesOfModels
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification

theorem fibreConditionIsGeneric_of (hF : FlatBaseChangeSections) (hL : GLe) (hA : AffineOpenOnGenericFibres) (hI : SectionsCommuteWithGenericBaseChange) (hR : IntegralityDescendsFromComplex) (hP : ChevalleyFixedPointsOverBoundary) (hG : GaloisCoverSectionInvariants)
    (hB : GaloisDataBaseChange) : FibreConditionIsGeneric := by
  intro l n R _ X _ f _ ω 𝒞 c S _ _ _ _ _ ρ Z ZC h a hC eC m FC sq OK
  classical
  have : IsQuasiCompactSeparated Z := GenericPropertiesOfModels.quasiSeparated_of_isPullback sq
  have := GenericPropertiesOfModels.locallyOfFiniteType_of_smoothOfRelativeDimension f n
  have : LocallyOfFiniteType h := GenericPropertiesOfModels.locallyOfFiniteType_of_isPullback sq
  have pb := FC.sq
  have hsupU : ∀ i, (⨆ g ∈ m.G i, ZC.basicOpen (eC.app _ g)) = eC ⁻¹ᵁ m.U i := fun i => by
    have := OK.sup i; rw [FibreModelData.G', Finset.iSup_finset_image] at this; exact this
  have Hcov := GenericPropertiesOfModels.cov_gen pb hL m.U OK.cov
  have Hfin := fun i => GenericPropertiesOfModels.fin_gen pb hI hR (m.U i) (m.G i) m.M (m.r i)
    (fun g hg => OK.aff i _ (Finset.mem_image_of_mem _ hg)) (hsupU i) (OK.fin i)
  have AffineLeaf := fun i g (hg : g ∈ m.G i) => GenericPropertiesOfModels.aff_gen pb hA _ g (OK.aff i _ (Finset.mem_image_of_mem _ hg))
  have Hsup := fun i => GenericPropertiesOfModels.sup_gen pb hL (m.U i) _ (GenericPropertiesOfModels.sup_le_U _ (m.G i))
    ((GenericPropertiesOfModels.sup_img eC _ _).symm.trans (OK.sup i))
  have Hloc := fun i => GenericPropertiesOfModels.loc_gen n hF hL hI hR hP hG hB sq FC OK i
  obtain ⟨s, hs, H⟩ := GenericPropertiesOfModels.holdsGenericallyOnBase_and₂ Hcov (GenericPropertiesOfModels.holdsGenericallyOnBase_forall_finite fun i => GenericPropertiesOfModels.holdsGenericallyOnBase_and₂ (Hfin i)
    (GenericPropertiesOfModels.holdsGenericallyOnBase_and₂ (GenericPropertiesOfModels.holdsGenericallyOnBase_forall_mem _ (AffineLeaf i)) (GenericPropertiesOfModels.holdsGenericallyOnBase_and₂ (Hsup i) (Hloc i))))
  refine ⟨s, hs, fun κ _ _ φ hφ Z' h' e F => ?_⟩
  have H' := H κ φ hφ
  refine ⟨H'.1 Z' h' e F.sq, fun i => (H'.2 i).1 Z' h' e F.sq, ?_, ?_, fun i => (H'.2 i).2.2.2 Z' h' e F⟩
  · intro i g hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hg
    exact (H'.2 i).2.1 x hx Z' h' e F.sq
  · intro i
    rw [FibreModelData.G', GenericPropertiesOfModels.sup_img]
    exact (H'.2 i).2.2.1 Z' h' e F.sq

end UniformisedCompactification
end
end
