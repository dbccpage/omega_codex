import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace EtaleDuality
namespace FiniteSupportSheaves
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem vanishesOn_single_iff {T : Set X} {F : Sh Λ X} : VanOn ((singleTerm₂ Λ X).obj F) T ↔ ∀ y : GPt X, y.pt ∈ T → IsZero ((pb Λ y.x).obj F) :=
  ⟨fun h y hy => isZero_pullback_of_isZero_derivedPullback_single y.x (h y hy), fun h y hy =>
    ((singleTerm₂ Λ _).map_isZero (h y hy)).of_iso (((pb Λ y.x).mapDerivedCategorySingleFunctor 0).app F)⟩

theorem van_of_mono {T : Set X} {F G : Sh Λ X} (a : F ⟶ G) [Mono a] (h : VanOn ((singleTerm₂ Λ X).obj G) T) :
    VanOn ((singleTerm₂ Λ X).obj F) T := by
  rw [vanishesOn_single_iff] at h ⊢
  intro y hy
  have : Mono ((pb Λ y.x).map a) := inferInstance
  exact (h y hy).of_mono ((pb Λ y.x).map a)

theorem van_of_epi {T : Set X} {F G : Sh Λ X} (a : F ⟶ G) [Epi a] (h : VanOn ((singleTerm₂ Λ X).obj F) T) :
    VanOn ((singleTerm₂ Λ X).obj G) T := by
  rw [vanishesOn_single_iff] at h ⊢
  intro y hy
  have : Epi ((pb Λ y.x).map a) := inferInstance
  exact (h y hy).of_epi ((pb Λ y.x).map a)

theorem exists_fin {κ : Type} [Field κ] (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (S : Set X) (hS : S.Finite)
    (hc : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∃ (Z : SmallScheme₂) (i : Z ⟶ X) (_ : IsClosedImmersion i) (g : Z ⟶ Sp κ) (_ : IsFinite g), Set.range i = S := by
  have hcl : IsClosed S := by
    have := hS.isClosed_biUnion hc
    rwa [Set.biUnion_of_singleton] at this
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨S, hcl⟩
  have hr : Set.range I.subschemeι = S := by
    simp [I]
  have hfin : Finite I.subscheme := by
    have hinj : Function.Injective I.subschemeι := I.subschemeι.isEmbedding.injective
    have h2 : (Set.range I.subschemeι).Finite := hr ▸ hS
    have h3 : Finite (Set.range I.subschemeι) := h2
    exact Finite.of_injective (Set.rangeFactorization I.subschemeι) fun a b h => hinj
      (show I.subschemeι a = I.subschemeι b from congrArg (fun t : Set.range I.subschemeι => t.1) h)
  have : QuasiCompact (I.subschemeι ≫ f) := quasiCompact_of_compactSpace _
  have : LocallyQuasiFinite (I.subschemeι ≫ f) := .of_finite_preimage_singleton _ fun x => Set.toFinite _
  exact ⟨I.subscheme, I.subschemeι, inferInstance, I.subschemeι ≫ f, IsFinite.of_locallyQuasiFinite _, hr⟩

variable {κ : Type} [Field κ] [IsAlgClosed κ] {Z : SmallScheme₂} (i : Z ⟶ X) [IsClosedImmersion i] (g : Z ⟶ Sp κ) [IsFinite g]

include g in
theorem subsingleton_cohomology_of_finite_support₂ {G : Sh Λ X} (hv : VanOn ((singleTerm₂ Λ X).obj G) (Set.range i)ᶜ) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj G) n) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact subsingleton_cohomology_of_isGE _ 0 n h
  · exact subsingleton_cohomology_of_finite_support i g _ hv n h

include g in
theorem fin_zero {G : Sh Λ X} (hv : VanOn ((singleTerm₂ Λ X).obj G) (Set.range i)ᶜ) (h0 : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj G) 0)) :
    IsZero G := by
  set R := (singleTerm₂ Λ X).obj G with hR
  have hp : (DerivedArrowOver.cartesianArrow i R).IsPush := (DerivedArrowOver.cart_isCartesianOfDegree i R).isPush_closed hv
  have h1 : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ i).obj R) 0) := (hp.acyc 0 0 (by omega)).2.subsingleton
  have h2 := (HH_finite_scheme_bijective_points g ((derivedEtalePullback Λ i).obj R) 0).2
  have h3 : Subsingleton (∀ x : {x : Sp κ ⟶ Z // x ≫ g = 𝟙 _}, EtaleHypercohomology ((derivedEtalePullback Λ x.1).obj ((derivedEtalePullback Λ i).obj R)) 0) :=
    h2.2.subsingleton
  have h4 : IsZero ((derivedEtalePullback Λ i).obj R) := by
    refine isZero_of_closed g _ fun x hx => ?_
    rw [isZero_iff_hypercohomology]
    intro n
    by_cases hn : n = 0
    · subst hn
      classical
      refine ⟨fun a b => ?_⟩
      have := congrFun (h3.elim (Function.update 0 (⟨x, hx⟩ : {x : Sp κ ⟶ Z // x ≫ g = 𝟙 _}) a)
        (Function.update 0 (⟨x, hx⟩ : {x : Sp κ ⟶ Z // x ≫ g = 𝟙 _}) b)) ⟨x, hx⟩
      simpa using this
    · rcases lt_or_gt_of_ne hn with h | h
      · exact (isGE_iff_hypercohomology _ 0).1 inferInstance n h
      · exact (isLE_iff_hypercohomology _ 0).1 inferInstance n h
  have h5 : VanOn R Set.univ := fun y _ => by
    by_cases hy : y.pt ∈ Set.range i
    · obtain ⟨y', hy'⟩ := lift_closed4j y.x hy
      exact ((derivedEtalePullback Λ y').map_isZero h4).of_iso ((derivedPullbackCompIso Λ y' i y.x hy').app R).symm
    · exact hv y hy
  exact isZero_of_isZero_single_obj (isZero_of_vanOn_univ h5)
end FiniteSupportSheaves
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace EtaleDuality
namespace SkyscraperSections
open FiniteSupportSheaves
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem gamma_inj {F G : Sh Λ X} (a : F ⟶ G) [Mono a] : Function.Injective ((Γ' Λ X).map a) := by
  have : (Γ' Λ X).IsRightAdjoint := (cstAdj Λ X).isRightAdjoint
  have : Mono ((Γ' Λ X).map a) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

theorem gamma_surj {J : Type} [SmallCategory J] [IsFiltered J] [IsQuasiCompactSeparated X] (E : J ⥤ Sh Λ X) (c : Cocone E) (hc : IsColimit c)
    (t : (Γ' Λ X).obj c.pt) : ∃ (j : J) (y : (Γ' Λ X).obj (E.obj j)), (Γ' Λ X).map (c.ι.app j) y = t := by
  obtain ⟨j, y, hy⟩ := colim_surj E c hc 0 ((h0Equiv _).symm t)
  refine ⟨j, h0Equiv _ y, ?_⟩
  rw [← h0Equiv_map, hy]
  exact (h0Equiv c.pt).apply_symm_apply t

theorem h0_sub {G : Sh Λ X} (h : Subsingleton ((Γ' Λ X).obj G)) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj G) 0) :=
  (h0Equiv G).toEquiv.subsingleton

theorem lift_sec {S : ShortComplex (Sh Λ X)} (hS : S.ShortExact) (h1 : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj S.X₁) 1))
    (t : (Γ' Λ X).obj S.X₃) : ∃ y : (Γ' Λ X).obj S.X₂, (Γ' Λ X).map S.g y = t := by
  let T := Tri.ofSES hS
  obtain ⟨y, hy⟩ := T.ex₃ 0 1 (by omega) (done Λ X) ((h0Equiv _).symm t) (h1.elim _ _)
  refine ⟨h0Equiv _ y, ?_⟩
  rw [← h0Equiv_map, DerivedArrowOver.act_id_map _ _ (by omega : (0:ℤ) + 0 = 0)]
  have : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map S.g)).comp y (𝟙 X) 0 = (h0Equiv _).symm t := hy
  rw [this, LinearEquiv.apply_symm_apply]
end SkyscraperSections
open SkyscraperSections FiniteSupportSheaves
variable {Λ : Type} [Field Λ]

theorem closedPointSupport_of_union_of_spread (hU : StUnion Λ) (hB : StBasic Λ) (hC : ConstructibleComplexCalculus Λ) (_hN : ConstructibleIffNoetherian Λ) (hP : StSpread Λ) : ClosedPointSupportedSheaves Λ := by
  intro κ _ _ X _ f _ Q hQ
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  obtain ⟨J, _, _, E, ι, ⟨hc⟩, hE⟩ := hU Q
  let c : Cocone E := Cocone.mk Q ι
  let e : ∀ j, E.obj j ⟶ Q := fun j => ι.app j
  have hm : ∀ j, Mono (e j) := fun j => (hE j).2
  have hfin : ∀ j, ∃ (Z : SmallScheme₂) (i : Z ⟶ X) (_ : IsClosedImmersion i) (g : Z ⟶ Sp κ) (_ : IsFinite g),
      VanOn ((singleTerm₂ Λ X).obj (E.obj j)) (Set.range i)ᶜ := fun j => by
    have hv := van_of_mono (e j) hQ
    obtain ⟨S, hS, hcl, hvS⟩ := (hP _ ((hC.singleTerm₂ _).2 (hE j).1)).2 hv
    obtain ⟨Z, i, hi, g, hg, hr⟩ := exists_fin f S hS hcl
    exact ⟨Z, i, hi, g, hg, hr ▸ hvS⟩
  refine ⟨fun n hn => sub_of_all_zero fun x => ?_, fun hf => ?_, fun h0 => ?_⟩
  · obtain ⟨j, y, rfl⟩ := colim_surj E c hc n x
    obtain ⟨Z, i, _, g, _, hv⟩ := hfin j
    have := subsingleton_cohomology_of_finite_support₂ i g hv n hn
    rw [Subsingleton.elim y 0, DerivedArrowOver.act_id_map _ _ (by omega : (0:ℤ) + n = n), DerivedArrowOver.comp_zero]
  · have hfΓ : Finite ((Γ' Λ X).obj Q) := Finite.of_equiv _ (h0Equiv Q).toEquiv
    have := Fintype.ofFinite ((Γ' Λ X).obj Q)
    classical
    choose jt yt hyt using gamma_surj E c hc
    obtain ⟨j0, hj0⟩ := IsFiltered.sup_objs_exists (Finset.univ.image jt)
    have hsurj : ∀ t, ∃ z : (Γ' Λ X).obj (E.obj j0), (Γ' Λ X).map (e j0) z = t := fun t => by
      obtain ⟨m⟩ := hj0 (Finset.mem_image_of_mem jt (Finset.mem_univ t))
      refine ⟨(Γ' Λ X).map (E.map m) (yt t), ?_⟩
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      have hw : E.map m ≫ e j0 = e (jt t) := c.w m
      rw [hw]
      exact hyt t
    have key : ∀ (j1 : J) (m : j0 ⟶ j1), Mono (E.map m) ∧ Epi (E.map m) := fun j1 m => by
      have hw : E.map m ≫ e j1 = e j0 := c.w m
      have hmono : Mono (E.map m) := by
        have := hm j0
        exact mono_of_mono_fac hw
      refine ⟨hmono, ?_⟩
      obtain ⟨Z, i, _, g, _, hv⟩ := hfin j1
      obtain ⟨Z₀, i₀, _, g₀, _, hv₀⟩ := hfin j0
      let S : ShortComplex (Sh Λ X) := ShortComplex.mk (E.map m) (cokernel.π (E.map m)) (cokernel.condition _)
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
      have h1 := subsingleton_cohomology_of_finite_support₂ i₀ g₀ hv₀ 1 one_ne_zero
      have hsub : Subsingleton ((Γ' Λ X).obj (cokernel (E.map m))) := by
        refine sub_of_all_zero fun t => ?_
        obtain ⟨y, rfl⟩ := lift_sec hS h1 t
        obtain ⟨z, hz⟩ := hsurj ((Γ' Λ X).map (e j1) y)
        have hy : y = (Γ' Λ X).map (E.map m) z := by
          have := hm j1
          apply gamma_inj (e j1)
          rw [← hz, ← ConcreteCategory.comp_apply, ← Functor.map_comp, hw]
        have h0 : E.map m ≫ S.g = 0 := S.zero
        rw [hy, ← ConcreteCategory.comp_apply, ← Functor.map_comp, h0, Functor.map_zero]
        rfl
      have hz : IsZero (cokernel (E.map m)) := fin_zero i g (van_of_epi (cokernel.π _) hv) (h0_sub hsub)
      exact Preadditive.epi_of_cokernel_zero (hz.eq_of_tgt _ _)
    have hepi : Epi (e j0) := by
      refine Preadditive.epi_of_cancel_zero _ fun {T} g hg => ?_
      refine hc.hom_ext fun j => ?_
      obtain ⟨h₁, h₂⟩ := key _ (IsFiltered.rightToMax j j0)
      have hk : e (IsFiltered.max j j0) ≫ g = 0 := by
        rw [← cancel_epi (E.map (IsFiltered.rightToMax j j0)), comp_zero, ← Category.assoc]
        have hw : E.map (IsFiltered.rightToMax j j0) ≫ e _ = e j0 := c.w _
        rw [hw, hg]
      have hw : E.map (IsFiltered.leftToMax j j0) ≫ e _ = e j := c.w _
      change e j ≫ g = e j ≫ 0
      rw [← hw, Category.assoc, hk, comp_zero, comp_zero]
    exact hB.1 (e j0) (hE j0).1
  · have hsQ : Subsingleton ((Γ' Λ X).obj Q) := (h0Equiv Q).symm.toEquiv.subsingleton
    have hz : ∀ j, IsZero (E.obj j) := fun j => by
      obtain ⟨Z, i, _, g, _, hv⟩ := hfin j
      have := hm j
      exact fin_zero i g hv (h0_sub (gamma_inj (e j)).subsingleton)
    rw [IsZero.iff_id_eq_zero]
    exact hc.hom_ext fun j => (hz j).eq_of_src _ _
end EtaleDuality
end
end
