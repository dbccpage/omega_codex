import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.FlatComponentsPreimage
import Gln.AlgebraicGeometry.Resolution.Descent.FlatTopology
import Gln.AlgebraicGeometry.Resolution.ForMathlib.KerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

theorem comap_iSup_finset {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (s : Finset ι)
    (F : ι → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ := by simp
    have h2 : (⨆ i ∈ (∅ : Finset ι), (F i).comap f) = ⊥ := by simp
    rw [h1, h2]
    rw [Scheme.IdealSheafData.comap_bot]
  · intro a t _ ih
    rw [Finset.iSup_insert, Finset.iSup_insert,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_sup, ih]

private theorem comap_iSup_finset_fin {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : Finset (Fin n)) (F : Fin n → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f :=
  (Scheme.IdealSheafData.map_gc f).l_iSup₂

private theorem pullbackGen_boundary_get (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin T.boundary.length) :
    (T.pullbackGen Y k' q g).boundary.get (pullbackGenIndex T Y k' q g j)
      = (T.boundary.get j).comap g := by
  have h : (T.pullbackGen Y k' q g).boundary.get (pullbackGenIndex T Y k' q g j)
      = (T.boundary.map fun D => D.comap g).get
          (Fin.cast (MarkedTriple.pullbackGen_boundary_length T Y k' q g).symm j) := rfl
  rw [h]
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

theorem interIdeal_pullbackGen (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    interIdeal (T.pullbackGen Y k' q g).boundary (J.image (pullbackGenIndex T Y k' q g)) =
      (interIdeal T.boundary J).comap g := by
  rw [interIdeal_eq, interIdeal_eq, comap_iSup_finset_fin]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j' => iSup_le fun hj' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [pullbackGen_boundary_get]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rw [← pullbackGen_boundary_get T Y k' q g j]
    exact le_iSup_of_le (pullbackGenIndex T Y k' q g j)
      (le_iSup_of_le (Finset.mem_image_of_mem _ hj) le_rfl)

theorem support_interIdeal_pullbackGen (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    (↑(interIdeal (T.pullbackGen Y k' q g).boundary
          (J.image (pullbackGenIndex T Y k' q g))).support :
        Set ↥(T.pullbackGen Y k' q g).scheme) =
      ⇑g ⁻¹' (↑(interIdeal T.boundary J).support : Set ↥T.scheme) := by
  have h : interIdeal (T.pullbackGen Y k' q g).boundary (J.image (pullbackGenIndex T Y k' q g))
      = (interIdeal T.boundary J).comap g := interIdeal_pullbackGen T Y k' q g J
  have h2 : (↑((interIdeal T.boundary J).comap g).support : Set ↥Y)
      = ⇑g ⁻¹' (↑(interIdeal T.boundary J).support : Set ↥T.scheme) :=
    support_comap g (interIdeal T.boundary J)
  rw [h]
  exact h2

theorem mem_components_pullbackGen_iff (T : MarkedTriple.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y) :
    C' ∈ components (T.pullbackGen Y k' q g).boundary (J.image (pullbackGenIndex T Y k' q g)) ↔
      IsComponentOf C' (⇑g ⁻¹' (↑(interIdeal T.boundary J).support : Set ↥T.scheme)) := by
  have h1 := mem_components_iff (T.pullbackGen Y k' q g).boundary
      (J.image (pullbackGenIndex T Y k' q g)) C'
  rw [support_interIdeal_pullbackGen T Y k' q g J] at h1
  exact h1

theorem IsComponentOf.isClosed {Y : Scheme.{u}} {C S : Set ↥Y} (h : IsComponentOf C S)
    (hS : IsClosed S) : IsClosed C := by
  have h' : IsIrreducible C ∧ C ⊆ S ∧
      ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C := h
  obtain ⟨hirr, hCS, hmax⟩ := h'
  have hcl : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hCS)
  exact closure_eq_iff_isClosed.mp hcl

theorem IsComponentOf.exists_isGenericPoint {Y : Scheme.{u}} {C S : Set ↥Y}
    (h : IsComponentOf C S) (hS : IsClosed S) :
    ∃ ξ : ↥Y, IsGenericPoint ξ C := by
  obtain ⟨hirr, hsub, hmax⟩ := h
  have hcl : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hsub)
  have hCclosed : IsClosed C := closure_eq_iff_isClosed.mp hcl
  exact QuasiSober.sober hirr hCclosed

private theorem isPreirreducible_sUnion_of_isChain {α : Type u} [TopologicalSpace α]
    (c : Set (Set α)) (hcc : IsChain (· ⊆ ·) c)
    (hirr : ∀ t ∈ c, IsPreirreducible t) : IsPreirreducible (⋃₀ c) := by
  intro u v hu hv hxne hyne
  obtain ⟨x, hxU, hxu⟩ := hxne
  obtain ⟨y, hyU, hyv⟩ := hyne
  obtain ⟨t₁, ht₁c, hxt₁⟩ := Set.mem_sUnion.mp hxU
  obtain ⟨t₂, ht₂c, hyt₂⟩ := Set.mem_sUnion.mp hyU
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · obtain ⟨z, hzt, hzuv⟩ := hirr t₁ ht₁c u v hu hv ⟨x, hxt₁, hxu⟩ ⟨y, hyt₂, hyv⟩
    exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, ht₁c, hzt⟩, hzuv⟩
  · rcases hcc ht₁c ht₂c hne with h | h
    · obtain ⟨z, hzt, hzuv⟩ := hirr t₂ ht₂c u v hu hv ⟨x, h hxt₁, hxu⟩ ⟨y, hyt₂, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₂, ht₂c, hzt⟩, hzuv⟩
    · obtain ⟨z, hzt, hzuv⟩ := hirr t₁ ht₁c u v hu hv ⟨x, hxt₁, hxu⟩ ⟨y, h hyt₂, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, ht₁c, hzt⟩, hzuv⟩

theorem exists_isComponentOf {Y : Scheme.{u}} (S A : Set ↥Y) (hA : IsIrreducible A)
    (hAS : A ⊆ S) :
    ∃ C : Set ↥Y, IsComponentOf C S ∧ A ⊆ C := by
  have hchain : ∀ c ⊆ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hcc hcn
    obtain ⟨t, htc⟩ := hcn
    have hne : (⋃₀ c).Nonempty := by
      obtain ⟨x, hx⟩ := (hcS htc).1.1
      exact ⟨x, Set.mem_sUnion.mpr ⟨t, htc, hx⟩⟩
    refine ⟨⋃₀ c, ⟨⟨hne, isPreirreducible_sUnion_of_isChain c hcc
        fun s hs => (hcS hs).1.2⟩, Set.sUnion_subset fun s hs => (hcS hs).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨C, hAC, hmax⟩ :=
    zorn_subset_nonempty {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S} hchain A ⟨hA, hAS⟩
  have hmem : IsIrreducible C ∧ C ⊆ S := hmax.1
  refine ⟨C, ⟨hmem.1, hmem.2, ?_⟩, hAC⟩
  intro C' hC' hCC' hC'S
  exact subset_antisymm (hmax.2 ⟨hC', hC'S⟩ hCC') hCC'

theorem IsComponentOf.closure_image_genericPoint {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C' : Set ↥Y}
    (hC' : IsComponentOf C' (⇑g ⁻¹' S)) {ξ' : ↥Y} (hξ' : IsGenericPoint ξ' C') :
    IsComponentOf (closure {g ξ'}) S ∧ Set.MapsTo (⇑g) C' (closure {g ξ'}) := by
  have hC'unf : IsIrreducible C' ∧ C' ⊆ ⇑g ⁻¹' S ∧
      ∀ D : Set ↥Y, IsIrreducible D → C' ⊆ D → D ⊆ ⇑g ⁻¹' S → D = C' := hC'
  obtain ⟨-, hsub, hmax⟩ := hC'unf
  have hξ'eq : closure ({ξ'} : Set ↥Y) = C' := hξ'
  have hcont : Continuous (fun y : ↥Y => g y) := g.continuous
  have himg : ∀ z w : ↥Y, z ∈ closure ({w} : Set ↥Y) → g z ∈ closure ({g w} : Set ↥X) := by
    intro z w hz
    have h2 : (fun y : ↥Y => g y) '' closure ({w} : Set ↥Y)
        ⊆ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) :=
      image_closure_subset_closure_image hcont
    have h3 : g z ∈ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) := h2 ⟨z, hz, rfl⟩
    rwa [Set.image_singleton] at h3
  have hξ'mem : ξ' ∈ C' := by
    rw [← hξ'eq]
    exact subset_closure rfl
  have hgS : g ξ' ∈ S := hsub hξ'mem
  have hDsub : closure ({g ξ'} : Set ↥X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hgS)
  have hDiscreteSeriesFourierCoeff : IsIrreducible (closure ({g ξ'} : Set ↥X)) := isIrreducible_singleton.closure
  have hmaps : Set.MapsTo (⇑g) C' (closure ({g ξ'} : Set ↥X)) := by
    intro y hy
    refine himg y ξ' ?_
    rw [hξ'eq]
    exact hy
  have hfinal : IsIrreducible (closure ({g ξ'} : Set ↥X)) ∧
      closure ({g ξ'} : Set ↥X) ⊆ S ∧
      ∀ E : Set ↥X, IsIrreducible E → closure ({g ξ'} : Set ↥X) ⊆ E → E ⊆ S →
        E = closure ({g ξ'} : Set ↥X) := by
    refine ⟨hDiscreteSeriesFourierCoeff, hDsub, ?_⟩
    intro E hE hDE hES
    obtain ⟨η, hη⟩ := QuasiSober.sober hE.closure (isClosed_closure (s := E))
    have hηeq : closure ({η} : Set ↥X) = closure E := hη
    have hgξ'E : g ξ' ∈ E := hDE (subset_closure rfl)
    have hspec0 : (η : ↥X) ⤳ g ξ' := by
      refine specializes_iff_mem_closure.mpr ?_
      rw [hηeq]
      exact subset_closure hgξ'E
    obtain ⟨ξ'', hspec, hgη⟩ := hg hspec0
    have hgη' : g ξ'' = η := hgη
    have hspec' : ξ' ∈ closure ({ξ''} : Set ↥Y) := specializes_iff_mem_closure.mp hspec
    have hclE : closure E ⊆ S := hS.closure_subset_iff.mpr hES
    have hsub2 : closure ({ξ''} : Set ↥Y) ⊆ ⇑g ⁻¹' S := by
      intro z hz
      have h3 : g z ∈ closure ({g ξ''} : Set ↥X) := himg z ξ'' hz
      rw [hgη', hηeq] at h3
      exact hclE h3
    have hsub3 : C' ⊆ closure ({ξ''} : Set ↥Y) := by
      rw [← hξ'eq]
      exact closure_minimal (Set.singleton_subset_iff.mpr hspec') isClosed_closure
    have heq : closure ({ξ''} : Set ↥Y) = C' :=
      hmax (closure ({ξ''} : Set ↥Y)) isIrreducible_singleton.closure hsub3 hsub2
    have hξ''mem : ξ'' ∈ C' := by
      rw [← heq]
      exact subset_closure rfl
    have hηmem : η ∈ closure ({g ξ'} : Set ↥X) := by
      have h4 := hmaps hξ''mem
      rwa [hgη'] at h4
    have hZsub : closure E ⊆ closure ({g ξ'} : Set ↥X) := by
      rw [← hηeq]
      exact closure_minimal (Set.singleton_subset_iff.mpr hηmem) isClosed_closure
    exact Set.Subset.antisymm (Set.Subset.trans subset_closure hZsub) hDE
  exact ⟨hfinal, hmaps⟩

theorem exists_isComponentOf_preimage {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C : Set ↥X}
    (hC : IsComponentOf C S) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' : Set ↥Y, IsComponentOf C' (⇑g ⁻¹' S) ∧ y ∈ C' ∧ Set.MapsTo (⇑g) C' C ∧
      ∀ (ξ' : ↥Y) (ξ : ↥X), IsGenericPoint ξ' C' → IsGenericPoint ξ C → g ξ' = ξ := by
  classical
  have hcont : Continuous (⇑g : ↥Y → ↥X) := g.continuous
  have hSY : IsClosed (⇑g ⁻¹' S) := IsClosed.preimage hcont hS
  obtain ⟨ξ, hξ⟩ := IsComponentOf.exists_isGenericPoint hC hS
  have hξeq : closure ({ξ} : Set ↥X) = C := hξ
  obtain ⟨-, hCS, hCmax⟩ := hC
  have hmemC : g y ∈ closure ({ξ} : Set ↥X) := by
    rw [hξeq]; exact hy
  have hspec : ξ ⤳ g y := specializes_iff_mem_closure.mpr hmemC
  obtain ⟨y₀, hy₀spec, hy₀eq⟩ := hg hspec
  have hgy₀ : g y₀ = ξ := hy₀eq
  have hymem : y ∈ closure ({y₀} : Set ↥Y) := specializes_iff_mem_closure.mp hy₀spec
  have hξC : ξ ∈ C := by
    have h0 : ξ ∈ ({ξ} : Set ↥X) := Set.mem_singleton_iff.mpr rfl
    have h1 := subset_closure h0
    rwa [hξeq] at h1
  have hy₀S : y₀ ∈ ⇑g ⁻¹' S := by
    have h2 : g y₀ ∈ S := by rw [hgy₀]; exact hCS hξC
    exact h2
  have hsub : closure ({y₀} : Set ↥Y) ⊆ ⇑g ⁻¹' S :=
    closure_minimal (Set.singleton_subset_iff.mpr hy₀S) hSY
  obtain ⟨C', hC', hAC'⟩ :=
    exists_isComponentOf (⇑g ⁻¹' S) (closure ({y₀} : Set ↥Y))
      (IsIrreducible.closure isIrreducible_singleton) hsub
  have hy₀C' : y₀ ∈ C' := by
    have h3 : y₀ ∈ ({y₀} : Set ↥Y) := Set.mem_singleton_iff.mpr rfl
    exact hAC' (subset_closure h3)
  have key : ∀ ζ : ↥Y, IsGenericPoint ζ C' → closure ({g ζ} : Set ↥X) = C := by
    intro ζ hζ
    obtain ⟨hcomp, -⟩ := IsComponentOf.closure_image_genericPoint g hg hS hC' hζ
    obtain ⟨hirr2, hsub2, -⟩ := hcomp
    have hζeq : closure ({ζ} : Set ↥Y) = C' := hζ
    have h4 : y₀ ∈ closure ({ζ} : Set ↥Y) := by rw [hζeq]; exact hy₀C'
    have h6 := image_closure_subset_closure_image hcont (Set.mem_image_of_mem (⇑g) h4)
    rw [Set.image_singleton] at h6
    rw [hgy₀] at h6
    have hCsub : C ⊆ closure ({g ζ} : Set ↥X) := by
      rw [← hξeq]
      exact closure_minimal (Set.singleton_subset_iff.mpr h6) isClosed_closure
    exact hCmax (closure ({g ζ} : Set ↥X)) hirr2 hCsub hsub2
  obtain ⟨ζ₀, hζ₀⟩ := IsComponentOf.exists_isGenericPoint hC' hSY
  have hmapsC : Set.MapsTo (⇑g) C' C := by
    have h7 := (IsComponentOf.closure_image_genericPoint g hg hS hC' hζ₀).2
    rwa [key ζ₀ hζ₀] at h7
  refine ⟨C', hC', hAC' hymem, hmapsC, ?_⟩
  intro ζ ξ₂ hgen1 hgen2
  have h8 : closure ({g ζ} : Set ↥X) = C := key ζ hgen1
  have h9 : closure ({ξ₂} : Set ↥X) = C := hgen2
  have hm1 : g ζ ∈ closure ({ξ₂} : Set ↥X) := by
    rw [h9, ← h8]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have hm2 : ξ₂ ∈ closure ({g ζ} : Set ↥X) := by
    rw [h8, ← h9]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  exact ((specializes_iff_mem_closure.mpr hm2).antisymm
    (specializes_iff_mem_closure.mpr hm1)).eq

private theorem exists_isPullback_comapSubscheme {X Y : Scheme.{u}} (W : X.IdealSheafData)
    (g : Y ⟶ X) :
    ∃ c : (W.comap g).subscheme ⟶ W.subscheme,
      IsPullback c (W.comap g).subschemeι W.subschemeι g := by
  obtain ⟨e, he⟩ : ∃ e : (W.comap g).subscheme ≅ Limits.pullback g W.subschemeι,
      e.hom ≫ Limits.pullback.fst g W.subschemeι = (W.comap g).subschemeι :=
    ⟨W.comapIso g, W.comapIso_hom_fst g⟩
  refine ⟨e.hom ≫ Limits.pullback.snd g W.subschemeι, ?_⟩
  have hsq : (W.comap g).subschemeι ≫ g
      = (e.hom ≫ Limits.pullback.snd g W.subschemeι) ≫ W.subschemeι := by
    rw [← he]
    simp only [Category.assoc, Limits.pullback.condition]
  exact (IsPullback.of_iso_pullback ⟨hsq⟩ e he rfl).flip

def comapSubschemeHom {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    (W.comap g).subscheme ⟶ W.subscheme :=
  (exists_isPullback_comapSubscheme W g).choose

theorem isPullback_comapSubschemeHom {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    IsPullback (comapSubschemeHom W g) (W.comap g).subschemeι W.subschemeι g :=
  (exists_isPullback_comapSubscheme W g).choose_spec

theorem comapSubschemeHom_comp {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    comapSubschemeHom W g ≫ W.subschemeι = (W.comap g).subschemeι ≫ g :=
  (isPullback_comapSubschemeHom W g).w

theorem flat_components_down (T : MarkedTriple.{u}) (_hT : T.Valid)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (_hT' : (T.pullbackGen Y k' q g).Valid)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y)
    (hC' : C' ∈ components (T.pullbackGen Y k' q g).boundary
      (J.image (pullbackGenIndex T Y k' q g))) :
    ∃ C ∈ components T.boundary J,
      Set.MapsTo (⇑g) C' C ∧
        ∀ (ξ' : ↥Y) (ξ : ↥T.scheme), IsGenericPoint ξ' C' → IsGenericPoint ξ C → g ξ' = ξ := by
  have hg : GeneralizingMap (fun y : ↥Y => g y) :=
    AlgebraicGeometry.Flat.generalizingMap (f := g)
  have hS : IsClosed (↑(interIdeal T.boundary J).support : Set ↥T.scheme) :=
    (interIdeal T.boundary J).support.2
  have hcomp : IsComponentOf C'
      (⇑g ⁻¹' (↑(interIdeal T.boundary J).support : Set ↥T.scheme)) :=
    (mem_components_pullbackGen_iff T Y k' q g J C').mp hC'
  have hS' : IsClosed (⇑g ⁻¹' (↑(interIdeal T.boundary J).support : Set ↥T.scheme)) :=
    hS.preimage g.continuous
  obtain ⟨ξ₀, hξ₀⟩ := IsComponentOf.exists_isGenericPoint hcomp hS'
  obtain ⟨hCmem, hmaps⟩ := IsComponentOf.closure_image_genericPoint g hg hS hcomp hξ₀
  refine ⟨closure ({g ξ₀} : Set ↥T.scheme),
    (mem_components_iff T.boundary J (closure ({g ξ₀} : Set ↥T.scheme))).mpr hCmem, hmaps, ?_⟩
  intro ξ' ξ hξ' hξ
  have h1 : ξ' = ξ₀ := hξ'.eq hξ₀
  have h2 : IsGenericPoint (g ξ₀) (closure ({g ξ₀} : Set ↥T.scheme)) := rfl
  rw [h1]
  exact h2.eq hξ

theorem flat_components_up (T : MarkedTriple.{u}) (_hT : T.Valid)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (_hT' : (T.pullbackGen Y k' q g).Valid)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ components T.boundary J) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' ∈ components (T.pullbackGen Y k' q g).boundary
        (J.image (pullbackGenIndex T Y k' q g)),
      y ∈ C' ∧
        ∀ (ξ' : ↥Y) (ξ : ↥T.scheme), IsGenericPoint ξ' C' → IsGenericPoint ξ C → g ξ' = ξ := by
  classical
  have hg : GeneralizingMap (fun z : ↥Y => g z) := by
    apply AlgebraicGeometry.Flat.generalizingMap
  have hS : IsClosed (↑(interIdeal T.boundary J).support : Set ↥T.scheme) :=
    (interIdeal T.boundary J).support.2
  have hC0 : IsComponentOf C (↑(interIdeal T.boundary J).support : Set ↥T.scheme) :=
    (mem_components_iff T.boundary J C).mp hC
  obtain ⟨C', hC'comp, hyC', hmaps, hgen⟩ :=
    exists_isComponentOf_preimage g hg hS hC0 y hy
  exact ⟨C', (mem_components_pullbackGen_iff T Y k' q g J C').mpr hC'comp, hyC', hgen⟩

private def subschemePreimageOpens {X : Scheme.{u}} (W : X.IdealSheafData) (A : Set ↥X)
    (h : IsOpen (⇑W.subschemeι ⁻¹' A)) : W.subscheme.Opens :=
  ⟨⇑W.subschemeι ⁻¹' A, h⟩

private theorem quasiCompact_comp_of_noetherianSpace {Z₁ Z₂ Z₃ : Scheme.{u}} (a : Z₁ ⟶ Z₂)
    (b : Z₂ ⟶ Z₃) [AlgebraicGeometry.IsOpenImmersion a] [AlgebraicGeometry.IsClosedImmersion b]
    (h : TopologicalSpace.NoetherianSpace ↥Z₃) :
    AlgebraicGeometry.QuasiCompact (a ≫ b) :=
  haveI := h
  haveI : TopologicalSpace.NoetherianSpace ↥Z₁ :=
    (((AlgebraicGeometry.Scheme.Hom.isClosedEmbedding b).toIsEmbedding.toIsInducing).comp
      a.isOpenEmbedding.toIsEmbedding.toIsInducing).noetherianSpace
  ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

private theorem exists_isOpen_comap_ker_of_flat {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g]
    (W : X.IdealSheafData) (W' : Y.IdealSheafData) (hW : W' = W.comap g)
    (A : Set ↥X) (A' : Set ↥Y) (hA' : A' = ⇑g ⁻¹' A)
    (hA : IsOpen (⇑W.subschemeι ⁻¹' A))
    (hqc : AlgebraicGeometry.QuasiCompact ((subschemePreimageOpens W A hA).ι ≫ W.subschemeι)) :
    ∃ h' : IsOpen (⇑W'.subschemeι ⁻¹' A'),
      (Scheme.Hom.ker ((subschemePreimageOpens W A hA).ι ≫ W.subschemeι)).comap g =
        Scheme.Hom.ker ((subschemePreimageOpens W' A' h').ι ≫ W'.subschemeι) := by
  subst hW
  subst hA'
  have := hqc
  have hbase : ∀ x : ↥(W.comap g).subscheme,
      W.subschemeι (comapSubschemeHom W g x) = g ((W.comap g).subschemeι x) := by
    intro x
    exact congrArg (fun m : (W.comap g).subscheme ⟶ X => m x) (comapSubschemeHom_comp W g)
  have hset : ⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)
      = ⇑(comapSubschemeHom W g) ⁻¹' (⇑W.subschemeι ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage]
    rw [hbase x]
  have hopen : IsOpen (⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)) := by
    rw [hset]
    exact hA.preimage (comapSubschemeHom W g).continuous
  refine ⟨hopen, ?_⟩
  have hV : subschemePreimageOpens (W.comap g) (⇑g ⁻¹' A) hopen
      = comapSubschemeHom W g ⁻¹ᵁ subschemePreimageOpens W A hA := by
    apply TopologicalSpace.Opens.ext
    exact hset
  rw [hV]
  have hsq2 := (AlgebraicGeometry.isPullback_morphismRestrict (comapSubschemeHom W g)
    (subschemePreimageOpens W A hA)).paste_vert (isPullback_comapSubschemeHom W g)
  have := quasiCompact_of_isPullback hsq2
  exact (ker_eq_comap_ker_of_isPullback hsq2).symm

theorem flat_comap_center (T : MarkedTriple.{u}) (hT : T.Valid)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullbackGen Y k' q g).Valid)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ components T.boundary J)
    (hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ∃ hop' : IsOpen (⇑(interIdeal (T.pullbackGen Y k' q g).boundary
            (J.image (pullbackGenIndex T Y k' q g))).subschemeι ⁻¹'
          ⋃₀ {C' : Set ↥Y | C' ∈ components (T.pullbackGen Y k' q g).boundary
              (J.image (pullbackGenIndex T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
      (componentsIdeal T.boundary J 𝒞 hop).comap g =
        componentsIdeal (T.pullbackGen Y k' q g).boundary
          (J.image (pullbackGenIndex T Y k' q g))
          {C' : Set ↥Y | C' ∈ components (T.pullbackGen Y k' q g).boundary
              (J.image (pullbackGenIndex T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} hop' := by
  classical
  have := hT.isNoetherian
  have hns : TopologicalSpace.NoetherianSpace ↥T.scheme := inferInstance
  have hSclosed : IsClosed (↑(interIdeal T.boundary J).support : Set ↥T.scheme) :=
    (interIdeal T.boundary J).support.2
  have hSclosed' : IsClosed (⇑g ⁻¹' (↑(interIdeal T.boundary J).support : Set ↥T.scheme)) :=
    hSclosed.preimage g.continuous
  have hU : (⋃₀ {C' : Set ↥Y | C' ∈ components (T.pullbackGen Y k' q g).boundary
        (J.image (pullbackGenIndex T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
      = ⇑g ⁻¹' ⋃₀ 𝒞 := by
    ext y
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨C', ⟨-, C, hC𝒞, hmaps⟩, hyC'⟩
      exact ⟨C, hC𝒞, hmaps hyC'⟩
    · rintro ⟨C, hC𝒞, hyC⟩
      obtain ⟨C', hC'mem, hyC', hgen⟩ :=
        flat_components_up T hT Y k' q g hT' J C (h𝒞 hC𝒞) y hyC
      obtain ⟨C₀, hC₀mem, hmaps0, hgen0⟩ :=
        flat_components_down T hT Y k' q g hT' J C' hC'mem
      obtain ⟨ξ', hξ'⟩ := IsComponentOf.exists_isGenericPoint
        ((mem_components_pullbackGen_iff T Y k' q g J C').mp hC'mem) hSclosed'
      obtain ⟨ξ, hξ⟩ := IsComponentOf.exists_isGenericPoint
        ((mem_components_iff T.boundary J C).mp (h𝒞 hC𝒞)) hSclosed
      obtain ⟨ξ₀, hξ₀⟩ := IsComponentOf.exists_isGenericPoint
        ((mem_components_iff T.boundary J C₀).mp hC₀mem) hSclosed
      have h1 : g ξ' = ξ := hgen ξ' ξ hξ' hξ
      have h2 : g ξ' = ξ₀ := hgen0 ξ' ξ₀ hξ' hξ₀
      have hξe : closure ({ξ} : Set ↥T.scheme) = C := hξ
      have hξ0e : closure ({ξ₀} : Set ↥T.scheme) = C₀ := hξ₀
      have h3 : C₀ = C := by rw [← hξ0e, ← hξe, ← h1, ← h2]
      refine ⟨C', ⟨hC'mem, C, hC𝒞, ?_⟩, hyC'⟩
      rw [← h3]
      exact hmaps0
  have hqc := quasiCompact_comp_of_noetherianSpace
    (subschemePreimageOpens (interIdeal T.boundary J) (⋃₀ 𝒞) hop).ι
    (interIdeal T.boundary J).subschemeι hns
  obtain ⟨h', hker⟩ := exists_isOpen_comap_ker_of_flat g (interIdeal T.boundary J)
    (interIdeal (T.pullbackGen Y k' q g).boundary (J.image (pullbackGenIndex T Y k' q g)))
    (interIdeal_pullbackGen T Y k' q g J) (⋃₀ 𝒞)
    (⋃₀ {C' : Set ↥Y | C' ∈ components (T.pullbackGen Y k' q g).boundary
        (J.image (pullbackGenIndex T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
    hU hop hqc
  exact ⟨h', hker⟩

def HasLocalMonomialForm (T : MarkedTriple.{u}) : Prop :=
  ∀ x ∈ coSupport T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
    ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤

theorem hasLocalMonomialForm_iff (T : MarkedTriple.{u}) :
    HasLocalMonomialForm T ↔
      ∀ x ∈ coSupport T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
        ∃ a : Fin T.boundary.length → ℕ,
          T.ideal.comap U.ι =
            (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ :=
  Iff.rfl

end Hironaka

end
