import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianTranslationIsomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.GenericFlatness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianImageOfHomomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.SpecialFibreRestriction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.Reduced
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian TopologicalSpace Topology"

universe u

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp RelativeGroupLaw RelativeGroupLaw.exists_iso_hom_comp_eq_and_comp_hom_eq_mul"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "pointGroup mul_inv_cancel mul_assoc mul_one one mul_natural inv one_mul inv_mul_cancel mul exists_iso_hom_comp_eq_and_comp_hom_eq_mul"
namespace ClosedImage
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

section Topology

variable {X : Type*} [TopologicalSpace X]

theorem denseOpen_union {s t U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUs : U ∩ closure s ⊆ s) (hs : closure s ⊆ closure (U ∩ closure s))
    (hVt : V ∩ closure t ⊆ t) (ht : closure t ⊆ closure (V ∩ closure t)) :
    ∃ W : Set X, IsOpen W ∧ W ∩ closure (s ∪ t) ⊆ s ∪ t ∧
      closure (s ∪ t) ⊆ closure (W ∩ closure (s ∪ t)) := by
  refine ⟨(U ∩ (closure t)ᶜ) ∪ (V ∩ (closure s)ᶜ) ∪ (U ∩ V),
    ((hU.inter isClosed_closure.isOpen_compl).union
      (hV.inter isClosed_closure.isOpen_compl)).union (hU.inter hV), ?_, ?_⟩
  · rintro p ⟨((⟨hpU, hpt⟩ | ⟨hpV, hps⟩) | ⟨hpU, hpV⟩), hpc⟩ <;>
      rw [closure_union] at hpc <;> rcases hpc with (hcs | hct)
    · exact Or.inl (hUs ⟨hpU, hcs⟩)
    · exact (hpt hct).elim
    · exact (hps hcs).elim
    · exact Or.inr (hVt ⟨hpV, hct⟩)
    · exact Or.inl (hUs ⟨hpU, hcs⟩)
    · exact Or.inr (hVt ⟨hpV, hct⟩)
  ·
    have aux : ∀ {s' t' U' V' : Set X} (W : Set X), IsOpen U' →
        closure s' ⊆ closure (U' ∩ closure s') → closure t' ⊆ closure (V' ∩ closure t') →
        U' ∩ (closure t')ᶜ ⊆ W → U' ∩ V' ⊆ W →
        closure s' ⊆ closure (W ∩ closure (s' ∪ t')) := by
      intro s' t' U' V' W hU' hs' ht' h1 h2
      refine hs'.trans (closure_minimal ?_ isClosed_closure)
      rintro q ⟨hqU, hqs⟩
      by_cases hqt : q ∈ closure t'
      · have hq : q ∈ closure (U' ∩ (V' ∩ closure t')) :=
          hU'.inter_closure ⟨hqU, ht' hqt⟩
        refine closure_mono ?_ hq
        rintro z ⟨hzU, hzV, hzt⟩
        exact ⟨h2 ⟨hzU, hzV⟩, closure_mono Set.subset_union_right hzt⟩
      · exact subset_closure ⟨h1 ⟨hqU, hqt⟩, closure_mono Set.subset_union_left hqs⟩
    rw [closure_union]
    refine Set.union_subset ?_ ?_
    · rw [← closure_union]
      exact aux _ hU hs ht (fun z hz => Or.inl (Or.inl hz)) (fun z hz => Or.inr hz)
    · rw [← closure_union, Set.union_comm s t]
      exact aux _ hV ht hs (fun z hz => Or.inl (Or.inr hz)) (fun z hz => Or.inr ⟨hz.2, hz.1⟩)

theorem exists_isOpen_inter_closure_subset_of_isConstructible [CompactSpace X]
    [QuasiSeparatedSpace X] {ι : Type*} [Nonempty ι] (b : ι → Set X)
    (hb : IsTopologicalBasis (Set.range b)) (hbc : ∀ i, IsCompact (b i))
    {s : Set X} (hs : IsConstructible s) :
    ∃ U : Set X, IsOpen U ∧ U ∩ closure s ⊆ s ∧ closure s ⊆ closure (U ∩ closure s) := by
  induction s, hs using IsConstructible.induction_of_isTopologicalBasis b hb hbc with
  | sdiff i t ht =>
    refine ⟨b i, hb.isOpen ⟨i, rfl⟩, ?_, ?_⟩
    · rintro p ⟨hpi, hpc⟩
      refine ⟨hpi, ?_⟩
      have hcl : IsClosed (⋃ j ∈ t, b j)ᶜ :=
        (isOpen_biUnion fun j _ => hb.isOpen ⟨j, rfl⟩).isClosed_compl
      have : closure (b i \ ⋃ j ∈ t, b j) ⊆ (⋃ j ∈ t, b j)ᶜ :=
        closure_minimal (fun z hz => hz.2) hcl
      exact this hpc
    · exact closure_mono fun z hz => ⟨hz.1, subset_closure hz⟩
  | union s hs t ht Hs Ht =>
    obtain ⟨U, hU, hUs, hs'⟩ := Hs
    obtain ⟨V, hV, hVt, ht'⟩ := Ht
    exact denseOpen_union hU hV hUs hs' hVt ht'

theorem image_eq_of_image_subset [NoetherianSpace X] (r : X ≃ₜ X) {Z : Set X}
    (hZ : IsClosed Z) (h : r '' Z ⊆ Z) : r '' Z = Z := by
  by_contra hne
  let 𝒞 : Set (Closeds X) := {C | r '' (C : Set X) ⊂ C}
  have hZ𝒞 : (⟨Z, hZ⟩ : Closeds X) ∈ 𝒞 := HasSubset.Subset.ssubset_of_ne h hne
  obtain ⟨C₀, hC₀, hmin⟩ := (wellFounded_lt (α := Closeds X)).has_min 𝒞 ⟨_, hZ𝒞⟩
  have hC₁ : (⟨r '' (C₀ : Set X), r.isClosedMap _ C₀.2⟩ : Closeds X) ∈ 𝒞 := by
    change r '' (r '' (C₀ : Set X)) ⊂ r '' (C₀ : Set X)
    refine ⟨Set.image_mono hC₀.1, fun hle => hC₀.2 ?_⟩
    exact (Set.image_subset_image_iff r.injective).mp hle
  refine hmin _ hC₁ ?_
  change (r '' (C₀ : Set X)) ⊂ (C₀ : Set X) at hC₀
  exact hC₀

end Topology

section Points

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k))

abbrev pt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p) : X :=
  x.1 (IsLocalRing.closedPoint k)

variable [LocallyOfFiniteType p]

include p in
omit [IsAlgClosed k] in
private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.ClosedImage.jacobsonSpace : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p

p2m_export "GoodReductionJacobian.RelativeGroupLaw.ClosedImage" "jacobsonSpace"
theorem isClosed_pt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p) : IsClosed {pt p x} :=
  ((pointEquivClosedPoint p) ⟨x.1, x.2⟩).2

theorem exists_pt_eq_of_isClosed {c : X} (hc : IsClosed {c}) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p, pt p x = c := by
  refine ⟨⟨((pointEquivClosedPoint p).symm ⟨c, hc⟩).1,
    ((pointEquivClosedPoint p).symm ⟨c, hc⟩).2⟩, ?_⟩
  simp [pt]

theorem exists_pt_mem_of_isLocallyClosed {C : Set X} (hC : IsLocallyClosed C)
    (hne : C.Nonempty) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p, pt p x ∈ C := by
  haveI := jacobsonSpace p
  obtain ⟨c, hcC, hc⟩ := nonempty_inter_closedPoints hne hC
  obtain ⟨x, rfl⟩ := exists_pt_eq_of_isClosed p hc
  exact ⟨x, hcC⟩

theorem dense_range_pt :
    Dense (Set.range (pt p : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p → X)) := by
  haveI := jacobsonSpace p
  have h : closedPoints X ⊆ Set.range (pt p) := by
    intro c hc
    obtain ⟨x, rfl⟩ := exists_pt_eq_of_isClosed p hc
    exact ⟨x, rfl⟩
  exact Dense.mono h (dense_iff_closure_eq.mpr (closure_closedPoints (X := X)))

end Points

section Translations

variable {k : Type u} [Field k] {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)}

def opLaw (M : RelativeGroupLaw k g) : RelativeGroupLaw k g where
  mul t x y := M.mul t y x
  one t := M.one t
  inv t x := M.inv t x
  mul_assoc t x y z := (M.mul_assoc t z y x).symm
  one_mul t x := M.mul_one t x
  mul_one t x := M.one_mul t x
  inv_mul_cancel t x := M.mul_inv_cancel t x
  mul_natural t t' ψ hψ x y := M.mul_natural t t' ψ hψ y x

@[scoped simp] theorem opLaw_mul (M : RelativeGroupLaw k g) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t g) :
    (opLaw M).mul t x y = M.mul t y x := rfl

variable (M : RelativeGroupLaw k g) (d : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g)

def transIso : H ≅ H :=
  (RelativeGroupLaw.exists_iso_hom_comp_eq_and_comp_hom_eq_mul k M d).choose

theorem comp_transIso_hom {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t g) :
    x.1 ≫ (transIso M d).hom =
      (M.mul t x (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) d)).1 :=
  (RelativeGroupLaw.exists_iso_hom_comp_eq_and_comp_hom_eq_mul k M d).choose_spec.2.2.1 t x

theorem schemeHomOverComp_id_eq :
    GoodReductionJacobian.schemeHomOverComp (𝟙 (Spec (CommRingCat.of k)))
      (Category.comp_id _) d = d :=
  Subtype.ext (Category.id_comp _)

theorem transIso_hom_pt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    (transIso M d).hom (pt g x) = pt g (M.mul (𝟙 _) x d) := by
  change (x.1 ≫ (transIso M d).hom) (IsLocalRing.closedPoint k) = _
  rw [comp_transIso_hom, schemeHomOverComp_id_eq]

theorem transIso_hom_eq :
    (transIso M d).hom =
      (M.mul g (⟨𝟙 H, Category.id_comp g⟩ : SchemeHomOver g g)
        (GoodReductionJacobian.schemeHomOverComp g (Category.comp_id g) d)).1 := by
  rw [← comp_transIso_hom M d g ⟨𝟙 H, Category.id_comp g⟩]
  exact (Category.id_comp _).symm

variable {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  (φ : SchemeHomOver f g)
  (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
      M.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ))

include hφ in

theorem hom_opLaw {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp ((opLaw L).mul t x y) φ =
      (opLaw M).mul t (NeronModelInfra.schemeHomOverComp x φ)
        (NeronModelInfra.schemeHomOverComp y φ) :=
  hφ t y x

include hφ in

theorem transIso_hom_comp (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    (transIso L a).hom ≫ φ.1 = φ.1 ≫ (transIso M (NeronModelInfra.schemeHomOverComp a φ)).hom := by
  have h1 : (transIso L a).hom ≫ φ.1 =
      (NeronModelInfra.schemeHomOverComp
        (L.mul f (⟨𝟙 G, Category.id_comp f⟩ : SchemeHomOver f f)
          (GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) a)) φ).1 := by
    rw [transIso_hom_eq]; rfl
  have h2 : NeronModelInfra.schemeHomOverComp (⟨𝟙 G, Category.id_comp f⟩ : SchemeHomOver f f) φ
      = φ := Subtype.ext (Category.id_comp _)
  have h3 : NeronModelInfra.schemeHomOverComp
      (GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) a) φ =
      GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f)
        (NeronModelInfra.schemeHomOverComp a φ) := Subtype.ext (Category.assoc _ _ _)
  rw [h1, hφ, comp_transIso_hom M _ f φ, h2, h3]

include hφ in
theorem apply_transIso_hom (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (z : G) :
    φ.1 ((transIso L a).hom z) = (transIso M (NeronModelInfra.schemeHomOverComp a φ)).hom (φ.1 z) := by
  rw [← Scheme.Hom.comp_apply, transIso_hom_comp M L φ hφ a, Scheme.Hom.comp_apply]

include hφ in

theorem image_transIso_hom_range (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    (transIso M (NeronModelInfra.schemeHomOverComp a φ)).hom '' Set.range φ.1 = Set.range φ.1 := by
  apply subset_antisymm
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨(transIso L a).hom z, apply_transIso_hom M L φ hφ a z⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨φ.1 ((transIso L a).inv z), ⟨_, rfl⟩, ?_⟩
    have hz : (transIso L a).hom ((transIso L a).inv z) = z := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
    rw [← apply_transIso_hom M L φ hφ a, hz]

theorem pt_schemeHomOverComp (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    pt g (NeronModelInfra.schemeHomOverComp a φ) = φ.1 (pt f a) := rfl

end Translations

section Homogeneity

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)

theorem iUnion_image_transIso_hom_eq_univ {V : Set G} (hV : IsOpen V) (hne : V.Nonempty) :
    ⋃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, (transIso L a).hom '' V = Set.univ := by
  by_contra hne'
  set W : Set G := ⋃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, (transIso L a).hom '' V
  have hW : IsOpen W :=
    isOpen_iUnion fun a => (Scheme.homeoOfIso (transIso L a)).isOpenMap V hV
  have hC : (Wᶜ).Nonempty := Set.nonempty_compl.mpr hne'
  obtain ⟨c₀, hc₀⟩ := exists_pt_mem_of_isLocallyClosed f hW.isClosed_compl.isLocallyClosed hC
  obtain ⟨v₀, hv₀⟩ := exists_pt_mem_of_isLocallyClosed f hV.isLocallyClosed hne
  apply hc₀
  letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  refine Set.mem_iUnion.mpr ⟨v₀⁻¹ * c₀, pt f v₀, hv₀, ?_⟩
  rw [transIso_hom_pt]
  change pt f (v₀ * (v₀⁻¹ * c₀)) = pt f c₀
  rw [mul_inv_cancel_left]

end Homogeneity

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType f] [QuasiCompact f]
  {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] [QuasiCompact g]

theorem isClosed_range (L : RelativeGroupLaw k f) (M : RelativeGroupLaw k g)
    (φ : SchemeHomOver f g)
    (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        M.mul t (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ)) :
    IsClosed (Set.range φ.1) := by
  classical

  haveI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian G := ⟨⟩
  haveI : IsLocallyNoetherian H := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace H := QuasiCompact.compactSpace_of_compactSpace g
  haveI : IsNoetherian H := ⟨⟩
  haveI : LocallyOfFiniteType φ.1 := by
    have : LocallyOfFiniteType (φ.1 ≫ g) := by rw [φ.2]; infer_instance
    exact locallyOfFiniteType_of_comp φ.1 g

  set S : Set H := Set.range φ.1 with hS
  set Z : Set H := closure S with hZ
  let cφ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f →
      SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g :=
    fun a => NeronModelInfra.schemeHomOverComp a φ

  have hSc : IsConstructible S := by
    have := φ.1.isConstructible_image IsConstructible.univ
    rwa [Set.image_univ] at this

  obtain ⟨U, hUo, hUS, hZU⟩ :
      ∃ U : Set H, IsOpen U ∧ U ∩ Z ⊆ S ∧ Z ⊆ closure (U ∩ Z) := by
    haveI : Nonempty H.affineOpens := ⟨⟨⊥, isAffineOpen_bot H⟩⟩
    refine exists_isOpen_inter_closure_subset_of_isConstructible
      (fun V : H.affineOpens => ((V : H.Opens) : Set H)) ?_ (fun V => V.2.isCompact) hSc
    have hb := H.isBasis_affineOpens
    rw [Opens.IsBasis, Set.image_eq_range] at hb
    convert hb using 2

  have hrS : ∀ a, (transIso M (cφ a)).hom '' S = S := image_transIso_hom_range M L φ hφ
  have hrZ : ∀ a, (transIso M (cφ a)).hom '' Z = Z := fun a => by
    change (Scheme.homeoOfIso (transIso M (cφ a))) '' closure S = closure S
    rw [Homeomorph.image_closure]
    exact congrArg closure (hrS a)

  let O : Set H := ⋃ a, (transIso M (cφ a)).hom '' U
  have hO : IsOpen O :=
    isOpen_iUnion fun a => (Scheme.homeoOfIso (transIso M (cφ a))).isOpenMap U hUo
  have hSO : S = O ∩ Z := by
    apply subset_antisymm
    · rintro _ ⟨x', rfl⟩
      refine ⟨?_, subset_closure ⟨x', rfl⟩⟩
      have hZne : (U ∩ Z).Nonempty := by
        by_contra h0
        rw [Set.not_nonempty_iff_eq_empty] at h0
        have := hZU (subset_closure ⟨x', rfl⟩)
        rw [h0, closure_empty] at this
        exact this
      obtain ⟨u, huU, huZ⟩ := hZne
      obtain ⟨x'', hx''⟩ := hUS ⟨huU, huZ⟩
      have hV : IsOpen (φ.1 ⁻¹' U) := hUo.preimage φ.1.continuous
      have hcov := iUnion_image_transIso_hom_eq_univ L hV ⟨x'', show φ.1 x'' ∈ U from hx'' ▸ huU⟩
      have hx' : x' ∈ ⋃ a, (transIso L a).hom '' (φ.1 ⁻¹' U) := by
        rw [hcov]; trivial
      obtain ⟨a, v, hv, rfl⟩ := Set.mem_iUnion.mp hx'
      refine Set.mem_iUnion.mpr ⟨a, φ.1 v, hv, ?_⟩
      rw [apply_transIso_hom M L φ hφ]
    · rintro p ⟨hpO, hpZ⟩
      obtain ⟨a, u', hu', rfl⟩ := Set.mem_iUnion.mp hpO
      have hu'Z : u' ∈ Z := by
        rw [← hrZ a] at hpZ
        obtain ⟨z, hz, hzu⟩ := hpZ
        rwa [← (Scheme.homeoOfIso (transIso M (cφ a))).injective hzu]
      rw [← hrS a]
      exact ⟨u', hUS ⟨hu', hu'Z⟩, rfl⟩

  suffices hZS : Z ⊆ S by
    have : S = Z := subset_antisymm subset_closure hZS
    rw [this]
    exact isClosed_closure
  by_contra hT
  obtain ⟨p₁, hp₁Z, hp₁S⟩ := Set.not_subset.mp hT
  have hTne : (Z \ S).Nonempty := ⟨p₁, hp₁Z, hp₁S⟩
  have hTc : IsClosed (Z \ S) := by
    have : Z \ S = Z \ O := by rw [hSO, Set.diff_inter_self_eq_diff]
    rw [this]
    exact isClosed_closure.sdiff hO
  obtain ⟨t₀, ht₀⟩ := exists_pt_mem_of_isLocallyClosed g hTc.isLocallyClosed hTne

  have hlS : ∀ a, (transIso (opLaw M) (cφ a)).hom '' S = S :=
    image_transIso_hom_range (opLaw M) (opLaw L) φ (fun t x y => hom_opLaw M L φ hφ t x y)
  have hlZ : ∀ a, (transIso (opLaw M) (cφ a)).hom '' Z = Z := fun a => by
    change (Scheme.homeoOfIso (transIso (opLaw M) (cφ a))) '' closure S = closure S
    rw [Homeomorph.image_closure]
    exact congrArg closure (hlS a)
  have hlT : ∀ a, (transIso (opLaw M) (cφ a)).hom '' (Z \ S) = Z \ S := fun a => by
    change (Scheme.homeoOfIso (transIso (opLaw M) (cφ a))) '' (Z \ S) = Z \ S
    rw [Set.image_diff (Scheme.homeoOfIso _).injective]
    exact congrArg₂ (· \ ·) (hlZ a) (hlS a)

  set r : H ≅ H := transIso M t₀ with hr
  have hkey : ∀ a, r.hom (pt g (cφ a)) ∈ Z \ S := fun a => by
    have h1 : r.hom (pt g (cφ a)) = (transIso (opLaw M) (cφ a)).hom (pt g t₀) := by
      rw [transIso_hom_pt, transIso_hom_pt]; rfl
    rw [h1, ← hlT a]
    exact ⟨_, ht₀, rfl⟩
  have hK : S ⊆ closure (Set.range fun a => pt g (cφ a)) := by
    rintro _ ⟨x', rfl⟩
    have hx' : x' ∈ closure (Set.range (pt f)) := by
      rw [(dense_range_pt f).closure_eq]; trivial
    have := image_closure_subset_closure_image φ.1.continuous ⟨x', hx', rfl⟩
    refine closure_mono ?_ this
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  have hrS' : r.hom '' S ⊆ Z \ S := by
    refine (Set.image_mono hK).trans ?_
    refine (image_closure_subset_closure_image r.hom.continuous).trans ?_
    refine closure_minimal ?_ hTc
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact hkey a
  have hrZ' : r.hom '' Z ⊆ Z := by
    change r.hom '' closure S ⊆ closure S
    refine (image_closure_subset_closure_image r.hom.continuous).trans ?_
    exact closure_minimal (hrS'.trans Set.diff_subset) isClosed_closure

  have hrZeq : r.hom '' Z = Z :=
    image_eq_of_image_subset (Scheme.homeoOfIso r) isClosed_closure hrZ'

  have hrSeq : r.hom '' S = r.hom '' O ∩ Z := by
    conv_lhs => rw [hSO]
    change (Scheme.homeoOfIso r) '' (O ∩ Z) = (Scheme.homeoOfIso r) '' O ∩ Z
    rw [Set.image_inter (Scheme.homeoOfIso r).injective]
    exact congrArg _ hrZeq
  have hne1 : (closure S ∩ r.hom '' O).Nonempty := by
    have hmem : r.hom (φ.1 (pt f (L.one _))) ∈ r.hom '' S := ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [hrSeq] at hmem
    exact ⟨_, hmem.2, hmem.1⟩
  have hrO : IsOpen (r.hom '' O) := (Scheme.homeoOfIso r).isOpenMap O hO
  rw [closure_inter_open_nonempty_iff hrO] at hne1
  obtain ⟨q, hqS, hqO⟩ := hne1
  have hq : q ∈ Z \ S := hrS' (hrSeq ▸ ⟨hqO, subset_closure hqS⟩)
  exact hq.2 hqS

end Main

end GoodReductionJacobian.RelativeGroupLaw.ClosedImage
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian.RelativeGroupLaw.ClosedImage"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian.RelativeGroupLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian.RelativeGroupLaw.ClosedImage"

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType f] [QuasiCompact f]
    (L : RelativeGroupLaw k f)
    {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] [QuasiCompact g]
    (M : RelativeGroupLaw k g)
    (φ : SchemeHomOver f g)
    (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        M.mul t (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ)) :
    IsClosed (Set.range φ.1) :=
  GoodReductionJacobian.RelativeGroupLaw.ClosedImage.isClosed_range L M φ hφ
end S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType f] [QuasiCompact f]
    (L : RelativeGroupLaw k f)
    {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] [QuasiCompact g]
    (M : RelativeGroupLaw k g)
    (φ : SchemeHomOver f g)
    (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        M.mul t (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ)) :
    IsClosed (Set.range φ.1) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_nonempty_flat_preimage_iota_comp_of_isReduced_of_locallyOfFiniteType

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_nonempty_flat_preimage_iota_comp_of_isReduced_of_locallyOfFiniteType.AlgebraicGeometry TopologicalSpace Topology"

universe u

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.resLE_comp_ι IsLocallyNoetherian Scheme.basicOpen_res morphismRestrict_ι basicOpen_eq_bot_iff Scheme.Opens.range_ι Scheme.Hom Scheme.Hom.image_preimage_eq_opensRange_inf QuasiCompact IsAffine Scheme.preimage_basicOpen LocallyOfFiniteType Spec IsIntegral Spec.map Scheme.toSpecΓ_naturality Scheme Scheme.Hom.resLE_preimage QuasiCompact.compactSpace_of_compactSpace image_morphismRestrict_preimage IsZariskiLocalAtSource IsOpenImmersion Scheme.Hom.comp_base Flat isIntegral_of_isOpenImmersion Scheme.Hom.preimage_mono IsReduced IsLocallyNoetherian.component_noetherian HasRingHomProperty.Spec_iff IsOpenImmersion.isoOfRangeEq isAffineOpen_top Scheme.preimage_basicOpen_top Scheme.Opens.ι HasRingHomProperty.appTop IsAffineOpen IsNoetherian Scheme.Hom.isoImage_hom_ι Scheme.Opens Scheme.toSpecΓ_preimage_basicOpen HasRingHomProperty isBasis_basicOpen Scheme.Opens.opensRange_ι toSpecΓ Scheme.Hom.appLE Scheme.Hom.image_le_opensRange IsOpenImmersion.isoOfRangeEq_hom_fac IsZariskiLocalAtSource.of_iSup_eq_top AffineScheme isIntegral_of_irreducibleSpace_of_isReduced"
namespace GenericFlatnessScheme
p2m_open "AlgebraicGeometry"

open TensorProduct in

theorem exists_ne_zero_flat_away {A B : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] :
    ∃ a : A, a ≠ 0 ∧ Module.Flat A (Localization.Away (algebraMap A B a)) := by
  obtain ⟨a, ha, hflat⟩ :=
    Module.Flat.exists_ne_zero_flat_localization_tensorProduct (A := A) (B := B) (M := B)
  refine ⟨a, ha, ?_⟩
  haveI := hflat
  exact Module.Flat.of_linearEquiv
    ((TensorProduct.rid B (Localization (Submonoid.powers (algebraMap A B a)))).restrictScalars A).symm

section Transport

variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem flat_ι_comp_of_le {W₁ W₂ : X.Opens} (e : W₁ ≤ W₂) (h : Flat (W₂.ι ≫ f)) :
    Flat (W₁.ι ≫ f) := by
  rw [← X.homOfLE_ι e, Category.assoc]; infer_instance

theorem flat_image_ι_comp {Y : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i] (W : Y.Opens)
    (h : Flat (W.ι ≫ i ≫ f)) : Flat ((i ''ᵁ W).ι ≫ f) := by
  have e : W.ι ≫ i ≫ f = (i.isoImage W).hom ≫ (i ''ᵁ W).ι ≫ f := by
    rw [← Category.assoc, ← Scheme.Hom.isoImage_hom_ι, Category.assoc]
  rw [e] at h
  exact (MorphismProperty.cancel_left_of_respectsIso @Flat _ _).mp h

theorem flat_preimage_image_ι_comp (W : S.Opens) (U : (W : Scheme.{u}).Opens)
    (h : Flat (((f ∣_ W) ⁻¹ᵁ U).ι ≫ (f ∣_ W))) : Flat ((f ⁻¹ᵁ (W.ι ''ᵁ U)).ι ≫ f) := by
  have h1 : Flat (((f ∣_ W) ⁻¹ᵁ U).ι ≫ (f ∣_ W) ≫ W.ι) := by
    rw [← Category.assoc]; infer_instance
  rw [morphismRestrict_ι] at h1
  have h2 := flat_image_ι_comp f (f ⁻¹ᵁ W).ι ((f ∣_ W) ⁻¹ᵁ U) h1
  rwa [image_morphismRestrict_preimage] at h2

end Transport

section Affine

variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem exists_ne_zero_flat_of_isAffine [IsAffine X] [IsAffine S] [IsIntegral S]
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] :
    ∃ b : Γ(S, ⊤), b ≠ 0 ∧ Flat ((f ⁻¹ᵁ S.basicOpen b).ι ≫ f) := by
  haveI : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  let φ : Γ(S, ⊤) →+* Γ(X, ⊤) := f.appTop.hom
  have hφ : φ.FiniteType := HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f inferInstance
  letI : Algebra Γ(S, ⊤) Γ(X, ⊤) := φ.toAlgebra
  haveI : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) := hφ
  obtain ⟨b, hb, hflat⟩ := exists_ne_zero_flat_away (A := Γ(S, ⊤)) (B := Γ(X, ⊤))
  refine ⟨b, hb, ?_⟩
  have hφb : algebraMap Γ(S, ⊤) Γ(X, ⊤) b = φ b := rfl
  rw [hφb] at hflat
  set L : Type u := Localization.Away (φ b) with hL

  have h1 : (algebraMap Γ(S, ⊤) L).Flat := RingHom.flat_algebraMap_iff.mpr hflat
  have h1' : ((algebraMap Γ(X, ⊤) L).comp φ).Flat := by
    have : algebraMap Γ(S, ⊤) L = (algebraMap Γ(X, ⊤) L).comp (algebraMap Γ(S, ⊤) Γ(X, ⊤)) :=
      IsScalarTower.algebraMap_eq _ _ _
    rwa [this] at h1

  have h2 : Flat (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L)) ≫ Spec.map f.appTop) := by
    rw [← Spec.map_comp]
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr h1'

  have hpre : f ⁻¹ᵁ S.basicOpen b = X.basicOpen (φ b) := Scheme.preimage_basicOpen_top f b
  rw [hpre]
  have hrange : Set.range ((X.basicOpen (φ b)).ι ≫ X.toSpecΓ) =
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L))) := by
    have e1 : Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L))) =
        (PrimeSpectrum.basicOpen (φ b) : Set (PrimeSpectrum Γ(X, ⊤))) := by
      rw [← PrimeSpectrum.localization_away_comap_range L (φ b)]
      rfl
    rw [e1, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
    have e2 : ((X.basicOpen (φ b) : X.Opens) : Set X) =
        X.toSpecΓ ⁻¹' (PrimeSpectrum.basicOpen (φ b) : Set (PrimeSpectrum Γ(X, ⊤))) := by
      rw [← Scheme.toSpecΓ_preimage_basicOpen]; rfl
    rw [e2, Set.image_preimage_eq]
    exact X.toSpecΓ.surjective
  let e := IsOpenImmersion.isoOfRangeEq ((X.basicOpen (φ b)).ι ≫ X.toSpecΓ)
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L))) hrange
  have h3 : Flat ((X.basicOpen (φ b)).ι ≫ f ≫ S.toSpecΓ) := by
    rw [Scheme.toSpecΓ_naturality, ← Category.assoc,
      ← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange, Category.assoc]
    exact inferInstance
  rw [← Category.assoc] at h3
  exact (MorphismProperty.cancel_right_of_respectsIso @Flat _ _).mp h3

end Affine

section Core

variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem exists_nonempty_forall_flat [IsAffine S] [IsIntegral S] [IsLocallyNoetherian S]
    [LocallyOfFiniteType f] (t : Finset X.Opens) (ht : ∀ V ∈ t, IsAffineOpen V) :
    ∃ U : S.Opens, (U : Set S).Nonempty ∧ ∀ V ∈ t, Flat ((V ⊓ f ⁻¹ᵁ U).ι ≫ f) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨⊤, ?_, fun V hV => by simp at hV⟩
    obtain ⟨s⟩ := (inferInstance : Nonempty S)
    exact ⟨s, trivial⟩
  | insert V t hVt ih =>
    obtain ⟨U, hUne, hU⟩ := ih (fun W hW => ht W (Finset.mem_insert_of_mem hW))
    have hV : IsAffineOpen V := ht V (Finset.mem_insert_self V t)

    obtain ⟨s, hs⟩ := hUne
    obtain ⟨_, ⟨_, ⟨b₀, rfl⟩, rfl⟩, hsb, hbU⟩ :=
      (isBasis_basicOpen S).exists_subset_of_mem_open hs U.isOpen

    let V' : X.Opens := V ⊓ f ⁻¹ᵁ S.basicOpen b₀
    have hV'eq : V' = X.basicOpen (f.appLE ⊤ V le_top b₀) := by
      simp only [V', Scheme.Hom.appLE, CommRingCat.comp_apply]
      rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    have hV' : IsAffineOpen V' := hV'eq ▸ hV.basicOpen _
    haveI : IsAffine (V' : Scheme.{u}) := hV'
    have hD : IsAffineOpen (S.basicOpen b₀) := (isAffineOpen_top S).basicOpen b₀
    haveI : IsAffine (S.basicOpen b₀ : Scheme.{u}) := hD
    haveI : Nonempty (S.basicOpen b₀ : Scheme.{u}) := ⟨⟨s, hsb⟩⟩
    haveI : IsIntegral (S.basicOpen b₀ : Scheme.{u}) :=
      isIntegral_of_isOpenImmersion (S.basicOpen b₀).ι
    let g := f.resLE (S.basicOpen b₀) V' inf_le_right
    obtain ⟨b₁, hb₁, hflat₁⟩ := exists_ne_zero_flat_of_isAffine g

    let U₁ : S.Opens := (S.basicOpen b₀).ι ''ᵁ (S.basicOpen b₀ : Scheme.{u}).basicOpen b₁
    have hU₁D : U₁ ≤ S.basicOpen b₀ := Scheme.Hom.image_le_opensRange _ _ |>.trans_eq
      (Scheme.Opens.opensRange_ι _)
    have hU₁U : U₁ ≤ U := hU₁D.trans hbU
    refine ⟨U₁, ?_, ?_⟩
    ·
      have hne : ((S.basicOpen b₀ : Scheme.{u}).basicOpen b₁ : Set (S.basicOpen b₀)).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro h0
        apply hb₁
        have : (S.basicOpen b₀ : Scheme.{u}).basicOpen b₁ = ⊥ := Opens.ext (by simpa using h0)
        exact (basicOpen_eq_bot_iff b₁).mp this
      obtain ⟨y, hy⟩ := hne
      exact ⟨(S.basicOpen b₀).ι y, ⟨y, hy, rfl⟩⟩
    · intro W hW
      rcases Finset.mem_insert.mp hW with rfl | hW'
      ·
        have h1 : Flat ((g ⁻¹ᵁ (S.basicOpen b₀ : Scheme.{u}).basicOpen b₁).ι ≫ g ≫ (S.basicOpen b₀).ι) := by
          rw [← Category.assoc]; infer_instance
        rw [Scheme.Hom.resLE_comp_ι] at h1
        have h2 := flat_image_ι_comp f V'.ι _ h1
        have h3 : V'.ι ''ᵁ (g ⁻¹ᵁ (S.basicOpen b₀ : Scheme.{u}).basicOpen b₁) = W ⊓ f ⁻¹ᵁ U₁ := by
          rw [Scheme.Hom.resLE_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
            Scheme.Opens.opensRange_ι]
          apply le_antisymm
          · exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
          · refine le_inf (le_inf inf_le_left ?_) inf_le_right
            exact inf_le_right.trans (Scheme.Hom.preimage_mono f hU₁D)
        rwa [h3] at h2
      · exact flat_ι_comp_of_le f
          (inf_le_inf_left W (Scheme.Hom.preimage_mono f hU₁U)) (hU W hW')

theorem exists_nonempty_flat_of_isAffine_of_isIntegral [IsAffine S] [IsIntegral S]
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ U : S.Opens, (U : Set S).Nonempty ∧ Flat ((f ⁻¹ᵁ U).ι ≫ f) := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f

  obtain ⟨t, ht⟩ : ∃ t : Finset X.Opens, (∀ V ∈ t, IsAffineOpen V) ∧ ⨆ V ∈ t, V = ⊤ := by
    obtain ⟨t, -, htfin, hcov⟩ := (isCompact_univ (X := X)).elim_finite_subcover_image
      (b := (Set.univ : Set X.affineOpens)) (c := fun V : X.affineOpens => ((V : X.Opens) : Set X))
      (fun V _ => (V : X.Opens).isOpen)
      (by
        intro x _
        obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
        exact Set.mem_iUnion₂.mpr ⟨⟨V, hV⟩, trivial, hxV⟩)
    refine ⟨htfin.toFinset.image (fun V : X.affineOpens => (V : X.Opens)), ?_, ?_⟩
    · intro V hV
      obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp hV
      exact W.2
    · rw [eq_top_iff]
      rintro x -
      obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
      refine Opens.mem_iSup.mpr ⟨(W : X.Opens), Opens.mem_iSup.mpr ⟨?_, hxW⟩⟩
      exact Finset.mem_image.mpr ⟨W, htfin.mem_toFinset.mpr hW, rfl⟩
  obtain ⟨U, hUne, hU⟩ := exists_nonempty_forall_flat f t ht.1
  refine ⟨U, hUne, ?_⟩

  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat)
    (fun V : t => (f ⁻¹ᵁ U).ι ⁻¹ᵁ (V : X.Opens))
  · rw [eq_top_iff]
    rintro x -
    have hx : (f ⁻¹ᵁ U).ι x ∈ (⊤ : X.Opens) := trivial
    rw [← ht.2] at hx
    obtain ⟨V, hV⟩ := Opens.mem_iSup.mp hx
    obtain ⟨hVt, hxV⟩ := Opens.mem_iSup.mp hV
    exact Opens.mem_iSup.mpr ⟨⟨V, hVt⟩, hxV⟩
  · rintro ⟨V, hVt⟩
    have h1 := hU V hVt
    have h2 : (f ⁻¹ᵁ U).ι ''ᵁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ V) = V ⊓ f ⁻¹ᵁ U := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    rw [← h2] at h1
    have e : ((f ⁻¹ᵁ U).ι ⁻¹ᵁ V).ι ≫ (f ⁻¹ᵁ U).ι ≫ f =
        ((f ⁻¹ᵁ U).ι.isoImage _).hom ≫ ((f ⁻¹ᵁ U).ι ''ᵁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ V)).ι ≫ f := by
      rw [← Category.assoc, ← Scheme.Hom.isoImage_hom_ι, Category.assoc]
    rw [e]
    exact (MorphismProperty.cancel_left_of_respectsIso @Flat _ _).mpr h1

end Core

section Reduced

variable {S : Scheme.{u}}

theorem exists_isAffineOpen_isIntegral [IsReduced S] [IsLocallyNoetherian S] [Nonempty S] :
    ∃ W : S.Opens, IsAffineOpen W ∧ Nonempty (W : Scheme.{u}) ∧ IsIntegral (W : Scheme.{u}) := by
  obtain ⟨s⟩ := (inferInstance : Nonempty S)

  obtain ⟨_, ⟨W₁, hW₁, rfl⟩, hsW₁, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  haveI : IsAffine (W₁ : Scheme.{u}) := hW₁
  haveI : IsNoetherian (W₁ : Scheme.{u}) := ⟨⟩

  let s₁ : (W₁ : Scheme.{u}) := ⟨s, hsW₁⟩
  obtain ⟨o, ho, hone, hoZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      (irreducibleComponent s₁) (irreducibleComponent_mem_irreducibleComponents s₁)
  have hoirr : IsPreirreducible o :=
    (isIrreducible_irreducibleComponent (x := s₁)).isPreirreducible.open_subset ho hoZ

  have ho' : IsOpen (Scheme.Opens.ι W₁ '' o) := (Scheme.Opens.ι W₁).isOpenEmbedding.isOpenMap o ho
  have hoirr' : IsPreirreducible (Scheme.Opens.ι W₁ '' o) :=
    hoirr.image _ (Scheme.Opens.ι W₁).continuous.continuousOn
  obtain ⟨y, hy⟩ := hone
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWo⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_image_of_mem _ hy) ho'
  refine ⟨W, hW, ⟨⟨_, hyW⟩⟩, ?_⟩
  haveI : Nonempty (W : Scheme.{u}) := ⟨⟨_, hyW⟩⟩
  have hWirr : IsIrreducible ((W : S.Opens) : Set S) :=
    ⟨⟨_, hyW⟩, hoirr'.open_subset W.isOpen hWo⟩
  haveI : IrreducibleSpace (W : Scheme.{u}) := Subtype.irreducibleSpace hWirr
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Reduced

theorem exists_nonempty_flat {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S] [IsLocallyNoetherian S]
    [Nonempty S] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ U : S.Opens, (U : Set S).Nonempty ∧ Flat ((f ⁻¹ᵁ U).ι ≫ f) := by
  obtain ⟨W, hW, hne, hint⟩ := exists_isAffineOpen_isIntegral (S := S)
  haveI : IsAffine (W : Scheme.{u}) := hW
  haveI := hne
  haveI := hint
  obtain ⟨U, hUne, hU⟩ := exists_nonempty_flat_of_isAffine_of_isIntegral (f ∣_ W)
  refine ⟨W.ι ''ᵁ U, ?_, flat_preimage_image_ι_comp f W U hU⟩
  obtain ⟨y, hy⟩ := hUne
  exact ⟨W.ι y, ⟨y, hy, rfl⟩⟩

end AlgebraicGeometry.GenericFlatnessScheme

end

theorem solution {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [IsReduced S] [Nonempty S]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ U : S.Opens, (U : Set S).Nonempty ∧ Flat ((f ⁻¹ᵁ U).ι ≫ f) :=
  AlgebraicGeometry.GenericFlatnessScheme.exists_nonempty_flat f
end S_AlgebraicGeometry_exists_nonempty_flat_preimage_iota_comp_of_isReduced_of_locallyOfFiniteType
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_nonempty_flat_preimage_iota_comp_of_isReduced_of_locallyOfFiniteType
    {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [IsReduced S] [Nonempty S]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ U : S.Opens, (U : Set S).Nonempty ∧ Flat ((f ⁻¹ᵁ U).ι ≫ f) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_nonempty_flat_preimage_iota_comp_of_isReduced_of_locallyOfFiniteType.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian TopologicalSpace Topology"

universe u

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp RelativeGroupLaw RelativeGroupLaw.exists_iso_hom_comp_eq_and_comp_hom_eq_mul RelativeGroupLaw.isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed RelativeGroupLaw.exists_relativeGroupLaw_image_of_homomorphism_of_flat"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "pointGroup one inv mul exists_iso_hom_comp_eq_and_comp_hom_eq_mul isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed exists_relativeGroupLaw_image_of_homomorphism_of_flat"
namespace MonoClosedImmersion
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

section Points

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k))

abbrev pt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p) : X :=
  x.1 (IsLocalRing.closedPoint k)

variable [LocallyOfFiniteType p]

theorem exists_pt_eq_of_isClosed {c : X} (hc : IsClosed {c}) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p, pt p x = c := by
  refine ⟨⟨((pointEquivClosedPoint p).symm ⟨c, hc⟩).1,
    ((pointEquivClosedPoint p).symm ⟨c, hc⟩).2⟩, ?_⟩
  simp [pt]

theorem exists_pt_mem_of_isLocallyClosed {C : Set X} (hC : IsLocallyClosed C)
    (hne : C.Nonempty) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p, pt p x ∈ C := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨c, hcC, hc⟩ := nonempty_inter_closedPoints hne hC
  obtain ⟨x, rfl⟩ := exists_pt_eq_of_isClosed p hc
  exact ⟨x, hcC⟩

end Points

section Translations

variable {k : Type u} [Field k] {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)}
variable (M : RelativeGroupLaw k g) (d : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g)

def transIso : H ≅ H :=
  (RelativeGroupLaw.exists_iso_hom_comp_eq_and_comp_hom_eq_mul k M d).choose

theorem comp_transIso_hom {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t g) :
    x.1 ≫ (transIso M d).hom =
      (M.mul t x (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) d)).1 :=
  (RelativeGroupLaw.exists_iso_hom_comp_eq_and_comp_hom_eq_mul k M d).choose_spec.2.2.1 t x

theorem schemeHomOverComp_id_eq :
    GoodReductionJacobian.schemeHomOverComp (𝟙 (Spec (CommRingCat.of k)))
      (Category.comp_id _) d = d :=
  Subtype.ext (Category.id_comp _)

theorem transIso_hom_pt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    (transIso M d).hom (pt g x) = pt g (M.mul (𝟙 _) x d) := by
  change (x.1 ≫ (transIso M d).hom) (IsLocalRing.closedPoint k) = _
  rw [comp_transIso_hom, schemeHomOverComp_id_eq]

theorem transIso_hom_eq :
    (transIso M d).hom =
      (M.mul g (⟨𝟙 H, Category.id_comp g⟩ : SchemeHomOver g g)
        (GoodReductionJacobian.schemeHomOverComp g (Category.comp_id g) d)).1 := by
  rw [← comp_transIso_hom M d g ⟨𝟙 H, Category.id_comp g⟩]
  exact (Category.id_comp _).symm

variable {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  (φ : SchemeHomOver f g)
  (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
      M.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ))

include hφ in

theorem transIso_hom_comp (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    (transIso L a).hom ≫ φ.1 = φ.1 ≫ (transIso M (NeronModelInfra.schemeHomOverComp a φ)).hom := by
  have h1 : (transIso L a).hom ≫ φ.1 =
      (NeronModelInfra.schemeHomOverComp
        (L.mul f (⟨𝟙 G, Category.id_comp f⟩ : SchemeHomOver f f)
          (GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) a)) φ).1 := by
    rw [transIso_hom_eq]; rfl
  have h2 : NeronModelInfra.schemeHomOverComp (⟨𝟙 G, Category.id_comp f⟩ : SchemeHomOver f f) φ
      = φ := Subtype.ext (Category.id_comp _)
  have h3 : NeronModelInfra.schemeHomOverComp
      (GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) a) φ =
      GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f)
        (NeronModelInfra.schemeHomOverComp a φ) := Subtype.ext (Category.assoc _ _ _)
  rw [h1, hφ, comp_transIso_hom M _ f φ, h2, h3]

end Translations

section Homogeneity

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)

theorem iUnion_image_transIso_hom_eq_univ {V : Set G} (hV : IsOpen V) (hne : V.Nonempty) :
    ⋃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, (transIso L a).hom '' V = Set.univ := by
  by_contra hne'
  set W : Set G := ⋃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, (transIso L a).hom '' V
  have hW : IsOpen W :=
    isOpen_iUnion fun a => (Scheme.homeoOfIso (transIso L a)).isOpenMap V hV
  have hC : (Wᶜ).Nonempty := Set.nonempty_compl.mpr hne'
  obtain ⟨c₀, hc₀⟩ := exists_pt_mem_of_isLocallyClosed f hW.isClosed_compl.isLocallyClosed hC
  obtain ⟨v₀, hv₀⟩ := exists_pt_mem_of_isLocallyClosed f hV.isLocallyClosed hne
  apply hc₀
  letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  refine Set.mem_iUnion.mpr ⟨v₀⁻¹ * c₀, pt f v₀, hv₀, ?_⟩
  rw [transIso_hom_pt]
  change pt f (v₀ * (v₀⁻¹ * c₀)) = pt f c₀
  rw [mul_inv_cancel_left]

end Homogeneity

section Image

variable {k : Type u} [Field k]
  {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} (M : RelativeGroupLaw k g)
  (φ : SchemeHomOver f g)

abbrev imageStructureMorphism : φ.1.image ⟶ Spec (CommRingCat.of k) := φ.1.imageι ≫ g

def ιPt : SchemeHomOver (imageStructureMorphism φ) g := ⟨φ.1.imageι, rfl⟩

def ψPt : SchemeHomOver f (imageStructureMorphism φ) :=
  ⟨φ.1.toImage, by rw [← Category.assoc, Scheme.Hom.toImage_imageι, φ.2]⟩

@[scoped simp] theorem ιPt_coe : (ιPt φ).1 = φ.1.imageι := rfl
@[scoped simp] theorem ψPt_coe : (ψPt φ).1 = φ.1.toImage := rfl

theorem comp_ψPt_ιPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (z : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp z (ψPt φ)) (ιPt φ) =
      NeronModelInfra.schemeHomOverComp z φ :=
  Subtype.ext (by simp [NeronModelInfra.schemeHomOverComp, Category.assoc])

theorem injective_comp_ιPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    Function.Injective
      (fun z : SchemeHomOver t (imageStructureMorphism φ) => NeronModelInfra.schemeHomOverComp z (ιPt φ)) := by
  intro a b h
  apply Subtype.ext
  have := congrArg Subtype.val h
  simpa [NeronModelInfra.schemeHomOverComp, cancel_mono] using this

variable
  (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
      M.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ))

include hφ in

theorem exists_law_image [QuasiCompact φ.1] :
    ∃ LC : RelativeGroupLaw k (imageStructureMorphism φ),
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (imageStructureMorphism φ)),
        NeronModelInfra.schemeHomOverComp (LC.mul t x y) (ιPt φ) =
          M.mul t (NeronModelInfra.schemeHomOverComp x (ιPt φ))
            (NeronModelInfra.schemeHomOverComp y (ιPt φ))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) (ψPt φ) =
          LC.mul t (NeronModelInfra.schemeHomOverComp x (ψPt φ))
            (NeronModelInfra.schemeHomOverComp y (ψPt φ))) := by
  obtain ⟨LC, hLC, -⟩ :=
    RelativeGroupLaw.exists_relativeGroupLaw_image_of_homomorphism_of_flat (R := k) M L φ hφ
  have hLC' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t (imageStructureMorphism φ)),
      NeronModelInfra.schemeHomOverComp (LC.mul t x y) (ιPt φ) =
        M.mul t (NeronModelInfra.schemeHomOverComp x (ιPt φ))
          (NeronModelInfra.schemeHomOverComp y (ιPt φ)) := fun t x y => hLC t x y
  refine ⟨LC, fun t x y => hLC' t x y, fun t x y => ?_⟩
  apply injective_comp_ιPt φ t
  change NeronModelInfra.schemeHomOverComp
      (NeronModelInfra.schemeHomOverComp (L.mul t x y) (ψPt φ)) (ιPt φ) =
    NeronModelInfra.schemeHomOverComp (LC.mul t _ _) (ιPt φ)
  rw [hLC', comp_ψPt_ιPt, comp_ψPt_ιPt, comp_ψPt_ιPt, hφ]

theorem isReduced_image [IsReduced G] [QuasiCompact φ.1] : IsReduced φ.1.image := by
  let U : H.affineOpens → (φ.1.image).Opens := fun V => φ.1.imageι ⁻¹ᵁ (V : H.Opens)
  have hU : IsOpenCover U := by
    rw [IsOpenCover, eq_top_iff]
    rintro c -
    obtain ⟨_, ⟨V, hV, rfl⟩, hcV, -⟩ :=
      H.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (φ.1.imageι c)) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hcV⟩
  haveI : ∀ V, IsReduced (((φ.1.image).openCoverOfIsOpenCover U hU).X V) := by
    intro V
    change IsReduced (U V : Scheme.{u})
    have hUV : IsAffineOpen (U V) := V.2.preimage φ.1.imageι
    haveI : IsAffine (U V : Scheme.{u}) := hUV
    haveI : _root_.IsReduced Γ(φ.1.image, U V) :=
      isReduced_of_injective _ (φ.1.toImage_app_injective V)
    haveI : _root_.IsReduced Γ((U V : Scheme.{u}), ⊤) :=
      isReduced_of_injective _ (U V).topIso.commRingCatIsoToRingEquiv.injective
    exact isReduced_of_isAffine_isReduced _
  exact IsReduced.of_openCover _ ((φ.1.image).openCoverOfIsOpenCover U hU)

end Image

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType f] [QuasiCompact f]
  {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] [QuasiCompact g]

theorem isClosedImmersion [IsReduced G] (L : RelativeGroupLaw k f) (M : RelativeGroupLaw k g)
    (φ : SchemeHomOver f g) [Mono φ.1]
    (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        M.mul t (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ)) :
    IsClosedImmersion φ.1 := by
  classical

  haveI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian G := ⟨⟩
  haveI : LocallyOfFiniteType φ.1 := by
    have : LocallyOfFiniteType (φ.1 ≫ g) := by rw [φ.2]; infer_instance
    exact locallyOfFiniteType_of_comp φ.1 g

  set ψ : G ⟶ φ.1.image := φ.1.toImage with hψdef
  have hψι : ψ ≫ φ.1.imageι = φ.1 := Scheme.Hom.toImage_imageι _
  haveI : Mono ψ := mono_of_mono_fac hψι
  haveI : LocallyOfFiniteType (imageStructureMorphism φ) := inferInstance
  haveI : QuasiCompact (imageStructureMorphism φ) := inferInstance
  haveI : IsLocallyNoetherian φ.1.image := LocallyOfFiniteType.isLocallyNoetherian (imageStructureMorphism φ)
  haveI : IsReduced φ.1.image := isReduced_image φ
  haveI : LocallyOfFiniteType ψ := by
    have : LocallyOfFiniteType (ψ ≫ φ.1.imageι) := by rw [hψι]; infer_instance
    exact locallyOfFiniteType_of_comp ψ φ.1.imageι

  have hcl : IsClosed (Set.range φ.1) :=
    RelativeGroupLaw.isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed L M φ hφ
  haveI hsurj : Surjective ψ := by
    refine ⟨fun c => ?_⟩
    have hc : φ.1.imageι c ∈ Set.range φ.1 := by
      rw [← hcl.closure_eq, ← Scheme.Hom.support_ker, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := hc
    refine ⟨x, φ.1.imageι.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hψι, hx]
  haveI : Nonempty φ.1.image := ⟨ψ (pt f (L.one _))⟩

  obtain ⟨LC, -, hψhom⟩ := exists_law_image L M φ hφ

  obtain ⟨U₀, hU₀ne, hflat₀⟩ :=
    AlgebraicGeometry.exists_nonempty_flat_preimage_iota_comp_of_isReduced_of_locallyOfFiniteType ψ

  haveI : Flat ψ := by
    let V : G.Opens := ψ ⁻¹ᵁ U₀
    have hVne : (V : Set G).Nonempty := by
      obtain ⟨c, hc⟩ := hU₀ne
      obtain ⟨x, rfl⟩ := hsurj.1 c
      exact ⟨x, hc⟩

    let r : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → (G ≅ G) := fun a => transIso L a
    have hcov := iUnion_image_transIso_hom_eq_univ L V.isOpen hVne
    apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) (fun a => (r a).hom ''ᵁ V)
    · rw [eq_top_iff]
      rintro x -
      have hx : x ∈ ⋃ a, (transIso L a).hom '' (V : Set G) := by rw [hcov]; trivial
      obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx
      exact Opens.mem_iSup.mpr ⟨a, hxa⟩
    · intro a
      have hint : (r a).hom ≫ ψ =
          ψ ≫ (transIso LC (NeronModelInfra.schemeHomOverComp a (ψPt φ))).hom :=
        transIso_hom_comp LC L (ψPt φ) hψhom a
      have e : ((r a).hom ''ᵁ V).ι ≫ ψ =
          ((r a).hom.isoImage V).inv ≫ (V.ι ≫ ψ) ≫
            (transIso LC (NeronModelInfra.schemeHomOverComp a (ψPt φ))).hom := by
        rw [Category.assoc, ← hint, ← Scheme.Hom.isoImage_inv_ι (r a).hom V]
        simp only [Category.assoc]
      rw [e]
      infer_instance

  haveI : IsIso ψ := Flat.isIso_of_surjective_of_mono ψ
  rw [← hψι]
  infer_instance

end Main

end GoodReductionJacobian.RelativeGroupLaw.MonoClosedImmersion
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian.RelativeGroupLaw.MonoClosedImmersion"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian.RelativeGroupLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.GoodReductionJacobian.RelativeGroupLaw.MonoClosedImmersion"

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType f] [QuasiCompact f]
    [IsReduced G] (L : RelativeGroupLaw k f)
    {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] [QuasiCompact g]
    (M : RelativeGroupLaw k g)
    (φ : SchemeHomOver f g) [Mono φ.1]
    (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        M.mul t (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ)) :
    IsClosedImmersion φ.1 :=
  GoodReductionJacobian.RelativeGroupLaw.MonoClosedImmersion.isClosedImmersion L M φ hφ
end S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType f] [QuasiCompact f]
    [IsReduced G] (L : RelativeGroupLaw k f)
    {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] [QuasiCompact g]
    (M : RelativeGroupLaw k g)
    (φ : SchemeHomOver f g) [Mono φ.1]
    (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        M.mul t (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ)) :
    IsClosedImmersion φ.1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one
attribute [-simp] GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.GoodReductionJacobian NeronSpecialFibreInfra TopologicalSpace"

universe u

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp RelativeGroupLaw RelativeGroupLaw.baseChange RelativeGroupLaw.isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "pointGroup mul_inv_cancel mul_assoc mul_one one mul_natural inv one_mul inv_mul_cancel mul baseChangeStr baseChangePointToBase baseChangePointEquiv baseChangePointToBase_comp_fibreRestrictAlong baseChange baseChangePointToBase_mul isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed"
namespace FaithfulAffine
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

section Units

variable {X : Scheme.{u}}

theorem isUnit_of_basicOpen_eq_top {s : Γ(X, ⊤)} (h : X.basicOpen s = ⊤) : IsUnit s := by
  apply X.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ
  intro x hx
  have : x ∈ X.basicOpen s := by rw [h]; trivial
  exact (X.mem_basicOpen_top s x).mp (by simpa using this)

theorem basicOpen_eq_top_iff (s : Γ(X, ⊤)) : X.basicOpen s = ⊤ ↔ IsUnit s :=
  ⟨isUnit_of_basicOpen_eq_top, fun h => X.basicOpen_of_isUnit h⟩

theorem range_subset_basicOpen_iff {T : Scheme.{u}} (x : T ⟶ X) (s : Γ(X, ⊤)) :
    Set.range x ⊆ (X.basicOpen s : Set X) ↔ IsUnit (x.appTop s) := by
  rw [← basicOpen_eq_top_iff, ← Scheme.preimage_basicOpen_top]
  constructor
  · intro h
    rw [eq_top_iff]
    rintro p -
    exact h ⟨p, rfl⟩
  · intro h
    rintro _ ⟨p, rfl⟩
    have : p ∈ x ⁻¹ᵁ X.basicOpen s := by rw [h]; trivial
    exact this

end Units

section GeneralLinear

variable (d : ℕ) (R : Type u) [CommRing R]

abbrev MatrixSpace : Scheme.{u} := 𝔸(ULift.{u} (Fin d × Fin d); Spec (CommRingCat.of R))

def coordMatrix : Matrix (Fin d) (Fin d) Γ(MatrixSpace d R, ⊤) :=
  Matrix.of fun i j => AffineSpace.coord (Spec (CommRingCat.of R)) (ULift.up (i, j))

def detSec : Γ(MatrixSpace d R, ⊤) := (coordMatrix d R).det

abbrev GLOpen : (MatrixSpace d R).Opens := (MatrixSpace d R).basicOpen (detSec d R)

abbrev GLS : Scheme.{u} := GLOpen d R

abbrev glStr : GLS d R ⟶ Spec (CommRingCat.of R) :=
  (GLOpen d R).ι ≫ (MatrixSpace d R ↘ Spec (CommRingCat.of R))

variable {d R}

def matOf {T : Scheme.{u}} (x : T ⟶ MatrixSpace d R) : Matrix (Fin d) (Fin d) Γ(T, ⊤) :=
  Matrix.of fun i j => x.appTop (AffineSpace.coord (Spec (CommRingCat.of R)) (ULift.up (i, j)))

theorem matOf_apply {T : Scheme.{u}} (x : T ⟶ MatrixSpace d R) (i j : Fin d) :
    matOf x i j = x.appTop (AffineSpace.coord (Spec (CommRingCat.of R)) (ULift.up (i, j))) := rfl

theorem matOf_eq_map {T : Scheme.{u}} (x : T ⟶ MatrixSpace d R) :
    matOf x = x.appTop.hom.mapMatrix (coordMatrix d R) :=
  Matrix.ext fun _ _ => rfl

theorem appTop_detSec {T : Scheme.{u}} (x : T ⟶ MatrixSpace d R) :
    x.appTop (detSec d R) = (matOf x).det := by
  rw [matOf_eq_map, detSec, ← RingHom.map_det]

theorem matOf_comp {T T' : Scheme.{u}} (ψ : T' ⟶ T) (x : T ⟶ MatrixSpace d R) :
    matOf (ψ ≫ x) = ψ.appTop.hom.mapMatrix (matOf x) := by
  ext i j
  simp [matOf_apply]

theorem matOf_homOfVector {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (m : Matrix (Fin d) (Fin d) Γ(T, ⊤)) :
    matOf (AffineSpace.homOfVector t (fun ij : ULift.{u} (Fin d × Fin d) => m ij.down.1 ij.down.2)) = m := by
  ext i j
  rw [matOf_apply, AffineSpace.homOfVector_appTop_coord]

variable {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}

theorem range_comp_ι_subset (x : SchemeHomOver t (glStr d R)) :
    Set.range (x.1 ≫ (GLOpen d R).ι) ⊆ (GLOpen d R : Set (MatrixSpace d R)) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, ← Scheme.Opens.range_ι (GLOpen d R)]
  exact Set.range_comp_subset_range _ _

theorem isUnit_det_matOf (x : SchemeHomOver t (glStr d R)) :
    IsUnit (matOf (x.1 ≫ (GLOpen d R).ι)).det := by
  rw [← appTop_detSec, ← range_subset_basicOpen_iff]
  exact range_comp_ι_subset x

def pts (x : SchemeHomOver t (glStr d R)) : GL (Fin d) Γ(T, ⊤) :=
  Matrix.GeneralLinearGroup.mk'' (matOf (x.1 ≫ (GLOpen d R).ι)) (isUnit_det_matOf x)

theorem coe_pts (x : SchemeHomOver t (glStr d R)) :
    ((pts x : GL (Fin d) Γ(T, ⊤)) : Matrix (Fin d) (Fin d) Γ(T, ⊤)) = matOf (x.1 ≫ (GLOpen d R).ι) :=
  rfl

def homOfMatrix (t : T ⟶ Spec (CommRingCat.of R)) (m : Matrix (Fin d) (Fin d) Γ(T, ⊤)) :
    T ⟶ MatrixSpace d R :=
  AffineSpace.homOfVector t (fun ij : ULift.{u} (Fin d × Fin d) => m ij.down.1 ij.down.2)

theorem homOfMatrix_over (m : Matrix (Fin d) (Fin d) Γ(T, ⊤)) :
    homOfMatrix t m ≫ (MatrixSpace d R ↘ Spec (CommRingCat.of R)) = t :=
  AffineSpace.homOfVector_over _ _

theorem matOf_homOfMatrix (m : Matrix (Fin d) (Fin d) Γ(T, ⊤)) : matOf (homOfMatrix t m) = m :=
  matOf_homOfVector t m

theorem range_homOfMatrix_subset (m : GL (Fin d) Γ(T, ⊤)) :
    Set.range (homOfMatrix t (m : Matrix (Fin d) (Fin d) Γ(T, ⊤))) ⊆ Set.range (GLOpen d R).ι := by
  rw [Scheme.Opens.range_ι, range_subset_basicOpen_iff, appTop_detSec, matOf_homOfMatrix]
  exact Matrix.isUnits_det_units m

def ofPts (t : T ⟶ Spec (CommRingCat.of R)) (m : GL (Fin d) Γ(T, ⊤)) :
    SchemeHomOver t (glStr d R) :=
  ⟨IsOpenImmersion.lift (GLOpen d R).ι (homOfMatrix t (m : Matrix (Fin d) (Fin d) Γ(T, ⊤)))
      (range_homOfMatrix_subset m), by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, homOfMatrix_over]⟩

theorem ofPts_comp_ι (m : GL (Fin d) Γ(T, ⊤)) :
    (ofPts t m).1 ≫ (GLOpen d R).ι = homOfMatrix t (m : Matrix (Fin d) (Fin d) Γ(T, ⊤)) :=
  IsOpenImmersion.lift_fac _ _ _

theorem pts_ofPts (m : GL (Fin d) Γ(T, ⊤)) : pts (ofPts t m) = m := by
  apply Units.ext
  rw [coe_pts, ofPts_comp_ι, matOf_homOfMatrix]

theorem ofPts_pts (x : SchemeHomOver t (glStr d R)) : ofPts t (pts x) = x := by
  apply Subtype.ext
  rw [← cancel_mono (GLOpen d R).ι, ofPts_comp_ι, homOfMatrix]
  apply AffineSpace.hom_ext
  · rw [AffineSpace.homOfVector_over, Category.assoc]
    exact x.2.symm
  · intro ij
    rw [AffineSpace.homOfVector_appTop_coord]
    rfl

theorem pts_injective : Function.Injective (pts (d := d) (R := R) (t := t)) := by
  intro x y h
  rw [← ofPts_pts x, ← ofPts_pts y, h]

theorem pts_schemeHomOverComp {T' : Scheme.{u}} (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t (glStr d R)) :
    pts (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
      Matrix.GeneralLinearGroup.map ψ.appTop.hom (pts x) := by
  apply Units.ext
  change matOf ((ψ ≫ x.1) ≫ (GLOpen d R).ι) = ψ.appTop.hom.mapMatrix (matOf (x.1 ≫ (GLOpen d R).ι))
  rw [Category.assoc, matOf_comp]

theorem schemeHomOverComp_ofPts {T' : Scheme.{u}} (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (m : GL (Fin d) Γ(T, ⊤)) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (ofPts t m) =
      ofPts t' (Matrix.GeneralLinearGroup.map ψ.appTop.hom m) := by
  apply pts_injective
  rw [pts_schemeHomOverComp, pts_ofPts, pts_ofPts]

variable (d R)

def glLaw : RelativeGroupLaw R (glStr d R) where
  mul t x y := ofPts t (pts x * pts y)
  one t := ofPts t 1
  inv t x := ofPts t (pts x)⁻¹
  mul_assoc t x y z := by simp only [pts_ofPts, _root_.mul_assoc]
  one_mul t x := by simp only [pts_ofPts, _root_.one_mul, ofPts_pts]
  mul_one t x := by simp only [pts_ofPts, _root_.mul_one, ofPts_pts]
  inv_mul_cancel t x := by simp only [pts_ofPts, _root_.inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    rw [schemeHomOverComp_ofPts, map_mul, ← pts_schemeHomOverComp, ← pts_schemeHomOverComp]

variable {d R}

@[scoped simp] theorem pts_mul (x y : SchemeHomOver t (glStr d R)) :
    pts ((glLaw d R).mul t x y) = pts x * pts y := pts_ofPts _

scoped instance : IsAffine (GLS d R) := inferInstance

scoped instance : LocallyOfFiniteType (glStr d R) := inferInstance

scoped instance : QuasiCompact (glStr d R) := inferInstance

end GeneralLinear

section Representation

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f) (d : ℕ)
  (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
    SchemeHomOver t f → GL (Fin d) Γ(T, ⊤))

def univMatrix : GL (Fin d) Γ(G, ⊤) := ρ f ⟨𝟙 G, Category.id_comp f⟩

def repPt : SchemeHomOver f (glStr d k) := ofPts f (univMatrix d ρ)

variable
  (hnat : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f),
    ρ t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
      Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ t x))

include hnat in

theorem rho_eq_map_univMatrix {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t f) :
    ρ t x = Matrix.GeneralLinearGroup.map x.1.appTop.hom (univMatrix d ρ) := by
  have h := hnat f t x.1 x.2 ⟨𝟙 G, Category.id_comp f⟩
  have h1 : GoodReductionJacobian.schemeHomOverComp x.1 x.2 ⟨𝟙 G, Category.id_comp f⟩ = x :=
    Subtype.ext (Category.comp_id _)
  rw [h1] at h
  exact h

include hnat in

theorem pts_schemeHomOverComp_repPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t f) :
    pts (NeronModelInfra.schemeHomOverComp x (repPt d ρ)) = ρ t x := by
  have h : NeronModelInfra.schemeHomOverComp x (repPt d ρ) =
      GoodReductionJacobian.schemeHomOverComp x.1 x.2 (repPt d ρ) := rfl
  rw [h, repPt, schemeHomOverComp_ofPts, pts_ofPts, rho_eq_map_univMatrix d ρ hnat]

variable
  (hmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
    ρ t (L.mul t x y) = ρ t x * ρ t y)
  (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
    ρ t x = 1 → x = L.one t)

include hnat hmul in

theorem repPt_hom {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (L.mul t x y) (repPt d ρ) =
      (glLaw d k).mul t (NeronModelInfra.schemeHomOverComp x (repPt d ρ))
        (NeronModelInfra.schemeHomOverComp y (repPt d ρ)) := by
  apply pts_injective
  rw [pts_mul, pts_schemeHomOverComp_repPt d ρ hnat, pts_schemeHomOverComp_repPt d ρ hnat,
    pts_schemeHomOverComp_repPt d ρ hnat, hmul]

include hmul hker in

theorem eq_of_rho_eq {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) {x y : SchemeHomOver t f}
    (h : ρ t x = ρ t y) : x = y := by
  letI := L.pointGroup t
  have hone : ρ t (L.one t) = 1 := by
    have h1 : ρ t (L.one t) * ρ t (L.one t) = ρ t (L.one t) := by
      rw [← hmul, L.one_mul]
    exact mul_left_cancel (a := ρ t (L.one t)) (by rw [h1, _root_.mul_one])
  let φ : SchemeHomOver t f →* GL (Fin d) Γ(T, ⊤) :=
    { toFun := ρ t, map_one' := hone, map_mul' := hmul t }
  have hxy : φ (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, show φ x = φ y from h, _root_.mul_inv_cancel]
  have h2 : x * y⁻¹ = 1 := hker t _ hxy
  exact mul_inv_eq_one.mp h2

include hnat hmul hker in

theorem mono_repPt : Mono (repPt d ρ).1 := by
  refine ⟨fun {T} x y hxy => ?_⟩
  have ht : y ≫ f = x ≫ f := by
    rw [← (repPt d ρ).2, ← Category.assoc, ← hxy, Category.assoc]
  have h : ρ (x ≫ f) ⟨x, rfl⟩ = ρ (x ≫ f) ⟨y, ht⟩ := by
    rw [← pts_schemeHomOverComp_repPt d ρ hnat, ← pts_schemeHomOverComp_repPt d ρ hnat]
    congr 1
    exact Subtype.ext hxy
  exact congrArg Subtype.val (eq_of_rho_eq L d ρ hmul hker (x ≫ f) h)

end Representation

section BaseChange

variable {k : Type u} [Field k] {K : Type u} [Field K]
  (ι₀ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
  {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} (M : RelativeGroupLaw k g)
  (φ : SchemeHomOver f g)
  (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
      M.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ))

include hφ in

theorem hom_fibreRestrictAlong {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (x y : SchemeHomOver t (baseChangeStr ι₀ f)) :
    NeronModelInfra.schemeHomOverComp ((L.baseChange ι₀).mul t x y) (fibreRestrictAlong ι₀ g f φ) =
      (M.baseChange ι₀).mul t
        (NeronModelInfra.schemeHomOverComp x (fibreRestrictAlong ι₀ g f φ))
        (NeronModelInfra.schemeHomOverComp y (fibreRestrictAlong ι₀ g f φ)) := by
  apply (baseChangePointEquiv ι₀ (f := g) t).injective
  change baseChangePointToBase ι₀ _ = baseChangePointToBase ι₀ _
  rw [baseChangePointToBase_comp_fibreRestrictAlong, baseChangePointToBase_mul, hφ,
    baseChangePointToBase_mul, baseChangePointToBase_comp_fibreRestrictAlong,
    baseChangePointToBase_comp_fibreRestrictAlong]

theorem mono_fibreRestrictAlong [Mono φ.1] : Mono (fibreRestrictAlong ι₀ g f φ).1 := by
  refine ⟨fun {Z} a b hab => ?_⟩
  apply pullback.hom_ext
  · rw [← cancel_mono φ.1, Category.assoc, Category.assoc,
      ← fibreRestrictAlong_coe_comp_fst ι₀ g f φ, reassoc_of% hab]
  · rw [← fibreRestrictAlong_coe_comp_snd ι₀ g f φ, reassoc_of% hab]

theorem isPullback_fibreRestrictAlong :
    IsPullback (fibreRestrictAlong ι₀ g f φ).1 (pullback.fst f ι₀) (pullback.fst g ι₀) φ.1 := by
  refine IsPullback.of_right ?_ (fibreRestrictAlong_coe_comp_fst ι₀ g f φ)
    (IsPullback.of_hasPullback g ι₀).flip
  rw [fibreRestrictAlong_coe_comp_snd, φ.2]
  exact (IsPullback.of_hasPullback f ι₀).flip

end BaseChange

section Main

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] [Smooth f]

theorem isAffine (L : RelativeGroupLaw k f) (d : ℕ)
    (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
      SchemeHomOver t f → GL (Fin d) Γ(T, ⊤))
    (hmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      ρ t (L.mul t x y) = ρ t x * ρ t y)
    (hnat : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f),
      ρ t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
        Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ t x))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      ρ t x = 1 → x = L.one t) :
    IsAffine G := by

  let μ : SchemeHomOver f (glStr d k) := repPt d ρ
  have hμ := fun {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f) =>
    repPt_hom L d ρ hnat hmul t x y
  haveI : Mono μ.1 := mono_repPt L d ρ hnat hmul hker
  haveI : LocallyOfFiniteType μ.1 := by
    have : LocallyOfFiniteType (μ.1 ≫ glStr d k) := by rw [μ.2]; infer_instance
    exact locallyOfFiniteType_of_comp μ.1 (glStr d k)

  let K : Type u := AlgebraicClosure k
  let ι₀ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  haveI : Surjective ι₀ := ⟨fun s => ⟨(default : Spec (CommRingCat.of K)), Subsingleton.elim _ _⟩⟩
  let μ' := fibreRestrictAlong ι₀ (glStr d k) f μ
  haveI : Mono μ'.1 := mono_fibreRestrictAlong ι₀ μ
  haveI : IsReduced (pullback f ι₀) :=
    Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (pullback.snd f ι₀)
  haveI : IsClosedImmersion μ'.1 :=
    RelativeGroupLaw.isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed
      (L.baseChange ι₀) ((glLaw d k).baseChange ι₀) μ' (hom_fibreRestrictAlong ι₀ L (glLaw d k) μ hμ)

  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (pullback.fst (glStr d k) ι₀) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  haveI : UniversallyClosed μ.1 :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (isPullback_fibreRestrictAlong ι₀ μ) hQ inferInstance
  haveI : IsProper μ.1 := {}
  haveI : IsClosedImmersion μ.1 := (IsClosedImmersion.iff_isProper_and_mono μ.1).mpr ⟨inferInstance, inferInstance⟩
  exact isAffine_of_isAffineHom μ.1

end Main

end GoodReductionJacobian.RelativeGroupLaw.FaithfulAffine
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.GoodReductionJacobian.RelativeGroupLaw.FaithfulAffine"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.GoodReductionJacobian.RelativeGroupLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.GoodReductionJacobian.RelativeGroupLaw.FaithfulAffine"

theorem solution
    {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [QuasiCompact f] [Smooth f] (L : RelativeGroupLaw k f) (d : ℕ)
    (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
      SchemeHomOver t f → GL (Fin d) Γ(T, ⊤))
    (hmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      ρ t (L.mul t x y) = ρ t x * ρ t y)
    (hnat : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f),
      ρ t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
        Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ t x))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      ρ t x = 1 → x = L.one t) :
    IsAffine G :=
  GoodReductionJacobian.RelativeGroupLaw.FaithfulAffine.isAffine L d ρ hmul hnat hker
end S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one
end FermatProofs
end
section
attribute [-simp] NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq
attribute [-simp] JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp GoodReductionJacobian"

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one
    {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [QuasiCompact f] [Smooth f] (L : RelativeGroupLaw k f) (d : ℕ)
    (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
      SchemeHomOver t f → GL (Fin d) Γ(T, ⊤))
    (hmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      ρ t (L.mul t x y) = ρ t x * ρ t y)
    (hnat : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f),
      ρ t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
        Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ t x))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      ρ t x = 1 → x = L.one t) :
    IsAffine G := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one.solution
end
