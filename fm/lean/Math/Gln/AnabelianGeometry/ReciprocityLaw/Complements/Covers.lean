import Gln.AnabelianGeometry.ReciprocityLaw.Complements.CoverField
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.CoverSchemes
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open CategoryTheory AlgebraicGeometry Schemes SectionsAndComplements.SchemesToFields

namespace Covers
variable {K : Type} [Field K] [NumberField K] {X : Extension K} {C : SmoothCurve K}

def IsGenericCover (M : X.Model K) (G : GenericPoint C.X M.C) (Y : X.Level) (D : SmoothCurve Y.L) :
    Prop :=
  ∃ (π : D.X.left ⟶ C.X.left) (h : IsFinite π ∧ Etale π)
    (z : (fib (sp (algebraMap M.C.F M.C.Ω) ≫ G.η)).obj ⟨.mk π, h⟩),
    π ≫ C.X.hom = D.X.hom ≫ sp (algebraMap K Y.L) ∧
    lft z ≫ D.X.hom = sp (M.θ.comp (Y.τ.toRingHom.comp (algebraMap Y.L _))) ∧
    ∀ s : M.C.Ω ≃ₐ[M.C.F] M.C.Ω, sp (s : M.C.Ω →+* M.C.Ω) ≫ lft z = lft z ↔ M.f s ∈ Y.R

theorem fixes_iff {k : Type} [Field k] {C : Over (Spec (.of k))} {F : FieldCurve k}
    {G : GenericPoint C F} {ξ : SectionsAndComplements.GeomPoint C} (P : Comparison G ξ) (s : F.Ω ≃ₐ[F.F] F.Ω)
    {Z : SectionsAndComplements.Cover C} (z : (fib (sp (algebraMap F.F F.Ω) ≫ G.η)).obj Z) :
    (P.φ s).hom.app Z (P.path.hom.app Z z) = P.path.hom.app Z z ↔
      sp (s : F.Ω →+* F.Ω) ≫ lft z = lft z := by
  let z' := (galAut F.Ω G.η s).hom.app Z z
  exact (P.φ_apply s Z z z' rfl).congr_left.trans <|
    ((P.path.app Z).toEquiv.injective.eq_iff (a := z') (b := z)).trans
      ⟨congrArg lft, fibre_point_ext (y := z')⟩

theorem exists_model_covers (I : X.Identification C) : ∃ (M : X.Model K) (G : GenericPoint C.X M.C),
    ∀ Y D, I.IsCover Y D ↔ IsGenericCover M G Y D := by
  obtain ⟨F, ⟨G⟩⟩ := fieldOfCurve K C.X C.isSmoothCurve
  obtain ⟨P, hP⟩ := exists_comparison G C.isSmoothCurve I.ξ
  obtain ⟨hker, hmap⟩ := (Join.bijOn_iff P I.f.toMonoidHom X.Δ).1 <| I.f.toEquiv.bijOn fun γ =>
    ⟨fun h => (congrArg (SectionsAndComplements.Above γ) h).mp (I.above γ), above_unique (I.above γ)⟩
  refine ⟨{
    C := F
    θ := P.ι.toRingHom
    θ_algebraMap := P.ι.commutes
    f := I.f.toMonoidHom.comp P.φ
    continuous := I.f.continuous.comp P.continuous
    proj_apply := fun s y => ((P.above_iff s _).1 (I.above _) y).symm
    ker := hker
    map := hmap
    cuspGroups := SetLike.coe_injective.image_injective (I.cuspGroups.trans
      (Join.image_cuspidalInertia P cuspidalInertiaEq C.isSmoothCurve I.f.toMonoidHom)) },
    G, fun Y D => exists₂_congr fun π h => ?_⟩
  refine (P.path.app ⟨.mk π, h⟩).toEquiv.surjective.exists.trans <| exists_congr fun z =>
    and_congr_right fun hπ => and_congr ?_ <| P.surjective.forall.trans <|
      forall_congr' fun s => iff_congr (fixes_iff P s z) Iff.rfl
  exact Iff.trans ⟨congrArg (sp P.ι.toRingHom ≫ ·), specMap_cancel₂ _⟩
    (Eq.congr (hP _ z Y.L D.X.hom hπ.symm) (sp_comp _ _))

variable {M : X.Model K} (G : GenericPoint C.X M.C) {Y : X.Level} {E : FieldCurve Y.L}
  [Algebra M.C.F E.F] {i : E.F →ₐ[M.C.F] M.C.Ω} (h : IsLevelField M Y E i)
include h

theorem IsLevelField.exists_cover : ∃ D, IsGenericCover M G Y D := by
  obtain ⟨η, hη, _, _, hcusps⟩ := G
  obtain ⟨G, rfl⟩ := Compare.exists_generic C.isSmoothCurve η hη
  have := h.finiteDimensional
  have e := IsAlgClosure.equiv M.C.F (AlgebraicClosure M.C.F) M.C.Ω
  have hunr (x) : e.symm (i x) ∈ SectionsAndComplements.FunctionField₂.unr K M.C.F M.C.cusps :=
    (Compare.mem_unr_iff e _).2 fun s hs => by
      rw [e.apply_symm_apply]
      exact (h.fixes s).2 ((MonoidHom.mem_ker.1 (M.ker.ge hs).1).symm ▸ one_mem Y.R) x
  obtain ⟨Z, y, hy⟩ := exists_isNorm G G.isCurve E.F (S := M.C.cusps)
    (fun v hv => hcusps v hv.ne hv.mem)
    ((e.symm.toAlgHom.comp i).codRestrict (SectionsAndComplements.FunctionField₂.unr K M.C.F M.C.cusps).toSubalgebra hunr)
  obtain ⟨c, hc, hyc⟩ : ∃ c : Z.obj.left ⟶ Spec (.of Y.L),
      Z.obj.hom ≫ C.X.hom = c ≫ sp (algebraMap K Y.L) ∧ lft y ≫ c = sp (algebraMap Y.L E.F) := by
    obtain ⟨Z', c, hc, H⟩ := exists_const_cover (X := C.X) Y.L
    obtain ⟨y', hy'⟩ := H _ (G.ext E.F) (sp (algebraMap Y.L E.F)) (by
      rw [Category.assoc, G.overK, sp_comp, sp_comp]
      exact congrArg sp (RingHom.ext h.algebraMap_eq))
    obtain ⟨u, rfl⟩ := hy.desc Z' y'
    exact ⟨u.hom.left ≫ c, by rw [Category.assoc, hc, Over.w_assoc], hy'⟩
  have smooth : SmoothOfRelativeDimension 1 (Over.mk c).hom :=
    smooth_of_comp (k := K) c (hc ▸ smoothOfRelativeDimension_comp 0 1 Z.obj.hom C.X.hom)
  have : IsSeparated (c ≫ sp (algebraMap K Y.L)) := hc ▸ inferInstance
  have : QuasiCompact (c ≫ sp (algebraMap K Y.L)) := hc ▸ inferInstance
  have : ∀ x, IsDomain (Z.obj.left.presheaf.stalk x) := fun x =>
    (stalk_of_smooth (X := Over.mk c) x).1
  have := isReduced_of_isReduced_stalk Z.obj.left
  have := isDominant_of_isNorm hy
  have := Model.geometricallyIntegral_of_isDominant E.constants c (lft y) hyc
  let z := (fibMap _ (G.specMap_comp_ext i)).app Z y
  refine ⟨{
    X := .mk c
    smooth
    separated := IsSeparated.of_comp c (sp (algebraMap K Y.L))
    quasiCompact := QuasiCompact.of_comp c (sp (algebraMap K Y.L))
    connected := Model.geometricallyConnected_of_geometricallyIntegral c },
    Z.obj.hom, Z.property, z, hc, ?_, fun s => .trans ?_ (h.fixes s)⟩
  · change (sp (i : E.F →+* M.C.Ω) ≫ lft y) ≫ c = _
    rw [Category.assoc, hyc, sp_comp]
    exact congrArg sp (RingHom.ext h.constants)
  · change sp _ ≫ sp (i : E.F →+* M.C.Ω) ≫ lft y = sp (i : E.F →+* M.C.Ω) ≫ lft y ↔ _
    rw [specMap_comp_assoc₂]
    exact ⟨fun hs => AlgHom.congr_fun
      ((hy.points M.C.Ω z).unique (y₁ := s.toAlgHom.comp i) (y₂ := i) hs rfl),
      fun hs => congrArg (sp · ≫ lft y) (RingHom.ext hs)⟩

theorem IsLevelField.nonempty_genericPoint {D : SmoothCurve Y.L} (hD : IsGenericCover M G Y D) :
    Nonempty (GenericPoint D.X E) := by
  obtain ⟨π, ⟨_, _⟩, z, -, hz, hs⟩ := hD
  have := G.isPreimmersion
  have := G.isDominant
  obtain ⟨ζ, hζ, e⟩ := exists_isPreimmersion i π G.η (lft z) (lift_comp_coverHom z) fun s =>
    (hs s).trans (h.fixes s).symm
  have hπ : ζ ≫ π = sp (algebraMap M.C.F E.F) ≫ G.η := specMap_cancel₂ (i : E.F →+* M.C.Ω) <| by
    rw [specMap_comp_assoc₂, i.comp_algebraMap, ← Category.assoc, e]
    exact lift_comp_coverHom z
  have : IsDominant (sp (algebraMap M.C.F E.F)) := Model.isDominant_specMap (RingHom.injective _)
  have : IsDominant (ζ ≫ π) := hπ ▸ inferInstance
  have := GeometricallyConnected.connectedSpace_of_subsingleton D.X.hom
  have := isIntegral_of_smooth (X := D.X)
  refine ⟨ζ, specMap_cancel₂ (i : E.F →+* M.C.Ω) ?_, hζ, isDominant_of_comp π ζ, fun v hv hL => ?_⟩
  · rw [← Category.assoc, e, sp_comp]
    exact hz.trans (congrArg sp (RingHom.ext h.constants).symm)
  · obtain ⟨h₁, h₂, h₃⟩ := h.place hv hL
    refine h₃.not.trans ((G.notMem_cusps _ h₁ h₂).trans (.trans ?_ (hasCentre_comp_iff π ζ v)))
    rw [hπ]
    exact (Cusps.hasCentre_specMap_comp _ _ _).symm

end Covers

theorem coverExists : CoverExists := by
  intro K _ _ X C I Y
  obtain ⟨M, G, hI⟩ := Covers.exists_model_covers I
  obtain ⟨N, _, i, h⟩ := Covers.exists_isLevelField M Y
  exact (h.exists_cover G).imp fun D => (hI Y D).2

theorem modelOfCover : ModelOfCover := by
  intro K _ _ X C I Y D hD
  obtain ⟨M, G, hI⟩ := Covers.exists_model_covers I
  obtain ⟨N, _, i, h⟩ := Covers.exists_isLevelField M Y
  exact ⟨N, h.nonempty_genericPoint G ((hI Y D).1 hD)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
