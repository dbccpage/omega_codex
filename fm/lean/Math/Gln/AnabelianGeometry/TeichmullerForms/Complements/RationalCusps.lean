import Gln.AnabelianGeometry.TeichmullerForms.Complements.ParametersStatement
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Extension
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.GenusConstants
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Points
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Constants

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Parameters
open CategoryTheory AlgebraicGeometry IsLocalRing AnabelianReciprocityLaw AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Model AnabelianReciprocityLaw.Complements
open AnabelianReciprocityLaw.Layers.Constants (compositum toCompositum)
open ProPGrothendieck.FW (Pl Fn)
open scoped Pointwise

variable {K : Type} [Field K] {C : SmoothCurve K} (P : C.Completion)

def boundary : Set (Spec (.of (AlgebraicClosure K)) ⟶ P.curve.X.left) :=
  {p | p ≫ P.curve.X.hom = specMap (algebraMap K _) ∧ ¬ ∃ l, l ≫ P.j.left = p}

theorem bijOn_boundary : Set.BijOn (fun x : SectionsAndComplements.GeomPoint P.curve.X => x.left)
    (Set.range fun x : SectionsAndComplements.GeomPoint C.X => x ≫ P.j)ᶜ (boundary P) := by
  refine ⟨fun x hx => ⟨Over.w x, fun ⟨l, hl⟩ => ?_⟩, fun _ _ _ _ => Over.OverMorphism.ext,
    fun p hp => ⟨Over.homMk p hp.1, fun ⟨x, hx⟩ => hp.2 ⟨x.left, congr(($hx).left)⟩, rfl⟩⟩
  have : l ≫ C.X.hom = specMap (algebraMap K _) := by
    rw [← Over.w P.j, ← Category.assoc, hl]
    exact Over.w x
  exact hx ⟨Over.homMk l this, Over.OverMorphism.ext hl⟩

theorem hasType_iff_boundary {g n : ℕ} :
    P.HasType g n ↔ SectionsAndComplements.genus P.curve.X = g ∧ (boundary P).encard = n :=
  and_congr_right' (Set.encard_congr (bijOn_boundary P).equiv).congr_left

theorem addsRationalPoints_iff : AddsRationalPoints P ↔
    ∀ p ∈ boundary P, ∃ y, y ≫ P.curve.X.hom = 𝟙 _ ∧ specMap (algebraMap K _) ≫ y = p := by
  refine ⟨fun h p hp => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (bijOn_boundary P).2.2 hp
    obtain ⟨y, rfl⟩ := h x hx
    exact ⟨y.left, Over.w y, rfl⟩
  · obtain ⟨y, hy, h⟩ := h _ ((bijOn_boundary P).1 hx)
    exact ⟨Over.homMk y hy, Over.OverMorphism.ext h⟩

theorem eq_of_centre_eq {Z : Scheme.{0}} {f : Z ⟶ Spec (.of K)} {p q : Spec (.of K) ⟶ Z}
    (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _) (h : centre p = centre q) : p = q := by
  have key (p : Spec (.of K) ⟶ Z) (x) (h : centre p = x) : ∃ φ, Spec.map φ ≫ Z.fromSpecResidueField x = p := by
    subst h
    exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Z p⟩
  generalize h' : centre q = x at h
  obtain ⟨φ, rfl⟩ := key p x h
  obtain ⟨ψ, rfl⟩ := key q x h'
  obtain ⟨ι, hι⟩ := Spec.map_surjective (Z.fromSpecResidueField x ≫ f)
  rw [Category.assoc, ← hι, ← Spec.map_comp, ← Spec.map_id, Spec.map_inj] at hp hq
  have : Mono φ := ConcreteCategory.mono_of_injective _ φ.hom.injective
  have : φ ≫ ι = 𝟙 _ := by rw [← cancel_mono φ, Category.assoc, hp, Category.comp_id, Category.id_comp]
  rw [← Category.id_comp ψ, ← this, Category.assoc, hq, Category.comp_id]

theorem isCentre_of_comap {F M : Type} [Field F] [Field M] {Z : Scheme.{0}} {η : Spec (.of F) ⟶ Z}
    {i : F →+* M} {W : ValuationSubring M} {x : Z} (h : IsCentre η (W.comap i) x) :
    IsCentre (specMap i ≫ η) W x := by
  obtain ⟨c, rfl, rfl⟩ := h
  let r : W.comap i →+* W := i.restrict _ _ fun _ h => h
  have : IsLocalHom r := ⟨fun a => not_imp_not.1 fun h => (W.valuation_lt_one_iff _).2 <|
    (Layers.Places.valuation_comap_lt_one_iff W i a).1 (((W.comap i).valuation_lt_one_iff a).1 h)⟩
  exact ⟨specMap r ≫ c, by rw [specMap_comp_assoc, specMap_comp_assoc]; rfl,
    congrArg c (comap_closedPoint r)⟩

variable [CharZero K] {P} {D : FieldCurve K}

theorem place_unique {κ M : Type} [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Field M] [Algebra K M]
    [Algebra D.F M] [Algebra κ M] [IsScalarTower K D.F M] [IsScalarTower K κ M]
    [Algebra.IsPushout K D.F κ M] (hM : Fn κ M) (G : GenericPoint C.X D) (hP : AddsRationalPoints P)
    {v : ValuationSubring D.F} (hv : v ≠ ⊤) (hK : ∀ c, algebraMap K D.F c ∈ v) (hc : v ∈ D.cusps) :
    {W : Pl κ M | W.1.comap (algebraMap D.F M) = v}.Subsingleton := by
  obtain ⟨⟨_, hη, _, _, _⟩, rfl⟩ := (curvesOver K).generic C P D G
  obtain ⟨e, he⟩ := Points.exists_equiv_geometricPoints P.curve.X.hom (G.η ≫ P.j.left) hη κ M hM
  obtain ⟨c, hη⟩ := Complements.Curves.hasCentre_of_isProper hη hK
  have key (W : Pl κ M) (hW : W.1.comap (algebraMap D.F M) = v) :
      ∃ y, y ≫ P.curve.X.hom = 𝟙 _ ∧ specMap (algebraMap K _) ≫ y = (e W).1 ∧ centre y = centre c := by
    have h : centre (e W).1 = centre c :=
      IsCentre.unique P.curve.X.hom (he W) (isCentre_of_comap (by subst hW; exact ⟨c, hη, rfl⟩))
    obtain ⟨y, hy, h'⟩ := (addsRationalPoints_iff P).1 hP _ ⟨(e W).2, fun ⟨l, hl⟩ => by
      obtain ⟨c, rfl⟩ := exists_lift_of_centre_mem P.j.left (g := c) ⟨centre l, (congrArg centre hl).trans h⟩
      exact (G.notMem_cusps v hv hK).2 ⟨c, (cancel_mono P.j.left).1 hη⟩ hc⟩
    refine ⟨y, hy, h', ?_⟩
    rw [← h, ← h']
    exact congrArg y (Subsingleton.elim _ _)
  intro W hW W' hW'
  obtain ⟨y, hy, h, hc⟩ := key W hW
  obtain ⟨y', hy', h', hc'⟩ := key W' hW'
  exact e.injective (Subtype.ext (by rw [← h, ← h', eq_of_centre_eq hy hy' (hc.trans hc'.symm)]))

open IntermediateField in
variable (D) in
theorem isPushout_compositum (κ : Type) [Field κ] [Algebra K κ] [Algebra.IsAlgebraic K κ] [Algebra κ D.Ω]
    [IsScalarTower K κ D.Ω] [Algebra D.F (compositum D κ)] [IsScalarTower K D.F (compositum D κ)]
    (h : algebraMap D.F (compositum D κ) = toCompositum D κ) : Algebra.IsPushout K κ D.F (compositum D κ) := by
  refine Genus.isPushout_of_adjoin D.constants (lift_injective _ ?_)
  rw [lift_adjoin, lift_top, ← Set.range_comp, h]
  exact congrArg (adjoin _) (Subtype.range_coe (s := (D.F : Set D.Ω)))

theorem exists_geometric_smul_eq (G : GenericPoint C.X D) (hP : AddsRationalPoints P)
    {V : ValuationSubring D.Ω} (hV : V ∈ D.places) (hc : V.comap (algebraMap D.F D.Ω) ∈ D.cusps)
    (s : D.Ω ≃ₐ[D.F] D.Ω) : ∃ d ∈ D.geometric, d • V = s • V := by
  let κ := algebraicClosure K D.Ω
  let := (toCompositum D κ).toAlgebra
  have : IsScalarTower K D.F (compositum D κ) := .of_algebraMap_eq fun _ => rfl
  have := (isPushout_compositum D κ rfl).symm
  have top {V} (hV : V ∈ D.places) (h : ∀ a : D.F, a.1 ∈ V) : False := hV.1 <| top_unique fun z _ =>
    Layers.Places.mem_of_isAlgebraic (F := D.F) (V := V) h (Algebra.IsAlgebraic.isAlgebraic z)
  let W {V} (hV : V ∈ D.places) : Pl κ (compositum D κ) :=
    ⟨V.comap (algebraMap _ D.Ω), fun c => hV.2 _ (mem_algebraicClosure_iff.1 c.2),
      fun h => top hV fun a => h.ge (ValuationSubring.mem_top (toCompositum D κ a))⟩
  have hM : Fn κ (compositum D κ) := ⟨IntermediateField.fg_top_iff.2
    (IntermediateField.essFiniteType_iff.2 (Layers.Constants.fg_compositum D κ)),
    Layers.Constants.trdeg_compositum D κ⟩
  have : W hV = W (D.smul_mem_places hV s) :=
    place_unique hM G hP (fun h => top hV fun a => h.ge (ValuationSubring.mem_top a))
      (fun c => hV.2 _ (isAlgebraic_algebraMap c)) hc rfl (D.comap_smul V s)
  obtain ⟨d, hd⟩ := (Layers.Constants.baseChange D κ).exists_smul_eq (V := V) (W := s • V)
    (congrArg Subtype.val this)
  exact ⟨Layers.Constants.restrict D κ d, (D.mem_geometric _).2 fun x hx =>
    (d.restrictScalars κ).commutes ⟨x, mem_algebraicClosure_iff.2 hx⟩, hd⟩

theorem hasRationalCusps {X : Extension K} (I : X.Identification C) (hP : AddsRationalPoints P) :
    HasRationalCusps X := fun J hJ e => by
  obtain ⟨M, ⟨G⟩⟩ := exists_model I
  obtain ⟨V, hV, hc, hJ⟩ := M.cuspGroups.le hJ
  obtain ⟨s, hs⟩ := M.C.exists_lift ⟨M.θ, M.θ_algebraMap⟩ (X.proj e)
  replace hs : X.proj e = X.proj (M.f s) :=
    AlgEquiv.ext fun y => M.θ.injective ((hs y).trans (M.proj_apply s y).symm)
  obtain ⟨d, hd, h⟩ := exists_geometric_smul_eq G hP hV hc s
  have conj (s) : ((MulAut.conj (M.f s) • J : Subgroup X.E) : Set X.E) = M.f '' M.C.inertia (s • V) := by
    rw [Subgroup.coe_pointwise_smul, hJ, ← Set.image_smul, Set.image_image]
    refine Set.ext fun x => .trans ?_ (MulAut.conj s).surjective.exists.symm
    simp [M.C.mem_inertia_smul, mul_assoc]
  have : MulAut.conj (M.f d) • J = MulAut.conj (M.f s) • J := SetLike.coe_injective (by rw [conj, conj, h])
  refine ⟨e * (M.f s)⁻¹ * M.f d, mul_mem (by simp [hs]) (M.map.le ⟨d, hd, rfl⟩), ?_⟩
  rw [map_mul, mul_smul, this, ← mul_smul, ← map_mul, inv_mul_cancel_right]

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Parameters
