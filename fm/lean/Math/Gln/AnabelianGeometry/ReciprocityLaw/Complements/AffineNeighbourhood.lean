import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.AffineNeighbourhood
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open AbelianCuspForms (AbelianVariety specAlong)

theorem isAffine_of_isPullback {X Y S T : Scheme.{0}} {g : Y ⟶ X} {y : Y ⟶ T} {x : X ⟶ S} {f : T ⟶ S}
    (H : IsPullback g y x f) [IsAffine Y] [IsAffine S] [IsAffine T] [Flat f] [Surjective f]
    [CompactSpace X] [QuasiSeparatedSpace X] : IsAffine X := by
  have h := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) le_top le_top
    (by simp)).1 (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right _ _ _ _ (isAffineOpen_top S)
      (isAffineOpen_top T) isCompact_univ isQuasiSeparated_univ)
  have e {U V : Scheme.{0}} (p : U ⟶ V) : p.appLE ⊤ ⊤ le_top = p.appTop := p.appLE_eq_app
  rw [e, e, e, e] at h
  have h := (isPullback_SpecMap_of_isPushout _ _ _ _ h).flip
  have h' := H.flip.paste_horiz (.of_horiz_isIso ⟨(Scheme.toSpecΓ_naturality f).symm⟩)
  rw [Scheme.toSpecΓ_naturality y, Scheme.toSpecΓ_naturality x] at h'
  refine ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms _)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (h'.of_right (Scheme.toSpecΓ_naturality g).symm h)
    ?_ (inferInstanceAs (IsIso _))⟩
  rw [← (IsIso.inv_comp_eq _).2 (Scheme.toSpecΓ_naturality f)] at h
  rw [← h.isoPullback_hom_snd]
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

variable {L : Type} [Field L]

variable (L) in
abbrev closureSpec : Over (Spec (.of L)) := specAlong (algebraMap L (AlgebraicClosure L))

def conjugation (σ : AbelianCuspForms.GaloisGroup L) : closureSpec L ⟶ closureSpec L :=
  Jacobians.specHom σ.toAlgHom

theorem conjugation_symm_comp (σ : AbelianCuspForms.GaloisGroup L) :
    conjugation σ.symm ≫ conjugation σ = 𝟙 _ := by
  ext1
  change Spec.map _ ≫ Spec.map _ = 𝟙 (Spec _)
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact σ.symm_apply_apply x

theorem exists_conjugation {E : Type} [Field E] (a b : Spec (.of E) ⟶ Spec (.of (AlgebraicClosure L)))
    (h : a ≫ Spec.map (CommRingCat.ofHom (algebraMap L _)) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap L _))) : ∃ σ, a ≫ (conjugation σ).left = b := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h
  let : Algebra (AlgebraicClosure L) E := a.hom.toAlgebra
  let : Algebra L E := (a.hom.comp (algebraMap L _)).toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) E := .of_algebraMap_eq' rfl
  let j : AlgebraicClosure L →ₐ[L] E := ⟨b.hom, fun x => congr($h.symm x)⟩
  exact ⟨j.restrictNormal' (AlgebraicClosure L), (Spec.map_comp _ _).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (j.restrictNormal_commutes _))))⟩

variable {X : Over (Spec (.of L))}

theorem exists_conjugate_point (y y' : (X ⊗ closureSpec L).left)
    (h : (fst X _).left y = (fst X _).left y') : ∃ σ, (X ◁ conjugation σ).left y = y' := by
  obtain ⟨E, _, a, b, z, hab, rfl, rfl⟩ : ∃ (E : Type) (_ : Field E)
      (a b : Spec (.of E) ⟶ (X ⊗ closureSpec L).left) (z : _),
      a ≫ (fst X _).left = b ≫ (fst X _).left ∧ a z = y ∧ b z = y' := by
    obtain ⟨z, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback y y' h
    exact ⟨Scheme.residueField _ z, inferInstance, Scheme.fromSpecResidueField _ z ≫ pullback.fst _ _,
      Scheme.fromSpecResidueField _ z ≫ pullback.snd _ _, default,
      by simp only [Category.assoc, pullback.condition],
      by rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply],
      by rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]⟩
  have : (a ≫ (snd X _).left) ≫ (closureSpec L).hom = (b ≫ (snd X _).left) ≫ (closureSpec L).hom := by
    rw [Category.assoc, Category.assoc, Over.w, ← Over.w (fst X _), reassoc_of% hab]
  obtain ⟨σ, hσ⟩ := exists_conjugation _ _ this
  have h₁ : (a ≫ (X ◁ conjugation σ).left) ≫ (fst X _).left = b ≫ (fst X _).left := by
    rwa [Category.assoc, ← Over.comp_left, whiskerLeft_fst]
  have h₂ : (a ≫ (X ◁ conjugation σ).left) ≫ (snd X _).left = b ≫ (snd X _).left := by
    rw [Category.assoc, ← Over.comp_left, whiskerLeft_snd, Over.comp_left, ← Category.assoc]
    exact hσ
  have : a ≫ (X ◁ conjugation σ).left = b := pullback.hom_ext h₁ h₂
  exact ⟨σ, congr($this z)⟩

def image (g : closureSpec L ⟶ X) : X.left := g.left (IsLocalRing.closedPoint (AlgebraicClosure L))

theorem image_comp (s : closureSpec L ⟶ closureSpec L) (g : closureSpec L ⟶ X) :
    image (s ≫ g) = image g :=
  congrArg g.left (Subsingleton.elim (α := Spec (.of (AlgebraicClosure L))) _ _)

def conjugates (g : closureSpec L ⟶ X) : Set (closureSpec L ⟶ X) :=
  Set.range fun σ => conjugation σ ≫ g

theorem exists_geometricPoint [LocallyOfFiniteType X.hom] {S : Set X.left} (hS : S.Nonempty)
    (hS' : IsLocallyClosed S) : ∃ g, image g ∈ S ∧ (conjugates g).Finite := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hxS, hx⟩ := nonempty_inter_closedPoints hS hS'
  have := isClosed_singleton_iff_isClosedImmersion.1 hx
  have hf : IsFinite (X.left.fromSpecResidueField x ≫ X.hom) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 inferInstance
  obtain ⟨i, hi⟩ := Spec.map_surjective (X.left.fromSpecResidueField x ≫ X.hom)
  rw [← hi, IsFinite.SpecMap_iff] at hf
  let : Algebra L (X.left.residueField x) := i.hom.toAlgebra
  have : Module.Finite L (X.left.residueField x) := hf
  let p : specAlong (algebraMap L (X.left.residueField x)) ⟶ X :=
    Over.homMk (X.left.fromSpecResidueField x) hi.symm
  let j : X.left.residueField x →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  refine ⟨Jacobians.specHom j ≫ p, Set.mem_of_eq_of_mem (X.left.fromSpecResidueField_apply x _) hxS,
    (Set.finite_range fun j : X.left.residueField x →ₐ[L] AlgebraicClosure L =>
      Jacobians.specHom j ≫ p).subset ?_⟩
  rintro _ ⟨σ, rfl⟩
  refine ⟨σ.toAlgHom.comp j, .trans (congrArg (· ≫ p) ?_) (Category.assoc ..)⟩
  ext1
  exact Spec.map_comp (CommRingCat.ofHom j.toRingHom) (CommRingCat.ofHom σ.toAlgHom.toRingHom)

variable (X) in
theorem isIntegralHom_fst : IsIntegralHom (fst X (closureSpec L)).left :=
  have : IsIntegralHom (closureSpec L).hom :=
    IsIntegralHom.SpecMap_iff.2 (Algebra.IsIntegral.isIntegral (R := L) (A := AlgebraicClosure L))
  inferInstanceAs (IsIntegralHom (pullback.fst X.hom (closureSpec L).hom))

variable (X) in
theorem surjective_fst : Surjective (fst X (closureSpec L)).left :=
  inferInstanceAs (Surjective
    (pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L))))))

theorem nonempty_iInter {T I : Type} [TopologicalSpace T] [IrreducibleSpace T] [Finite I]
    (U : I → TopologicalSpace.Opens T) (h : ∀ i, ∃ x, x ∈ U i) : (⋂ i, (U i : Set T)).Nonempty := by
  classical
  have := Fintype.ofFinite I
  simpa using isIrreducible_iff_sInter.1 (IrreducibleSpace.isIrreducible_univ T)
    (Finset.univ.image fun i => (U i : Set T)) (by simpa using fun i => (U i).isOpen)
    (by simpa [Set.Nonempty] using h)

variable {A : AbelianVariety L} (U : A.X.left.Opens) (g : closureSpec L ⟶ A.X)

def translate : A.X ⊗ closureSpec L ⟶ A.X := (snd _ _ ≫ g) * fst _ _

theorem translate_affine_surjective :
    IsAffineHom (translate g).left ∧ Surjective (translate g).left := by
  have : IsIso (lift (translate g) (snd _ _)) :=
    ⟨lift (translate g⁻¹) (snd _ _), by
      constructor <;> apply CartesianMonoidalCategory.hom_ext <;>
        simp [translate, MonObj.comp_mul, GrpObj.comp_inv]⟩
  have : IsIso (lift (translate g) (snd _ _)).left :=
    (Over.forget _).map_isIso (lift (translate g) (snd _ _))
  have := isIntegralHom_fst A.X
  have := surjective_fst A.X
  rw [← lift_fst (translate g) (snd _ _), Over.comp_left]
  exact ⟨inferInstance, inferInstance⟩

def core : A.X.left.Opens :=
  haveI := isIntegralHom_fst A.X
  ⟨((fst A.X (closureSpec L)).left '' ((translate g).left ⁻¹ᵁ U : Set _)ᶜ)ᶜ,
    ((fst A.X (closureSpec L)).left.isClosedMap _
      ((translate g).left ⁻¹ᵁ U).isOpen.isClosed_compl).isOpen_compl⟩

theorem fst_mem_core (y : (A.X ⊗ closureSpec L).left) :
    (fst A.X _).left y ∈ core U g ↔ ∀ h : conjugates g, (translate h.1).left y ∈ U := by
  have h (σ) : (translate (conjugation σ ≫ g)).left y =
      (translate g).left ((A.X ◁ conjugation σ).left y) := by
    have : translate (conjugation σ ≫ g) = A.X ◁ conjugation σ ≫ translate g := by
      simp [translate, MonObj.comp_mul]
    exact congr(($this).left y)
  constructor
  · rintro hy ⟨_, σ, rfl⟩
    by_contra hσ
    rw [h] at hσ
    exact hy ⟨_, hσ, congr(($(whiskerLeft_fst A.X (conjugation σ))).left y)⟩
  · rintro hy ⟨y', hU, e⟩
    obtain ⟨σ, rfl⟩ := exists_conjugate_point y y' e.symm
    have := hy ⟨_, σ, rfl⟩
    rw [h] at this
    exact hU this

theorem image_mem_core (x : closureSpec L ⟶ A.X) :
    image x ∈ core U g ↔ ∀ σ, image ((conjugation σ ≫ g) * x) ∈ U := by
  have : image (lift x (𝟙 _) ≫ fst _ _) ∈ core U g ↔
      ∀ h : conjugates g, image (lift x (𝟙 _) ≫ translate h.1) ∈ U :=
    fst_mem_core U g (image (lift x (𝟙 _)))
  simpa [translate, MonObj.comp_mul, conjugates] using this

variable {U g}

theorem image_mem_core_symm {x : closureSpec L ⟶ A.X} (h : image g ∈ core U x) :
    image x ∈ core U g := by
  rw [image_mem_core] at h ⊢
  intro σ
  rw [← image_comp (conjugation σ.symm), MonObj.comp_mul, ← Category.assoc, conjugation_symm_comp,
    Category.id_comp, _root_.mul_comm]
  exact h _

theorem exists_mem_core {x : A.X.left} (hx : x ∈ U) (hg : (conjugates g).Finite) :
    ∃ y, y ∈ core U g := by
  have := hg.to_subtype
  have : IrreducibleSpace (A.X ⊗ closureSpec L).left := inferInstanceAs (IrreducibleSpace
    ↥(pullback A.X.hom (Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L))))))
  obtain ⟨y, hy⟩ := nonempty_iInter (fun h : conjugates g => (translate h.1).left ⁻¹ᵁ U) fun h => by
    obtain ⟨y, rfl⟩ := (translate_affine_surjective h.1).2.surj x
    exact ⟨y, hx⟩
  exact ⟨_, (fst_mem_core U g y).2 (Set.mem_iInter.1 hy)⟩

theorem isSeparated_of_hom {Y S : Scheme.{0}} (f : Y ⟶ S) [IsSeparated f] [S.IsSeparated] :
    Y.IsSeparated :=
  ⟨terminal.comp_from f ▸ inferInstance⟩

theorem isAffineOpen_core (hU : IsAffineOpen U) (hg : (conjugates g).Finite) :
    IsAffineOpen (core U g) := by
  have := hg.to_subtype
  have : Nonempty (conjugates g) := ⟨_, 1, rfl⟩
  have := isIntegralHom_fst A.X
  have := isSeparated_of_hom ((fst A.X (closureSpec L)).left ≫ A.X.hom)
  have h : (fst A.X (closureSpec L)).left ⁻¹ᵁ core U g =
      ⨅ h : conjugates g, (translate h.1).left ⁻¹ᵁ U := by
    ext y
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact fst_mem_core U g y
  have : IsAffine ((fst A.X (closureSpec L)).left ⁻¹ᵁ core U g) := by
    rw [h]
    exact IsAffineOpen.iInf fun h => have := (translate_affine_surjective h.1).1; hU.preimage _
  have := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have := QuasiCompact.compactSpace_of_compactSpace ((core U g).ι ≫ A.X.hom)
  obtain ⟨p, H⟩ : ∃ p, IsPullback (fst A.X (closureSpec L)).left p A.X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L)))) := ⟨_, .of_hasPullback _ _⟩
  exact isAffine_of_isPullback ((isPullback_morphismRestrict _ (core U g)).paste_vert H)

theorem exists_isAffineOpen {I : Type} [Finite I] (x : I → A.X.left) :
    ∃ U : A.X.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.X.hom
  obtain ⟨U, hU, hne, -⟩ := exists_isAffineOpen_mem_and_subset (x := genericPoint A.X.left) (U := ⊤)
    trivial
  choose y hxy hy using fun i => exists_geometricPoint (Set.singleton_nonempty (x i)).closure
    isClosed_closure.isLocallyClosed
  obtain ⟨g, hgy, hg⟩ := exists_geometricPoint (nonempty_iInter _ fun i => exists_mem_core hne (hy i))
    (isOpen_iInter_of_finite fun i => (core U (y i)).isOpen).isLocallyClosed
  exact ⟨core U g, isAffineOpen_core hU hg, fun i => (specializes_iff_mem_closure.2 (hxy i)).mem_open
    (core U g).isOpen (image_mem_core_symm (Set.mem_iInter.1 hgy i))⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.AffineNeighbourhood
