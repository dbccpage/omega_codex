import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Etale.HenselianSectionLifting
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.OfIntegralExtension
section
open CategoryTheory Limits Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace PtAux
universe w v
variable {C D : Type*} [Category* C] [Category* D] {K : GrothendieckTopology D}
  (Φ : GrothendieckTopology.Point.{w} K) (G : C ⥤ D) [RepresentablyFlat G] {J : GrothendieckTopology C}
  (hG : CoverPreserving J K G) [InitiallySmall (G ⋙ Φ.fiber).Elements]
  (A : Type*) [Category.{v} A] [HasProducts.{w} A] [Functor.IsContinuous G J K]
  [(G.sheafPushforwardContinuous A J K).IsRightAdjoint] [HasColimitsOfSize.{w, w} A]

theorem germ_comapIso (F : Sheaf J A) (X : C) (e : (G ⋙ Φ.fiber).obj X) :
    (Φ.comap G hG).toPresheafFiber X e F.obj ≫ ((Φ.sheafFiberComapIso G hG A).hom.app F) =
      ((G.sheafAdjunctionContinuous A J K).unit.app F).hom.app (op X) ≫
        Φ.toPresheafFiber (G.obj X) e ((G.sheafPullback A J K).obj F).obj := by
  rw [GrothendieckTopology.Point.sheafFiberComapIso_hom_app]
  simp
  have hc : ∀ M : A, ((Φ.comap G hG).skyscraperSheafAdjunction (A := A)).counit.app M =
      (((Φ.comap G hG).skyscraperSheafAdjunction (A := A)).homEquiv _ M).symm (𝟙 _) := by
    intro M; simp [Adjunction.homEquiv_counit]
  have hu : ∀ P : Sheaf K A, (Φ.skyscraperSheafAdjunction (A := A)).unit.app P =
      ((Φ.skyscraperSheafAdjunction (A := A)).homEquiv P _) (𝟙 _) := by
    intro P; simp [Adjunction.homEquiv_unit]
  rw [hc, hu]
  simp only [GrothendieckTopology.Point.sheafFiber, Functor.comp_map]
  erw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
  simp [GrothendieckTopology.Point.skyscraperSheafFunctorCompSheafPushforwardContinuous]
  congr 1
  have h1 : ∀ (S : Sheaf J A) (M : A) (g : S ⟶ (Φ.comap G hG).skyscraperSheaf M),
      (Φ.comap G hG).toPresheafFiber X e S.obj ≫ (((Φ.comap G hG).skyscraperSheafAdjunction.homEquiv S M).symm g)
        = g.hom.app (op X) ≫ Pi.π _ e := fun S M g => by
    simp only [GrothendieckTopology.Point.skyscraperSheafAdjunction, Functor.FullyFaithful.homEquiv,
      Adjunction.mkOfHomEquiv_homEquiv]
    exact (Φ.comap G hG).toPresheafFiber_skyscraperPresheafHomEquiv_symm g.hom X e
  have h2 : ∀ (S : Sheaf K A) (M : A) (f : Φ.sheafFiber.obj S ⟶ M) (Y : D) (y : Φ.fiber.obj Y),
      ((Φ.skyscraperSheafAdjunction.homEquiv S M) f).hom.app (op Y) ≫ Pi.π _ y =
        Φ.toPresheafFiber Y y S.obj ≫ f := fun S M f Y y => by
    simp only [GrothendieckTopology.Point.skyscraperSheafAdjunction, Functor.FullyFaithful.homEquiv,
      Adjunction.mkOfHomEquiv_homEquiv]
    exact Φ.skyscraperPresheafHomEquiv_app_π f Y y
  erw [h1, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.id_comp]
  exact (h2 _ _ _ _ _).trans (Category.comp_id _)

theorem germ_bij {C : Type*} [Category* C] {J : GrothendieckTopology C} (Φ : GrothendieckTopology.Point.{w} J)
    [LocallySmall.{w} C] {R : Type w} [Ring R] (P : Cᵒᵖ ⥤ ModuleCat.{w} R) {T : C} (hT : IsTerminal T)
    (t : Φ.fiber.obj T) (h : ∀ (U : C) (u : Φ.fiber.obj U), ∃ σ : T ⟶ U, Φ.fiber.map σ t = u) :
    Function.Bijective (Φ.toPresheafFiber T t P) := by
  constructor
  · intro z₁ z₂ hz
    obtain ⟨Y, f, y, hy, hf⟩ := (Φ.toPresheafFiber_eq_iff' T t z₁ z₂).1 hz
    obtain ⟨σ, hσ⟩ := h Y y
    have e : σ ≫ f = 𝟙 T := hT.hom_ext _ _
    have := congrArg (P.map σ.op) hf
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp, e,
      op_id, P.map_id] at this
    simpa using this
  · intro p
    obtain ⟨U, u, z, rfl⟩ := Φ.toPresheafFiber_jointly_surjective p
    obtain ⟨σ, rfl⟩ := h U u
    exact ⟨P.map σ.op z, by rw [← ConcreteCategory.comp_apply, Φ.toPresheafFiber_w]⟩
end PtAux
end EtaleCohomologyTheory
end
end
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace EtaleCohomologyTheory

theorem residue_bijective_of_field (K : Type) [Field K] : Function.Bijective (IsLocalRing.residue K) :=
  ⟨(IsLocalRing.residue K).injective, IsLocalRing.residue_surjective⟩

instance sh_of_sepClosed (K : Type) [Field K] [IsSepClosed K] : SH K where
  sep := by
    have : Algebra.IsIntegral K (IsLocalRing.ResidueField K) :=
      Algebra.IsIntegral.of_surjective (Algebra.ofId K _) IsLocalRing.residue_surjective
    exact Algebra.IsAlgebraic.isSepClosed (F := K)

instance sh_sepClosed (A : Type) [CommRing A] [SH A] : IsSepClosed (IsLocalRing.ResidueField A) := SH.sep

theorem sh_of_isIntegral {R S : Type} [CommRing R] [SH R] [CommRing S] [IsLocalRing S] [Algebra R S]
    [Algebra.IsIntegral R S] : SH S where
  toHenselianLocalRing := HenselianLocalRing.of_isIntegral_of_isLocalRing (R := R)
  sep := by
    have hmax : ((IsLocalRing.maximalIdeal S).comap (algebraMap R S)).IsMaximal :=
      CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
    have : IsLocalHom (algebraMap R S) := by
      refine ((IsLocalRing.local_hom_TFAE (algebraMap R S)).out 1 5).2 ?_
      exact IsLocalRing.eq_maximalIdeal hmax
    have : Algebra.IsIntegral R (IsLocalRing.ResidueField S) :=
      Algebra.IsIntegral.of_surjective (IsScalarTower.toAlgHom R S _) IsLocalRing.residue_surjective
    have : Algebra.IsIntegral (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) :=
      Algebra.IsIntegral.tower_top R
    exact Algebra.IsAlgebraic.isSepClosed (F := IsLocalRing.ResidueField R)

theorem specMap_residue_apply₂ (A : Type) [CommRing A] [IsLocalRing A] (p : Sp (IsLocalRing.ResidueField A)) :
    (specMapOfRingHom₂ (IsLocalRing.residue A)) p = IsLocalRing.closedPoint A := by
  rw [Subsingleton.elim p (IsLocalRing.closedPoint _)]
  exact IsLocalRing.comap_closedPoint (IsLocalRing.residue A)

theorem exists_sec_res {A : Type} [CommRing A] [HenselianLocalRing A] {U : SmallScheme₂} (u : U ⟶ Sp A) [Etale u]
    (e : Sp (IsLocalRing.ResidueField A) ⟶ U) (he : e ≫ u = specMapOfRingHom₂ (IsLocalRing.residue A)) :
    ∃ σ : Sp A ⟶ U, σ ≫ u = 𝟙 _ ∧ specMapOfRingHom₂ (IsLocalRing.residue A) ≫ σ = e :=
  exists_section_comp_eq_of_etale_of_henselianLocalRing u e he

theorem exists_sec_pt {A : Type} [CommRing A] [SH A] {U : SmallScheme₂} (u : U ⟶ Sp A) [Etale u] (y : U)
    (hy : u y = IsLocalRing.closedPoint A) : ∃ σ : Sp A ⟶ U, σ ≫ u = 𝟙 _ := by
  have := SH.sep (A := A)
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed u (specMapOfRingHom₂ (IsLocalRing.residue A)) y
    (by rw [hy, specMap_residue_apply₂])
  obtain ⟨σ, hσ, -⟩ := exists_sec_res u l hl
  exact ⟨σ, hσ⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]

abbrev closedResiduePoint (A : Type) [CommRing A] [IsLocalRing A] : Sp (IsLocalRing.ResidueField A) ⟶ Sp A :=
  specMapOfRingHom₂ (IsLocalRing.residue A)

lemma eh_top_eq_id (X : SmallScheme₂) : eh (top X) = 𝟙 X := rfl

lemma etaleBaseChangeTopIso_inv_fst4s {X Y : SmallScheme₂} (f : X ⟶ Y) : (etaleBaseChangeTopIso f).inv.left ≫ etaleBaseChangeFst f (top Y) = f := by
  have w := (etaleBaseChange_isPullback f (top Y)).w
  have h := e_w (etaleBaseChangeTopIso f).inv
  exact (congrArg ((etaleBaseChangeTopIso f).inv.left ≫ ·) (Category.comp_id (etaleBaseChangeFst f (top Y)))).symm.trans
    ((congrArg ((etaleBaseChangeTopIso f).inv.left ≫ ·) w).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) h).trans (Category.id_comp f))))

theorem bij_of_comm4s {α β γ δ : Type*} {f : α → β} {g : β → δ} {h : α → γ} {i : γ → δ}
    (hg : Function.Bijective g) (hh : Function.Bijective h) (hi : Function.Bijective i)
    (H : ∀ a, g (f a) = i (h a)) : Function.Bijective f := by
  have : g ∘ f = i ∘ h := funext H
  exact (Function.Bijective.of_comp_iff' hg f).1 (this ▸ hi.comp hh)

theorem bijective_globalSections_closedResiduePoint {A : Type} [CommRing A] [SH A] (F : Sh Λ (Sp A)) :
    Function.Bijective (fun s : (Γ' Λ (Sp A)).obj F =>
      (pushΓ Λ (closedResiduePoint A)).hom.app _ ((Γ' Λ (Sp A)).map ((etalePullbackPushAdj Λ (closedResiduePoint A)).unit.app F) s)) := by
  let k := IsLocalRing.ResidueField A
  let Φ := Scheme.pointSmallEtale (𝟙 (Sp k))
  let Ψ := Φ.comap (bcE (closedResiduePoint A)) (etaleBaseChange_coverPreserving (closedResiduePoint A))
  let t : Φ.fiber.obj (top (Sp k)) := 𝟙 _
  let e : Ψ.fiber.obj (top (Sp A)) := Φ.fiber.map (etaleBaseChangeTopIso (closedResiduePoint A)).inv t
  have hΨ : Function.Bijective (Ψ.toPresheafFiber (top (Sp A)) e F.obj) := by
    refine PtAux.germ_bij Ψ F.obj (topTerm _) e ?_
    intro U u
    change Over.mk (𝟙 (Sp k)) ⟶ (Scheme.Etale.forget _).obj ((bcE (closedResiduePoint A)).obj U) at u
    let ū : Sp k ⟶ U.left := u.left ≫ etaleBaseChangeFst (closedResiduePoint A) U
    have hu : u.left ≫ eh ((bcE (closedResiduePoint A)).obj U) = 𝟙 (Sp k) := Over.w u
    have hū : ū ≫ eh U = closedResiduePoint A := by
      have w := (etaleBaseChange_isPullback (closedResiduePoint A) U).w
      calc ū ≫ eh U = u.left ≫ (etaleBaseChangeFst (closedResiduePoint A) U ≫ eh U) := Category.assoc _ _ _
        _ = u.left ≫ (eh ((bcE (closedResiduePoint A)).obj U) ≫ closedResiduePoint A) := congrArg (u.left ≫ ·) w
        _ = (u.left ≫ eh ((bcE (closedResiduePoint A)).obj U)) ≫ closedResiduePoint A := (Category.assoc _ _ _).symm
        _ = closedResiduePoint A := by rw [hu]; exact Category.id_comp _
    obtain ⟨σ₀, h1, h2⟩ := exists_sec_res (eh U) ū hū
    refine ⟨etaleHomMk σ₀ h1, ?_⟩
    refine Over.OverMorphism.ext ?_
    show (𝟙 _ ≫ (etaleBaseChangeTopIso (closedResiduePoint A)).inv.left) ≫ ((bcE (closedResiduePoint A)).map (etaleHomMk σ₀ h1)).left = u.left
    rw [Category.id_comp]
    apply etaleBaseChange_hom_ext (closedResiduePoint A)
    · rw [Category.assoc, etaleBaseChange_map_fst, ← Category.assoc, etaleBaseChangeTopIso_inv_fst4s]
      exact h2
    · rw [Category.assoc, e_w, e_w]; exact hu.symm
  have hΦ : Function.Bijective (Φ.toPresheafFiber (top (Sp k)) t ((pb Λ (closedResiduePoint A)).obj F).obj) := by
    refine PtAux.germ_bij Φ _ (topTerm _) t ?_
    intro U u
    refine ⟨etaleHomMk u.left (by have := Over.w u; exact this), ?_⟩
    refine Over.OverMorphism.ext ?_
    simp [t, Φ]
    rfl
  have hc := PtAux.germ_comapIso Φ (bcE (closedResiduePoint A)) (etaleBaseChange_coverPreserving (closedResiduePoint A)) (ModuleCat.{0} Λ) F (top (Sp A)) e
  have hiso : Function.Bijective ((Φ.sheafFiberComapIso (bcE (closedResiduePoint A)) (etaleBaseChange_coverPreserving (closedResiduePoint A))
      (ModuleCat.{0} Λ)).hom.app F) := ConcreteCategory.bijective_of_isIso _
  have hfun : ∀ s : (Γ' Λ (Sp A)).obj F, Φ.toPresheafFiber (top (Sp k)) t ((pb Λ (closedResiduePoint A)).obj F).obj
      ((pushΓ Λ (closedResiduePoint A)).hom.app _ ((Γ' Λ (Sp A)).map ((etalePullbackPushAdj Λ (closedResiduePoint A)).unit.app F) s)) =
      ((Φ.sheafFiberComapIso (bcE (closedResiduePoint A)) (etaleBaseChange_coverPreserving (closedResiduePoint A)) (ModuleCat.{0} Λ)).hom.app F)
        (Ψ.toPresheafFiber (top (Sp A)) e F.obj s) := by
    intro s
    have h1 := ConcreteCategory.congr_hom hc s
    have h2 := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w (etaleBaseChangeTopIso (closedResiduePoint A)).inv t ((pb Λ (closedResiduePoint A)).obj F).obj)
      (((etalePullbackPushAdj Λ (closedResiduePoint A)).unit.app F).hom.app (op (top (Sp A))) s)
    exact h2.trans h1.symm
  exact bij_of_comm4s hΦ hΨ hiso hfun
end EtaleCohomologyTheory
end
end
