import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.GroupCohomology
import Gln.ArtinConjecture.GaloisFields.Families.ShapiroLemma.Main
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.CoefficientChange
set_option autoImplicit false
open CategoryTheory Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.CochainMatrixModelNaturality
open IntegralDuality IntegralDuality.IntegralCochainIdentification IntegralDuality.FreeResolutionFromExactness ArtinGaloisProofs.HomComplexMatrixModel ArtinGaloisProofs.NaturalModelCochainIso

section hom
variable {Γ : Type} [Group Γ]

local instance (priority := high) repModZ' (P : Rep.{0} ℤ Γ) : Module ℤ P.V := P.hV2

variable {A N R M : Type} [CommRing A] [AddCommGroup N] [Module A N] [CommRing R] [AddCommGroup M] [Module R M]
  {σ : Representation A Γ N} {ρ : Representation R Γ M}

def bz (β : N →+ M) (hβ : ∀ g x, β (σ g x) = ρ g (β x)) : intRep₂ σ ⟶ intRep₂ ρ :=
  Rep.ofHom ⟨{ toFun := fun v : N => β v, map_add' := map_add β, map_smul' := fun k v => map_zsmul β k v },
    fun g => LinearMap.ext fun v => hβ g v⟩

theorem bz_hom_apply (β : N →+ M) (hβ : ∀ g x, β (σ g x) = ρ g (β x)) (v : N) : (bz β hβ).hom v = β v := rfl

theorem hom_ext' {P : Rep ℤ Γ} {f f' : P ⟶ intRep₂ ρ} (h : ∀ x, (f.hom x : M) = f'.hom x) : f = f' :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => h x))

variable (β : N →+ M) (hβ : ∀ g x, β (σ g x) = ρ g (β x))

theorem freeHomLinearEquiv_comp_coeffMap (X : Type) (h : Rep.free ℤ Γ X ⟶ intRep₂ σ) (x : X) :
    freeHomLinearEquiv ρ X (h ≫ bz β hβ) x = β (freeHomLinearEquiv σ X h x) := rfl

theorem freeHomLinearEquiv_symm_comp_coeffMap (X : Type) (y : X → N) (y' : X → M) (h : ∀ x, y' x = β (y x)) :
    (freeHomLinearEquiv ρ X).symm y' = (freeHomLinearEquiv σ X).symm y ≫ bz β hβ := by
  rw [LinearEquiv.symm_apply_eq]
  funext x
  rw [freeHomLinearEquiv_comp_coeffMap, LinearEquiv.apply_symm_apply, h]

def IsCoeffMapRelated {P : Rep ℤ Γ} (f' : P ⟶ intRep₂ ρ) (f : P ⟶ intRep₂ σ) : Prop := f' = f ≫ bz β hβ

theorem isCoeffMapRelated_precomp {P Q : Rep ℤ Γ} (g : P ⟶ Q) {f' : Q ⟶ intRep₂ ρ} {f : Q ⟶ intRep₂ σ} (h : IsCoeffMapRelated β hβ f' f) :
    IsCoeffMapRelated β hβ (g ≫ f') (g ≫ f) := by
  unfold IsCoeffMapRelated at h ⊢
  rw [h, Category.assoc]

theorem isCoeffMapRelated_homComplexHomotopyEquiv {P Q : ChainComplex (Rep ℤ Γ) ℕ} (e : HomotopyEquiv P Q) (q : ℕ) :
    (∀ (f' : Q.X q ⟶ intRep₂ ρ) (f : Q.X q ⟶ intRep₂ σ), IsCoeffMapRelated β hβ f' f →
      IsCoeffMapRelated β hβ (((homComplexHomotopyEquiv ρ e).hom.f q).hom f') (((homComplexHomotopyEquiv σ e).hom.f q).hom f)) ∧
    (∀ (f' : P.X q ⟶ intRep₂ ρ) (f : P.X q ⟶ intRep₂ σ), IsCoeffMapRelated β hβ f' f →
      IsCoeffMapRelated β hβ (((homComplexHomotopyEquiv ρ e).inv.f q).hom f') (((homComplexHomotopyEquiv σ e).inv.f q).hom f)) :=
  ⟨fun _ _ h => isCoeffMapRelated_precomp β hβ (e.hom.f q) h, fun _ _ h => isCoeffMapRelated_precomp β hβ (e.inv.f q) h⟩

theorem isCoeffMapRelated_barIso (q : ℕ) :
    (∀ (y' : (Fin q → Γ) → M) (y : (Fin q → Γ) → N), (∀ s, y' s = β (y s)) →
      IsCoeffMapRelated β hβ (((isoBar ρ).hom.f q).hom y') (((isoBar σ).hom.f q).hom y)) ∧
    (∀ (f' : Rep.free ℤ Γ (Fin q → Γ) ⟶ intRep₂ ρ) (f : Rep.free ℤ Γ (Fin q → Γ) ⟶ intRep₂ σ), IsCoeffMapRelated β hβ f' f →
      ∀ s, (((isoBar ρ).inv.f q).hom f' : (Fin q → Γ) → M) s = β ((((isoBar σ).inv.f q).hom f : (Fin q → Γ) → N) s)) :=
  ⟨fun y' y h => freeHomLinearEquiv_symm_comp_coeffMap β hβ _ y y' h, fun f' f h s => by
    cases h
    exact freeHomLinearEquiv_comp_coeffMap β hβ _ f s⟩

end hom

section post
variable {Γ : Type} [Group Γ] {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {ρ : Representation R Γ M} {ρ' : Representation R Γ M'} (e : M ≃ₗ[R] M') (he : ∀ g x, e (ρ g x) = ρ' g (e x))

local instance (priority := high) repModZ'' (P : Rep.{0} ℤ Γ) : Module ℤ P.V := P.hV2

include he in
theorem he_symm (g : Γ) (y : M') : e.symm.toAddEquiv.toAddMonoidHom (ρ' g y) = ρ g (e.symm.toAddEquiv.toAddMonoidHom y) := by
  show e.symm (ρ' g y) = ρ g (e.symm y)
  rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]

def postEq (P : Rep ℤ Γ) : (P ⟶ intRep₂ ρ) ≃ₗ[R] (P ⟶ intRep₂ ρ') where
  toFun f := f ≫ bz (σ := ρ) (ρ := ρ') e.toAddEquiv.toAddMonoidHom he
  invFun f := f ≫ bz (σ := ρ') (ρ := ρ) e.symm.toAddEquiv.toAddMonoidHom (he_symm e he)
  left_inv f := hom_ext' fun x => e.symm_apply_apply _
  right_inv f := hom_ext' fun x => e.apply_symm_apply _
  map_add' f f' := Preadditive.add_comp _ _ _ _ _ _
  map_smul' r f := hom_ext' fun x => e.map_smul r (f.hom x)

def postIso (P : ChainComplex (Rep ℤ Γ) ℕ) : homCochainComplex ρ P ≅ homCochainComplex ρ' P :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (postEq e he (P.X i)).toModuleIso) (by
    rintro i j (rfl : i + 1 = j)
    exact ModuleCat.hom_ext (LinearMap.ext fun f => (Category.assoc _ f _).symm))

end post

section model
variable {Γ : Type} [Group Γ] (Fr : FiniteFreeGroupRingResolution Γ PUnit) (nn : ℕ)
  (hex : ∃ Y : Matrix (Fin (Fr.m nn)) (Fin (Fr.m (nn + 1))) (MonoidAlgebra ℤ Γ), Fr.d nn * Y * Fr.d nn = Fr.d nn)
  {A : Type} [CommRing A] [IsLocalRing A] {d : ℕ} (ρA : Γ →* Matrix (Fin d) (Fin d) A) {R : Type} [CommRing R] (φ : A →+* R)

def vmap (d : ℕ) : (Fin d → A) →+ (Fin d → R) where
  toFun v k := φ (v k)
  map_zero' := funext fun _ => map_zero φ
  map_add' v w := funext fun k => map_add φ (v k) (w k)

omit [IsLocalRing A] in
theorem vecMap_matRep (g : Γ) (x : Fin d → A) :
    vmap φ d (ArtinGalois.Fam.matRep ρA (RingHom.id A) g x) = ArtinGalois.Fam.matRep ρA φ g (vmap φ d x) := by
  funext k
  show φ (((ρA g).map (RingHom.id A) *ᵥ x) k) = ((ρA g).map φ *ᵥ (φ ∘ x)) k
  rw [RingHom.map_mulVec]
  rfl

theorem isCoeffMapRelated_matrixModelIso (q : ℕ) :
    (∀ f' f, IsCoeffMapRelated (vmap φ d) (vecMap_matRep ρA φ) f' f →
      ((truncatedCochainsIsoMatrixComplex Fr nn hex ρA φ).hom.f q).hom f' = fun k => φ ((((truncatedCochainsIsoMatrixComplex Fr nn hex ρA (RingHom.id A)).hom.f q).hom f) k)) ∧
    (∀ (v : Fin (rk Fr nn hex ρA q) → A),
      IsCoeffMapRelated (vmap φ d) (vecMap_matRep ρA φ) (((truncatedCochainsIsoMatrixComplex Fr nn hex ρA φ).inv.f q).hom fun k => φ (v k))
        (((truncatedCochainsIsoMatrixComplex Fr nn hex ρA (RingHom.id A)).inv.f q).hom v)) := by
  have h1 : ∀ f : TruncatedResolutionTerm Fr nn q ⟶ intRep₂ (ArtinGalois.Fam.matRep ρA (RingHom.id A)),
      ModelComparisonComponent Fr nn hex ρA φ q (f ≫ bz (vmap φ d) (vecMap_matRep ρA φ)) =
        fun k => φ (ModelComparisonComponent Fr nn hex ρA (RingHom.id A) q f k) := by
    intro f
    funext k
    show ((TermProjectionMatrix Fr nn hex ρA q).map φ *ᵥ Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m q))
        (rT Fr nn hex q ≫ f ≫ bz (vmap φ d) (vecMap_matRep ρA φ)))) k =
      φ (((TermProjectionMatrix Fr nn hex ρA q).map (RingHom.id A) *ᵥ Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA (RingHom.id A))
        (Fin (Fr.m q)) (rT Fr nn hex q ≫ f))) k)
    rw [RingHom.map_mulVec]
    rfl
  refine ⟨fun f' f h => ?_, fun v => ?_⟩
  · cases h
    exact h1 f
  · apply Gk_injective Fr nn hex ρA φ q
    refine Eq.trans ?_ (h1 _).symm
    have e1 := LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (ModelComparisonComponent Fr nn hex ρA φ q)
      ⟨Gk_injective Fr nn hex ρA φ q, Gk_surjective Fr nn hex ρA φ q⟩) (fun k => φ (v k))
    have e2 := LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (ModelComparisonComponent Fr nn hex ρA (RingHom.id A) q)
      ⟨Gk_injective Fr nn hex ρA (RingHom.id A) q, Gk_surjective Fr nn hex ρA (RingHom.id A) q⟩) v
    refine e1.trans (funext fun k => ?_)
    exact congrArg φ (congrFun e2 k).symm

end model
end ArtinGaloisProofs.CochainMatrixModelNaturality
