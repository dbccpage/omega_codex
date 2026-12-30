import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.GroupCohomology
set_option autoImplicit false
open CategoryTheory Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.NaturalModelBases
open IntegralDuality IntegralDuality.IntegralCochainIdentification ArtinGaloisProofs.HomComplexMatrixModel ArtinGaloisProofs.NaturalModelCochainIso

section nat
variable {Γ : Type} [Group Γ] {A : Type} [CommRing A] {d : ℕ} (ρA : Γ →* Matrix (Fin d) (Fin d) A)
  {R : Type} [CommRing R] (φ : A →+* R)

def bL : (Fin d → A) →ₗ[ℤ] (Fin d → R) where
  toFun v k := φ (v k)
  map_add' v w := funext fun k => map_add φ (v k) (w k)
  map_smul' n v := funext fun k => map_zsmul φ n (v k)

def bZ : intRep₂ (ArtinGalois.Fam.matRep ρA (RingHom.id A)) ⟶ intRep₂ (ArtinGalois.Fam.matRep ρA φ) :=
  Rep.ofHom ⟨bL (d := d) φ,
    fun g => LinearMap.ext fun (v : Fin d → A) => funext fun k => by
      change φ ((((ρA g).map (RingHom.id A)) *ᵥ v) k) = (((ρA g).map φ) *ᵥ fun k => φ (v k)) k
      rw [RingHom.map_mulVec]
      rfl⟩

theorem bZ_hom_apply_eq_map (v : Fin d → A) : (bZ ρA φ).hom v = fun k => φ (v k) := rfl

theorem eqvF_comp_bZ (X : Type) (f : Rep.free ℤ Γ X ⟶ intRep₂ (ArtinGalois.Fam.matRep ρA (RingHom.id A))) :
    freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) X (f ≫ bZ ρA φ) = fun x k => φ (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA (RingHom.id A)) X f x k) := rfl

theorem eqvF_symm_map_eq_comp_bZ (X : Type) (y : X → Fin d → A) :
    (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) X).symm (fun x k => φ (y x k)) =
      (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA (RingHom.id A)) X).symm y ≫ bZ ρA φ := by
  apply (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) X).injective
  rw [LinearEquiv.apply_symm_apply, eqvF_comp_bZ, LinearEquiv.apply_symm_apply]

theorem Gk_comp_bZ {B : Type} [Group B] (Fr : FiniteFreeGroupRingResolution B PUnit) (nn : ℕ)
    (hex : ∃ Y : Matrix (Fin (Fr.m nn)) (Fin (Fr.m (nn + 1))) (MonoidAlgebra ℤ B), Fr.d nn * Y * Fr.d nn = Fr.d nn)
    [IsLocalRing A] (σA : B →* Matrix (Fin d) (Fin d) A) (k : ℕ)
    (f : TruncatedResolutionTerm Fr nn k ⟶ intRep₂ (ArtinGalois.Fam.matRep σA (RingHom.id A))) :
    ModelComparisonComponent Fr nn hex σA φ k (f ≫ bZ σA φ) = fun j => φ (ModelComparisonComponent Fr nn hex σA (RingHom.id A) k f j) := by
  funext j
  change ((TermProjectionMatrix Fr nn hex σA k).map φ *ᵥ Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep σA φ) (Fin (Fr.m k))
      ((rT Fr nn hex k ≫ f) ≫ bZ σA φ))) j = φ (((TermProjectionMatrix Fr nn hex σA k).map (RingHom.id A) *ᵥ
      Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep σA (RingHom.id A)) (Fin (Fr.m k)) (rT Fr nn hex k ≫ f))) j)
  rw [eqvF_comp_bZ, RingHom.map_mulVec]
  rfl

end nat

section E
variable {Γ : Type} [Group Γ] (Fr : FiniteFreeGroupRingResolution Γ PUnit) (nn : ℕ)
  (hex : ∃ Y : Matrix (Fin (Fr.m nn)) (Fin (Fr.m (nn + 1))) (MonoidAlgebra ℤ Γ), Fr.d nn * Y * Fr.d nn = Fr.d nn)
  {A : Type} [CommRing A] [IsLocalRing A] {d : ℕ} (ρA : Γ →* Matrix (Fin d) (Fin d) A)

def E1 (R : Type) [CommRing R] (φ : A →+* R) :
    HomotopyEquiv (groupCohomology.inhomogeneousCochains (Rep.of (ArtinGalois.Fam.matRep ρA φ)))
      (ArtinGalois.Fam.BaseChangedMatrixComplex (dZ Fr nn hex ρA) (modelDifferential_mul_eq_zero Fr nn hex ρA) φ) :=
  ((HomotopyEquiv.ofIso (isoBar (ArtinGalois.Fam.matRep ρA φ))).trans
      (homComplexHomotopyEquiv (ArtinGalois.Fam.matRep ρA φ) (ProjectiveResolution.homotopyEquiv (resT Fr nn hex)
        (Rep.barResolution ℤ Γ)))).trans (HomotopyEquiv.ofIso (truncatedCochainsIsoMatrixComplex Fr nn hex ρA φ))

theorem E1_hom (R : Type) [CommRing R] (φ : A →+* R) (q : ℕ) (y : (Fin q → Γ) → Fin d → R) :
    (((E1 Fr nn hex ρA R φ).hom.f q).hom y) = ModelComparisonComponent Fr nn hex ρA φ q
      ((ProjectiveResolution.homotopyEquiv (resT Fr nn hex) (Rep.barResolution ℤ Γ)).hom.f q ≫
        (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin q → Γ)).symm y) := rfl

theorem E1_inv (R : Type) [CommRing R] (φ : A →+* R) (q : ℕ) (z : Fin (rk Fr nn hex ρA q) → R) :
    (((E1 Fr nn hex ρA R φ).inv.f q).hom z) = freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin q → Γ)
      ((ProjectiveResolution.homotopyEquiv (resT Fr nn hex) (Rep.barResolution ℤ Γ)).inv.f q ≫
        ((truncatedCochainsIsoMatrixComplex Fr nn hex ρA φ).inv.f q).hom z) := rfl

theorem iso_hi {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat R) ℕ} (e : K ≅ L) (q : ℕ) (x : K.X q) :
    (e.inv.f q).hom ((e.hom.f q).hom x) = x := by
  change ((e.hom ≫ e.inv).f q).hom x = x
  rw [e.hom_inv_id]
  rfl

theorem E1_hom_nat (R : Type) [CommRing R] (φ : A →+* R) (q : ℕ) (y : (Fin q → Γ) → Fin d → A) :
    (((E1 Fr nn hex ρA R φ).hom.f q).hom (fun σ k => φ (y σ k))) =
      fun k => φ ((((E1 Fr nn hex ρA A (RingHom.id A)).hom.f q).hom y) k) := by
  rw [E1_hom, E1_hom, eqvF_symm_map_eq_comp_bZ, ← Category.assoc, Gk_comp_bZ]

theorem truncatedCochainsIsoMatrixComplex_inv_naturality (R : Type) [CommRing R] (φ : A →+* R) (q : ℕ) (v : Fin (rk Fr nn hex ρA q) → A) :
    ((truncatedCochainsIsoMatrixComplex Fr nn hex ρA φ).inv.f q).hom (fun k => φ (v k)) =
      ((truncatedCochainsIsoMatrixComplex Fr nn hex ρA (RingHom.id A)).inv.f q).hom v ≫ bZ ρA φ := by
  have h : ((truncatedCochainsIsoMatrixComplex Fr nn hex ρA φ).hom.f q).hom (((truncatedCochainsIsoMatrixComplex Fr nn hex ρA (RingHom.id A)).inv.f q).hom v ≫ bZ ρA φ) =
      fun k => φ (v k) := by
    change ModelComparisonComponent Fr nn hex ρA φ q _ = _
    rw [Gk_comp_bZ]
    change (fun j => φ (((truncatedCochainsIsoMatrixComplex Fr nn hex ρA (RingHom.id A)).hom.f q).hom
      (((truncatedCochainsIsoMatrixComplex Fr nn hex ρA (RingHom.id A)).inv.f q).hom v) j)) = _
    have h2 : ((truncatedCochainsIsoMatrixComplex Fr nn hex ρA (RingHom.id A)).hom.f q).hom
        (((truncatedCochainsIsoMatrixComplex Fr nn hex ρA (RingHom.id A)).inv.f q).hom v) = v :=
      iso_hi (truncatedCochainsIsoMatrixComplex Fr nn hex ρA (RingHom.id A)).symm q v
    exact funext fun j => congrArg φ (congrFun h2 j)
  rw [← h, iso_hi]

theorem E1_inv_nat (R : Type) [CommRing R] (φ : A →+* R) (q : ℕ) (v : Fin (rk Fr nn hex ρA q) → A) :
    (((E1 Fr nn hex ρA R φ).inv.f q).hom (fun k => φ (v k))) =
      fun σ k => φ ((((E1 Fr nn hex ρA A (RingHom.id A)).inv.f q).hom v) σ k) := by
  rw [E1_inv, E1_inv, truncatedCochainsIsoMatrixComplex_inv_naturality, ← Category.assoc, eqvF_comp_bZ]

end E
end ArtinGaloisProofs.NaturalModelBases
