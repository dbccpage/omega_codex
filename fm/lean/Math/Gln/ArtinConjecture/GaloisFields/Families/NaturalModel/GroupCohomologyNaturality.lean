import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.CoordinateNaturality
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.ProductHomotopies
set_option autoImplicit false
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
open ArtinGaloisProofs.HomComplexMatrixModel ArtinGaloisProofs.NaturalModelCochainIso ArtinGaloisProofs.NaturalModelBases

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.fMNatHN_holds : ArtinGalois.Fam.NaturalModelFinitelyManyGroups := by
  unfold ArtinGalois.Fam.NaturalModelFinitelyManyGroups
  intro r Γ _ Fr nn hcd A _ _ d ρA
  have hex : ∀ i, ∃ Y : Matrix (Fin ((Fr i).m (nn i))) (Fin ((Fr i).m (nn i + 1))) (MonoidAlgebra ℤ (Γ i)),
      (Fr i).d (nn i) * Y * (Fr i).d (nn i) = (Fr i).d (nn i) := fun i => exists_differential_inner_inverse (Fr i) (nn i) (hcd i)
  let rk0 : Fin r → ℕ → ℕ := fun i k => ArtinGaloisProofs.NaturalModelCochainIso.rk (Fr i) (nn i) (hex i) (ρA i) k
  let dZ0 : ∀ i k, Matrix (Fin (rk0 i (k + 1))) (Fin (rk0 i k)) A :=
    fun i k => ArtinGaloisProofs.NaturalModelCochainIso.dZ (Fr i) (nn i) (hex i) (ρA i) k
  have hdd0 : ∀ i k, dZ0 i (k + 1) * dZ0 i k = 0 := fun i k => ArtinGaloisProofs.NaturalModelCochainIso.modelDifferential_mul_eq_zero (Fr i) (nn i) (hex i) (ρA i) k
  let E : ∀ (R : Type) [CommRing R] (φ : A →+* R), HomotopyEquiv
      (ArtinGalois.Fam.PiCochainComplex fun i => groupCohomology.inhomogeneousCochains (Rep.of (ArtinGalois.Fam.matRep (ρA i) φ)))
      (ArtinGalois.Fam.BaseChangedMatrixComplex (dS rk0 dZ0) (hdS rk0 dZ0 hdd0) φ) :=
    fun R _ φ => (piHomotopyEquiv₂ fun i => E1 (Fr i) (nn i) (hex i) (ρA i) R φ).trans
      (HomotopyEquiv.ofIso (sumMatrixComplexIsoPi rk0 dZ0 hdd0 φ).symm)
  refine ⟨rkS rk0, dS rk0 dZ0, hdS rk0 dZ0 hdd0,
    exists_rkS_eq_zero_of_lt rk0 (fun i => ⟨nn i, fun k hk => rk_gt (Fr i) (nn i) (hex i) (ρA i) hk⟩),
    fun R _ φ => (E R φ).inv, fun R _ φ => (E R φ).hom,
    fun R _ φ => ⟨⟨(E R φ).homotopyInvHomId⟩, ⟨(E R φ).homotopyHomInvId⟩⟩, ?_, ?_⟩
  · intro R _ φ q v i σ
    change ((E1 (Fr i) (nn i) (hex i) (ρA i) R φ).inv.f q).hom (fun j => φ (v (sumIndexEquiv rk0 q ⟨i, j⟩))) σ =
      fun k => φ (((E1 (Fr i) (nn i) (hex i) (ρA i) A (RingHom.id A)).inv.f q).hom
        (fun j => v (sumIndexEquiv rk0 q ⟨i, j⟩)) σ k)
    rw [E1_inv_nat]
  · intro R _ φ q y
    funext m
    change ((E1 (Fr ((sumIndexEquiv rk0 q).symm m).1) (nn _) (hex _) (ρA _) R φ).hom.f q).hom
        (fun σ k => φ (y ((sumIndexEquiv rk0 q).symm m).1 σ k)) ((sumIndexEquiv rk0 q).symm m).2 =
      φ (((E1 (Fr ((sumIndexEquiv rk0 q).symm m).1) (nn _) (hex _) (ρA _) A (RingHom.id A)).hom.f q).hom
        (y ((sumIndexEquiv rk0 q).symm m).1) ((sumIndexEquiv rk0 q).symm m).2)
    rw [E1_hom_nat]
