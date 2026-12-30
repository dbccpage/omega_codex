import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.CrystallineScalarChange
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Crystalline
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc Module
noncomputable section
namespace ArtinGaloisProofs.CrystallineDefinitionComparison
variable {p : ℕ} [Fact p.Prime]

theorem crystallineOver_restrict {E : Cf p} {A : Type} [CommRing A] [Algebra E A] {n : ℕ} {H H' : Subgroup (DworkFamily.St.Γ p)}
    {ρ ρ' : DworkFamily.St.Γ p → GL (Fin n) A} (o : IsOpen (H' : Set (DworkFamily.St.Γ p))) (le : H' ≤ H)
    (e : ∀ g ∈ H', ρ' g = ρ g) (h : IsCrystallineOverFiniteAlgebra E A H ρ) : IsCrystallineOverFiniteAlgebra E A H' ρ' := by
  obtain ⟨m, b, σ, hσ, hf⟩ := h
  refine ⟨m, b, σ, ((PadicHodge.local_admissibility_laws p).res _ H H' σ σ 1 1 o (fun g hg => by simpa using le hg)
    (fun g _ => by simp)).1 hσ, fun g hg i j a c => ?_⟩
  rw [e g hg]
  exact hf g (le hg) i j a c

theorem isCrys_of {E : Cf p} {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A] {n : ℕ}
    {H : Subgroup (DworkFamily.St.Γ p)} {ρ : DworkFamily.St.Γ p → GL (Fin n) A} (h : IsCrystallineOverFiniteAlgebra E A H ρ) :
    ArtinSoluble.P.IsCrys H (ArtinSoluble.P.ofMatrix fun g => (ρ g).val.map fun x => (1 : PadicHodge.Qp p) ⊗ₜ[E] x) := by
  obtain ⟨m, a, σ, hσ, hf⟩ := h
  refine ⟨_, σ, ⟨((Algebra.TensorProduct.basis (PadicHodge.Qp p) a).smulTower'
    ((Pi.basisFun (PadicHodge.Qp p ⊗[E] A) (Fin n)).reindex (Equiv.refl (Fin n)).symm)).reindex finProdFinEquiv,
    fun g hg => ?_⟩, hσ⟩
  ext x y
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, d⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [hf g hg i j c d, LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Basis.smulTower'_repr, Basis.smulTower'_apply, Basis.repr_reindex_apply]
  simp [ArtinSoluble.P.ofMatrix, Algebra.leftMulMatrix_eq_repr_mul, mul_comm]

theorem crystallineOver_dual {E : Cf p} {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A] {n : ℕ}
    {H : Subgroup (DworkFamily.St.Γ p)} {ρ : DworkFamily.St.Γ p → GL (Fin n) A} (h : IsCrystallineOverFiniteAlgebra E A H ρ) :
    IsCrystallineOverFiniteAlgebra E A H (fun g => ArtinGalois.Lift.inverseTranspose₆ (ρ g)) := by
  let ι : A →+* PadicHodge.Qp p ⊗[E] A := (Algebra.TensorProduct.includeRight : A →ₐ[E] PadicHodge.Qp p ⊗[E] A).toRingHom
  have hc := isCrys_of h
  have hd := ArtinSoluble.Main.CrystallineBoundaryPoints.crys_dual hc (r' := fun g => (ρ g)⁻¹.val.map ι) (fun g _ => by
    have e : (ρ g).val.map ι * (ρ g)⁻¹.val.map ι = ((ρ g).val * (ρ g)⁻¹.val).map ι :=
      (RingHom.map_mul (RingHom.mapMatrix ι) _ _).symm
    change (ρ g).val.map ι * _ = 1
    rw [e, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact (RingHom.map_one (RingHom.mapMatrix ι)))
  refine ArtinSoluble.Main.CrystallineBoundaryPoints.crystalline_of_reindex (r := fun g => ((ρ g)⁻¹.val)ᵀ) ?_ (Equiv.refl _) (fun g _ i j => rfl)
  convert hd using 3
  rw [Matrix.transpose_map]
  rfl

end ArtinGaloisProofs.CrystallineDefinitionComparison
