import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.CompatibleSystems
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
import Gln.ArtinConjecture.GaloisFields.Families.FreeLimit.ReductionRelations
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LimitHeckeOperator
open ArtinGalois.Fam ArtinGaloisProofs.DoubleCosetLeftReps

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ}

theorem exTop (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (w : PlaceOutsideLevel D n) (i : Fin D.N) :
    ∃ ψ, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (i.val + 1) ψ := by
  have hw := w.2
  obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.DoubleCosetSumOperator.exists_isDoubleCosetOperatorOnReps (U := LevelSubgroup D n cc) (ρ := coefficientModuleRep D c W0 n 𝔞 cc)
    (Good := fun t => ∃ π, IsUnif π ∧
      IsLocAt D w.1 (Matrix.diagonal fun j => if j.val < i.val + 1 then π else 1) t)
    (ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w.1) (ArtinGaloisProofs.DoubleCosetSumOperator.coefficientModuleRep_triv hw c W0 𝔞 cc) (fun t ⟨_, _, ht⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 ht.2)
    (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.ratio_mem hw
      (fun π (j : Fin D.N) => if j.val < i.val + 1 then π else 1)
      (fun π π' h h' j => by
        by_cases hj : j.val < i.val + 1
        · simp only [hj, if_true]; exact ⟨ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h, ArtinGaloisProofs.DoubleCosetSumOperator.unif_ratio h h'⟩
        · simp [hj])
      hπ hπ' ht ht')
  exact ⟨ψ, fun π hπ t ht => hψ t ⟨π, hπ, ht⟩⟩

theorem heckeOperator_cochain_reduction {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (w : PlaceOutsideLevel D n) (i : Fin D.N)
    {φ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    {φ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)}
    (hφ : IsTop D _ _ w.1 (i.val + 1) φ) (hφ' : IsTop D _ _ w.1 (i.val + 1) φ') {q : ℕ}
    {y' : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)).X q}
    {y : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).X q} (hy : IsCochainReduction W0 cc h q y' y) :
    IsCochainReduction W0 cc h q (((cochainMapOfHom D φ').f q).hom y') (((cochainMapOfHom D φ).f q).hom y) := by
  obtain ⟨π, hπ⟩ := exists_unif (D := D) w.1
  have he : ∀ j : Fin D.N, (if j.val < i.val + 1 then π else 1) ≠ 0 := fun j => by
    split_ifs
    · exact ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
    · exact one_ne_zero
  obtain ⟨Rb, hR, hRt⟩ := exists_reps (dg _ he)
  intro σ g
  change (Rep.fn D φ' (y' σ)).1 g = coefficientModuleReduction W0 h ((Rep.fn D φ (y σ)).1 g)
  rw [op_eval w.2 c W0 𝔟 _ hR hRt (fun t ht => hφ' π hπ t ht),
    op_eval w.2 c W0 𝔞 _ hR hRt (fun t ht => hφ π hπ t ht), map_sum]
  exact Finset.sum_congr rfl fun x _ => hy σ _

end ArtinGaloisProofs.LimitHeckeOperator

theorem ArtinGalois.Fam.limTop_holds : ArtinGalois.Fam.LimTop := by
  unfold ArtinGalois.Fam.LimTop
  intro B D c W0 n j cc w kk ψ0 h0
  choose ψ hψ using fun k => ArtinGaloisProofs.LimitHeckeOperator.exTop (W0 := W0) (cc := cc) (ArtinGalois.Fam.aK D c n j k) w kk
  exact ⟨ψ, hψ, fun k q y' y hy => ArtinGaloisProofs.LimitHeckeOperator.heckeOperator_cochain_reduction _ w kk (hψ (k + 1)) (hψ k) hy,
    fun k q y' y hy => ArtinGaloisProofs.LimitHeckeOperator.heckeOperator_cochain_reduction _ w kk h0 (hψ k) hy⟩
