import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallinityFromPeriods.Admissibility
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PeriodMatrixInvertibility.Main
set_option autoImplicit false
open PadicHodge PadicHodge.W PadicHodge.G
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineAdmissibility
variable {p : ℕ} [Fact p.Prime]

theorem exists_periodMatrix_mul_eq_t_pow_smul_one (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {N : ℕ} (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p)))
    (m : ℕ) (ρ : Γ p → GL (Fin N) (Qp p)) (hρ : IsRepL H ρ) (hρE : ∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E)
    (Y : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (hA : ActOnU E H m ρ Y)
    (Z : Matrix (Fin N) (Fin N) (BdRPlusWithCoefficients p (OE E))) (c : ℕ)
    (hZ : Z * Y.map (iota p (OE E)) = iota p (OE E) (tB p (OE E)) ^ c • (1 : Matrix (Fin N) (Fin N) _)) :
    ∃ (Y' : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (c' : ℕ),
      Y * Y' = tB p (OE E) ^ c' • (1 : Matrix (Fin N) (Fin N) _) := by
  exact ArtinAllFieldsProofs.BmaxCoefficientTensor.exists_mul_eq_period_pow_smul_one E H hH m ρ hρ hρE Y hA Z c hZ

end ArtinAllFieldsProofs.CrystallineAdmissibility
