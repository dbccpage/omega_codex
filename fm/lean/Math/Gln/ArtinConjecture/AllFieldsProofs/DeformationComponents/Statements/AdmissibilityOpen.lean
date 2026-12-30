import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PeriodApproximation.Main
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ThetaMeasures.CrystallinePath
open ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def Lemma1 : Prop :=
  ∀ (N m : ℕ), 1 ≤ m → ∀ b : ℕ, ∃ C : ℕ, ∀ (E : PField p), FiniteDimensional ℚ_[p] E →
    ∀ P P' η : Matrix (Fin N) (Fin N) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)),
    P' * P = PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ m • (1 : Matrix (Fin N) (Fin N) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E))) →
    (∀ i j, PadicHodge.IsSmallInDeRham p (PadicHodge.OE E) (3 * m) 0 ((p : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ b * P i j)) →
    (∀ i j, PadicHodge.IsSmallInDeRham p (PadicHodge.OE E) (3 * m) 0 ((p : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ b * P' i j)) →
    (∀ i j, PadicHodge.IsSmallInDeRham p (PadicHodge.OE E) (3 * m) C (η i j)) →
    ∃ X : Matrix (Fin N) (Fin N) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)),
      X.map (PadicHodge.mφ p (PadicHodge.OE E)).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ m • X ∧
      (∀ k : ℕ, (∀ i j, PadicHodge.IsSmallInDeRham p (PadicHodge.OE E) (3 * m) (k + C) (η i j)) → ∀ i j, PadicHodge.IsPowMultipleOfAmax p (PadicHodge.OE E) k (X i j)) ∧
      (∃ W : GL (Fin N) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)),
        P * (1 + η) * P' *
            (PadicHodge.tB p (PadicHodge.OE E) ^ m • (1 : Matrix (Fin N) (Fin N) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) + X).map (PadicHodge.iota p (PadicHodge.OE E)) =
          PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ (2 * m) • W.val) ∧
      ∃ (c : PadicHodge.OE E) (k : ℕ), c ≠ 0 ∧
        (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k *
            (PadicHodge.tB p (PadicHodge.OE E) ^ m • (1 : Matrix (Fin N) (Fin N) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) + X).det =
          PadicHodge.rB p (PadicHodge.OE E) (PadicHodge.aR p (PadicHodge.OE E) c) * PadicHodge.tB p (PadicHodge.OE E) ^ (m * N)

theorem lemma1 : Lemma1 p := ArtinAllFieldsProofs.SuccessiveApproximationLemma.lemma1

end ThetaMeasures.CrystallinePath
