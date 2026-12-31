import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open ArtinGaloisProofs.UOperatorCommutation

theorem upOperatorsExistAllBases_holds : ArtinGalois.Fam.UpOperatorsExistAllBases := by
  intro B
  unfold UpOperatorsExist
  intro D c W0 n 𝔞 cc hop w hw π hπ
  have hπ0 : π ≠ 0 := by
    intro h
    unfold IsUnif at hπ
    rw [h] at hπ
    simp only [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  by_cases ht : ∃ t, IsLocAt D w (Matrix.diagonal (zd w π)) t
  · refine ⟨doubleCosetOperatorBy D _ _ ht.choose (normalizedActionOnCoefficients D c W0 n 𝔞 w π), hπ, fun t ht' => ?_⟩
    have e : t = ht.choose := locAt_unique ht' ht.choose_spec
    rw [e]
    exact isDoubleCosetOperatorOnReps_dop (comm_z c W0 n 𝔞 cc hop.2.2 w π hπ0 _ ht.choose_spec)
  · exact ⟨0, hπ, fun t ht' => absurd ⟨t, ht'⟩ ht⟩

end ArtinGalois.Fam
