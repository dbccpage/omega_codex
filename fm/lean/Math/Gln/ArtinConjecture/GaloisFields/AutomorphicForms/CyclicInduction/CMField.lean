import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.TotallyComplexComposite
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.AllLayers
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.RankOneHeckeRestriction
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb)

section cm
variable {B : Base} {D : Datum B} (A : F0 D)

theorem real_M : IsTotallyReal A.M := by
  haveI : FiniteDimensional ℚ A.M := ArtinGaloisProofs.InertiaFiniteIndex.fd_M A
  haveI : NumberField A.M := ⟨⟩
  exact ArtinGaloisProofs.b1_b21.totReal_iff' A.M fun c hc x hx => A.real c hc x (ArtinGaloisProofs.InertiaFiniteIndex.field_le_extendedField A hx)

theorem isTotallyReal_F_sup_M : IsTotallyReal ↥(D.F ⊔ A.M : Fld) := by
  haveI := real_M A
  have h1 : D.F.toSubfield ≤ maximalRealSubfield Qb :=
    isTotallyReal_iff_le_maximalRealSubfield.1 (inferInstanceAs (IsTotallyReal ↥D.F))
  have h2 : A.M.toSubfield ≤ maximalRealSubfield Qb :=
    isTotallyReal_iff_le_maximalRealSubfield.1 (inferInstanceAs (IsTotallyReal ↥A.M))
  have h3 : (D.F ⊔ A.M : Fld).toSubfield ≤ maximalRealSubfield Qb := by
    rw [IntermediateField.sup_toSubfield]
    exact sup_le h1 h2
  exact isTotallyReal_iff_le_maximalRealSubfield.2 h3

theorem F_sup_M_le_kF_sup_M : (D.F ⊔ A.M : Fld) ≤ D.kF ⊔ A.M := by
  unfold Datum.kF
  exact sup_le_sup_right le_sup_right _

theorem cm_G [NumberField ↥(D.kF ⊔ A.M : Fld)] : IsCMField ↥(D.kF ⊔ A.M : Fld) := by
  haveI : FiniteDimensional ℚ A.M := ArtinGaloisProofs.InertiaFiniteIndex.fd_M A
  haveI := isTotallyReal_F_sup_M A
  haveI : IsTotallyComplex ↥(D.kF ⊔ A.M : Fld) := ArtinGaloisProofs.InertiaFiniteIndex.isTotallyComplex_sup A
  letI : Algebra ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) := (IntermediateField.inclusion (F_sup_M_le_kF_sup_M A)).toRingHom.toAlgebra
  have hmul := Module.finrank_mul_finrank ℚ ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld)
  have hsup : (D.kF ⊔ A.M : Fld) = B.E ⊔ (D.F ⊔ A.M) := by unfold Datum.kF; rw [sup_assoc]
  have hle : Module.finrank ℚ ↥(D.kF ⊔ A.M : Fld) ≤ 2 * Module.finrank ℚ ↥(D.F ⊔ A.M : Fld) := by
    have := IntermediateField.finrank_sup_le B.E (D.F ⊔ A.M : Fld)
    rw [B.dE] at this
    rw [hsup]
    exact this
  have hpos : 0 < Module.finrank ℚ ↥(D.F ⊔ A.M : Fld) := Module.finrank_pos
  have hne : Module.finrank ℚ ↥(D.kF ⊔ A.M : Fld) ≠ Module.finrank ℚ ↥(D.F ⊔ A.M : Fld) := by
    intro h
    have hEq := IntermediateField.eq_of_le_of_finrank_eq (F_sup_M_le_kF_sup_M A) h.symm
    have hR : IsTotallyReal ↥(D.kF ⊔ A.M : Fld) := by
      rw [← hEq]; exact isTotallyReal_F_sup_M A
    obtain w : InfinitePlace ↥(D.kF ⊔ A.M : Fld) := Classical.choice inferInstance
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w)) (IsTotallyReal.isReal w)
  have h2 : Module.finrank ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) = 2 := by
    have hp1 : 0 < Module.finrank ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) := by
      rcases Nat.eq_zero_or_pos (Module.finrank ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld)) with h0 | h0
      · rw [h0, mul_zero] at hmul
        exact absurd hmul.symm Module.finrank_pos.ne'
      · exact h0
    rcases Nat.lt_or_ge (Module.finrank ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld)) 2 with h | h
    · have h1 : Module.finrank ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) = 1 := by omega
      rw [h1, mul_one] at hmul
      exact absurd hmul.symm hne
    · have : Module.finrank ℚ ↥(D.F ⊔ A.M : Fld) * Module.finrank ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) ≤
          Module.finrank ℚ ↥(D.F ⊔ A.M : Fld) * 2 := by rw [hmul]; linarith
      have := Nat.le_of_mul_le_mul_left this hpos
      omega
  haveI : Algebra.IsQuadraticExtension ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld) := ⟨h2⟩
  exact IsCMField.ofCMExtension ↥(D.F ⊔ A.M : Fld) ↥(D.kF ⊔ A.M : Fld)
end cm
end ArtinGaloisProofs.RankOneHeckeRestriction
