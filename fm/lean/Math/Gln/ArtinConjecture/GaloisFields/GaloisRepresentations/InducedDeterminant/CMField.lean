import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.Value
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.InducedDetHeckeCharacter
open DworkFamily.St (Fld Qb)
open ArtinGalois.Fam
open ArtinGalois.Fam.InducedDetHeckeCharacter (CompositumIsCM)

theorem compositumIsCM_holds : CompositumIsCM := by
  intro B D _
  have hFk : D.F ≤ D.kF := le_sup_right
  have hEk : B.E ≤ D.kF := le_sup_left
  let _ : Algebra D.F D.kF := (IntermediateField.inclusion hFk).toRingHom.toAlgebra
  have : IsScalarTower ℚ D.F D.kF := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let _ : Algebra B.E D.kF := (IntermediateField.inclusion hEk).toRingHom.toAlgebra
  have tc : IsTotallyComplex D.kF := isTotallyComplex_of_algebra B.E D.kF
  have fdk : FiniteDimensional ℚ D.kF := inferInstance
  have fdF : FiniteDimensional ℚ D.F := inferInstance
  have fdE : FiniteDimensional ℚ B.E := inferInstance
  have fdFk : FiniteDimensional D.F D.kF := FiniteDimensional.right ℚ D.F D.kF
  have tower := Module.finrank_mul_finrank ℚ D.F D.kF
  have hle : Module.finrank ℚ D.kF ≤ Module.finrank ℚ B.E * Module.finrank ℚ D.F :=
    IntermediateField.finrank_sup_le B.E D.F
  rw [B.dE] at hle
  have posF : 0 < Module.finrank ℚ D.F := Module.finrank_pos
  have posd : 0 < Module.finrank D.F D.kF := Module.finrank_pos
  have ne1 : Module.finrank D.F D.kF ≠ 1 := by
    intro h1
    rw [h1, mul_one] at tower
    have e : D.F = D.kF := IntermediateField.eq_of_le_of_finrank_eq hFk tower
    have hEF : B.E ≤ D.F := e ▸ hEk
    have hbot : B.E = ⊥ := by
      have := D.hEF
      rw [inf_eq_left.2 hEF] at this
      exact this
    have := B.dE
    rw [hbot, IntermediateField.finrank_bot] at this
    exact absurd this (by norm_num)
  have hd : Module.finrank D.F D.kF = 2 := by
    have : Module.finrank ℚ D.F * Module.finrank D.F D.kF ≤ Module.finrank ℚ D.F * 2 := by
      rw [tower]; linarith
    have := Nat.le_of_mul_le_mul_left this posF
    omega
  have : Module.Free D.F D.kF := Module.Free.of_divisionRing D.F D.kF
  have : Algebra.IsQuadraticExtension D.F D.kF := { finrank_eq_two' := hd }
  exact IsCMField.ofCMExtension D.F D.kF

end ArtinGaloisProofs.InducedDetHeckeCharacter
