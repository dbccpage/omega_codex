import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.TopOfTower
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.AdmissibleField
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.CoefficientRing
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem gal_anti {F F' : Fld} (h : F ≤ F') : Gal F' ≤ Gal F := fun _ hg => mem_gal.2 fun x hx => mem_gal.1 hg x (h hx)

theorem realSubfield_le_field (d9 : I9 d8) : d2.kp ≤ d9.F := by
  have h1 := tower_mono d9.tower d9.m le_rfl
  show d2.kp ≤ d9.t d9.m
  exact ((d7.st2.1.1.trans le_sup_left).trans le_sup_left).trans h1

theorem root_mem {K : Fld} {x a δ : Qb} (hx : x ^ 2 = (a / δ) ^ 2) (ha : a ∈ K) (hδ : δ ∈ K) : x ∈ K := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with h | h
  · rw [h]; exact div_mem ha hδ
  · rw [h]; exact neg_mem (div_mem ha hδ)

theorem k_sup {F : Fld} (h : d2.kp ≤ F) : d2.k ⊔ F = kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F := by
  have hF : F ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F := le_sup_left
  have hEk : d2.E ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F := le_sup_right
  have hq1 : (d2.q1 : Qb) ≠ 0 := by exact_mod_cast d2.prime.1.ne_zero
  have e1 : ArtinGalois.Data.sq (-(d2.q2 : ℚ)) ^ 2 = -(d2.q2 : Qb) := by rw [sq_sq]; simp
  have e2 : ArtinGalois.Data.sq ((d2.q1 : ℚ) * d2.q2) ^ 2 = (d2.q1 : Qb) * d2.q2 := by rw [sq_sq]; simp
  have e3 : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ^ 2 = -(d2.q1 : Qb) := by rw [sq_sq]; simp
  apply le_antisymm
  · show (d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) ⊔ sqrtF ((d2.l1 : ℚ) * d2.l2)) ⊔ F ≤ _
    refine sup_le (sup_le (sup_le hEk ?_) ?_) hF
    · rw [sqrtF, IntermediateField.adjoin_simple_le_iff]
      have ha : ArtinGalois.Data.sq ((d2.q1 : ℚ) * d2.q2) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F :=
        hF (h (le_sup_left (a := sqrtF ((d2.q1 : ℚ) * d2.q2))
          (IntermediateField.mem_adjoin_simple_self ℚ _)))
      have hδ : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F :=
        hEk (IntermediateField.mem_adjoin_simple_self ℚ _)
      refine root_mem ?_ ha hδ
      rw [div_pow, e1, e2, e3]
      field_simp
    · exact ((le_sup_right (a := sqrtF ((d2.q1 : ℚ) * d2.q2))).trans h).trans hF
  · refine sup_le le_sup_right ?_
    have hE : d2.E ≤ d2.k := le_sup_left.trans le_sup_left
    exact hE.trans le_sup_left

end ArtinGaloisProofs.B3pre2
