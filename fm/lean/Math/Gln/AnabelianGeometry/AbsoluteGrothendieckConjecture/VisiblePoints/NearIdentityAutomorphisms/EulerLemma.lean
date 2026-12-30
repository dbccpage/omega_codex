import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicDensity

noncomputable section

namespace AbsoluteGrothendieck.W80.NearIdentityAutomorphisms

open Polynomial AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.KummerTowerAverages AbsoluteGrothendieck.GaussFields.H0
open scoped IntermediateField

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC]

theorem gaussField_minpoly_map_eq (S : gaussFieldSetting p CC) : (minpoly S.FF0 S.x).map (algebraMap S.FF0 CC) = S.F := by
  obtain ⟨FK, hmapF, hFKdeg, hFKm⟩ := exists_monic_map_eq_F S
  have hxK : IsIntegral S.FF0 S.x := gaussFieldSetting_isIntegral_generator S
  have hFKx : aeval S.x FK = 0 := by rw [aeval_def, ← eval_map, hmapF]; exact S.F_root
  have hmin : FK = minpoly S.FF0 S.x := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxK) hFKm
      (minpoly.dvd _ _ hFKx) ?_
    rw [hFKdeg]
    have h := S.F_min ((minpoly S.FF0 S.x).map (algebraMap S.FF0 CC))
      ((Polynomial.map_ne_zero_iff (algebraMap S.FF0 CC).injective).2 (minpoly.ne_zero hxK))
      (fun n => by rw [coeff_map]; exact ((minpoly S.FF0 S.x).coeff n).2)
      (by rw [eval_map, ← aeval_def, minpoly.aeval])
    rwa [natDegree_map] at h
  rw [← hmin, hmapF]

theorem min_coeff (S : gaussFieldSetting p CC) (j : ℕ) :
    ‖(((minpoly S.FF0 S.x).coeff j : S.FF0) : CC)‖ ≤ 1 := by
  have := (S.F_coeff j).2
  rw [← gaussField_minpoly_map_eq S, coeff_map] at this
  exact this

theorem de_eq_aeval_derivative_minpoly (S : gaussFieldSetting p CC) : S.de = aeval S.x (derivative (minpoly S.FF0 S.x)) := by
  rw [gaussFieldSetting.de, aeval_def, ← eval_map, ← derivative_map, gaussField_minpoly_map_eq S]

theorem euler_lemma_integral_polynomial (S : gaussFieldSetting p CC) (z : CC) (hz : z ∈ S.FF) (hz1 : ‖z‖ ≤ 1) :
    ∃ q : S.FF0[X], (∀ i, ‖((q.coeff i : S.FF0) : CC)‖ ≤ 1) ∧ aeval S.x q = S.de * z := by
  have hxK : IsIntegral S.FF0 S.x := gaussFieldSetting_isIntegral_generator S
  obtain ⟨k0, hk0, hk1⟩ := exists_mem_FF0_one_lt_norm S
  let _ : NontriviallyNormedField S.FF0 :=
    { (inferInstance : NormedField S.FF0) with non_trivial := ⟨⟨k0, hk0⟩, hk1⟩ }
  have : CompleteSpace S.FF0 := (isClosed_FF0 S).completeSpace_coe
  have : FiniteDimensional S.FF0 S.FF0⟮S.x⟯ := IntermediateField.adjoin.finiteDimensional hxK
  have : CharZero S.FF0 := (algebraMap S.FF0 CC).charZero
  let pb := IntermediateField.adjoin.powerBasis hxK
  have hcoe : ∀ q : S.FF0[X], ((aeval pb.gen q : S.FF0⟮S.x⟯) : CC) = aeval S.x q := fun q =>
    (aeval_algebraMap_apply CC pb.gen q).symm
  have hFKgen : aeval pb.gen (minpoly S.FF0 S.x) = 0 := by
    apply Subtype.ext
    rw [hcoe, minpoly.aeval]; rfl
  let f : AbsoluteValue S.FF0⟮S.x⟯ ℝ :=
    { toFun := fun b => ‖(b : CC)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : CC) b }
  have hsn : ∀ v : S.FF0⟮S.x⟯, spectralNorm S.FF0 S.FF0⟮S.x⟯ v = ‖(v : CC)‖ := fun v =>
    (spectralNorm_unique_field_norm_ext (K := S.FF0) (L := S.FF0⟮S.x⟯) (f := f)
      (fun k => rfl) v).symm
  have hzL := mem_adjoin_x_of_mem_FF S z hz
  obtain ⟨-, hmem⟩ := euler_derivative_mul_mem_adjoin_unitBall pb.gen (minpoly S.FF0 S.x) (minpoly.monic hxK)
    (min_coeff S) hFKgen pb.adjoin_gen_eq_top
  obtain ⟨q, hq, hqe⟩ := (mem_polynomialAdjoinSubring_iff _ pb.gen _).1 (hmem ⟨z, hzL⟩ (by rw [hsn]; exact hz1))
  refine ⟨q, hq, ?_⟩
  rw [← hcoe, hqe, IntermediateField.coe_mul, hcoe, ← de_eq_aeval_derivative_minpoly]

end AbsoluteGrothendieck.W80.NearIdentityAutomorphisms
