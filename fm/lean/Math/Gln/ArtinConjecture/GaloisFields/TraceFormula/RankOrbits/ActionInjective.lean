import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.StabiliserCriterion
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

theorem isRankSectionMatrix_of_left_inverse {r : ℕ} {y v : Matrix (Fin N) (Fin N) k} (hy : IsRankSectionMatrix N r y) (hvy : v * y = 1) : IsRankSectionMatrix N r v := by
  obtain ⟨hu, hc, hr⟩ := hy
  have hyv : y * v = 1 := mul_eq_one_comm.mp hvy
  refine ⟨unitri_inv hu hvy, fun i j hij hj => ?_, fun i j hij hi => ?_⟩
  · have e : (v * y) i j = v i j * y j j := mul_single _ _ i j j (fun l hl => by rw [hc l j hl hj, mul_zero])
    rw [hvy, hu.1, mul_one, one_apply_ne hij] at e
    exact e.symm
  · have e : (y * v) i j = y i i * v i j := mul_single _ _ i j i (fun l hl => by rw [hr i l (Ne.symm hl) hi, zero_mul])
    rw [hyv, hu.1, one_mul, one_apply_ne hij] at e
    exact e.symm

theorem isRankSectionMatrix_mul {r : ℕ} {y y' : Matrix (Fin N) (Fin N) k} (hy : IsRankSectionMatrix N r y) (hy' : IsRankSectionMatrix N r y') : IsRankSectionMatrix N r (y * y') := by
  obtain ⟨hu, hc, hr⟩ := hy
  obtain ⟨hu', hc', hr'⟩ := hy'
  refine ⟨ArtinGaloisProofs.ka1.unitri_mul hu hu', fun i j hij hj => ?_, fun i j hij hi => ?_⟩
  · rw [mul_single _ _ i j j (fun l hl => by rw [hc' l j hl hj, mul_zero]), hc i j hij hj, zero_mul]
  · rw [mul_single _ _ i j i (fun l hl => by rw [hr i l (Ne.symm hl) hi, zero_mul]), hr' i j hij hi, mul_zero]

theorem act_inj (c : Conj F k) {r : ℕ} (hN : 2 * r < N) {y y' v v' : Matrix (Fin N) (Fin N) k}
    (hy : IsRankSectionMatrix N r y) (hy' : IsRankSectionMatrix N r y') (hvy : v * y = 1) (hvy' : v' * y' = 1)
    {a a' : Matrix (Fin r) (Fin r) k} (ha : IsUnit a.det) {z : k}
    (h : v * sCirc c N r a * bar c y = z • (v' * sCirc c N r a' * bar c y')) :
    z = 1 ∧ a = a' ∧ IsInUnipotentStabiliser₂ c N r (y' * v) ∧ y' = (y' * v) * y := by
  have hyv : y * v = 1 := mul_eq_one_comm.mp hvy
  have hyv' : y' * v' = 1 := mul_eq_one_comm.mp hvy'
  have key : (y' * v) * sCirc c N r a = z • (sCirc c N r a' * bar c (y' * v)) := by
    have h1 : y' * (v * sCirc c N r a * bar c y) * bar c v = y' * (z • (v' * sCirc c N r a' * bar c y')) * bar c v := by
      rw [h]
    calc (y' * v) * sCirc c N r a = y' * (v * sCirc c N r a * bar c y) * bar c v := by
          rw [show y' * (v * sCirc c N r a * bar c y) * bar c v = y' * v * sCirc c N r a * (bar c y * bar c v) by
            simp only [Matrix.mul_assoc], ← ArtinGaloisProofs.ka1.bar_mul, hyv, ArtinGaloisProofs.ka1.bar_one, Matrix.mul_one]
      _ = y' * (z • (v' * sCirc c N r a' * bar c y')) * bar c v := h1
      _ = z • (sCirc c N r a' * bar c (y' * v)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ArtinGaloisProofs.ka1.bar_mul]
          congr 1
          calc y' * (v' * sCirc c N r a' * bar c y') * bar c v = (y' * v') * sCirc c N r a' * (bar c y' * bar c v) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hyv', Matrix.one_mul]
  obtain ⟨hz, haa, hst⟩ := st_of_eq c hN (isRankSectionMatrix_mul hy' (isRankSectionMatrix_of_left_inverse hy hvy)) ha key
  refine ⟨hz, haa, hst, ?_⟩
  rw [Matrix.mul_assoc, hvy, Matrix.mul_one]

end ArtinGaloisProofs.RankOrbits
