import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitBoundedness.SecondBlockRows
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitMatrixBounds
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SplitOrbitalJointIntegrability

theorem main : XOrbBddY2 := by
  unfold XOrbBddY2 SplitOrbitRightCoordinatesBounded
  intro F k _ _ _ _ _ G Q n r j hn hr hj hjn a₁ a₂ h1 h2 R
  have hrn : r ≤ n := by omega
  obtain ⟨RN, hRN⟩ := inv_bdd Q n (Ring.inverse (upperLeftBlockEmbed n a₁).det * (upperLeftBlockEmbed n a₂).det) R
  obtain ⟨Ra, hRa⟩ := fixed_bdd Q (upperLeftBlockEmbed n a₁⁻¹)
  set bb := n - r + (j + r - n) with hbb
  have hjbb : j ≤ bb := by omega
  set D : Matrix (Fin n) (Fin n) Q.x.K := Matrix.diagonal fun t => if bb ≤ t.val then -(2 * Q.dv) else 1 with hD
  obtain ⟨RD, hRD⟩ := fixed_bdd Q D
  obtain ⟨RWi, hRWi⟩ := inv_bdd Q n D.det (max (n * (RN * Ra)) 1)
  refine ⟨n * (RD * RWi), fun U p hb t => ?_⟩
  have hb' : ∀ i c, ‖sM Q n r j a₁ a₂ U p i c‖ ≤ R := hb
  have hN := hRN _ (det_orbitPoint_eq_inverse_mul Q n r j hrn hj a₁ a₂ U p) hb'
  have hV := mul_bdd Q hN hRa
  let W : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun s c' =>
    if h : bb ≤ c'.val ∧ j ≤ s.val then ((sM Q n r j a₁ a₂ U p)⁻¹ * upperLeftBlockEmbed n a₁⁻¹) s ⟨c'.val - (n - r), by omega⟩
    else if s = c' then 1 else 0
  have hYW : Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 (fun _ => 0) * W = D := by
    refine Matrix.ext fun i c' => ?_
    rw [Matrix.mul_apply]
    by_cases hc' : bb ≤ c'.val
    · by_cases hi : j ≤ i.val
      · have hc'' : c'.val - (n - r) < r := by omega
        rw [show (∑ t, Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 (fun _ => 0) i t * W t c') =
            (Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 (fun _ => 0) * ((sM Q n r j a₁ a₂ U p)⁻¹ * upperLeftBlockEmbed n a₁⁻¹)) i
              ⟨c'.val - (n - r), by omega⟩ from ?_]
        · rw [key Q n r j hn hj hjn a₁ a₂ h1 h2 U p i _ hi hc'']
          simp only [hD, Matrix.diagonal_apply, QS.shiftedIndicatorMatrix]
          split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.val_mk] at *; omega) | simp_all
        · rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : j ≤ t.val
          · simp only [W, Matrix.of_apply, dif_pos (And.intro hc' ht)]
          · rw [Y_zero_lt Q n r j hn hj hjn _ i t (by omega), zero_mul, zero_mul]
      · rw [Finset.sum_eq_single i]
        · have hic : i ≠ c' := fun e => by subst e; omega
          have hh : ¬ (bb ≤ c'.val ∧ j ≤ i.val) := fun h => hi h.2
          rw [Y_low_j Q n r j hn hj hjn _ i i (by omega), if_pos rfl, one_mul]
          simp only [W, Matrix.of_apply, dif_neg hh, if_neg hic, hD, Matrix.diagonal_apply]
        · intro t _ ht
          rw [Y_low_j Q n r j hn hj hjn _ i t (by omega), if_neg (Ne.symm ht), zero_mul]
        · simp
    · rw [Finset.sum_eq_single c']
      · have hh : ¬ (bb ≤ c'.val ∧ j ≤ c'.val) := fun h => hc' h.1
        rw [splitBlockSectionMatrix_zero_apply_of_col_lt Q n r j hn hj hjn _ i c' (by omega)]
        simp only [W, Matrix.of_apply, dif_neg hh, if_true, hD, Matrix.diagonal_apply, mul_one]
        split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.val_mk] at *; omega) | simp_all
      · intro t _ ht
        have hh : ¬ (bb ≤ c'.val ∧ j ≤ t.val) := fun h => hc' h.1
        simp only [W, Matrix.of_apply, dif_neg hh, if_neg ht, mul_zero]
      · simp
  have hdetW : W.det = D.det := by
    have := congrArg Matrix.det hYW
    rwa [det_mul, det_splitBlockSectionMatrix_eq_one, one_mul] at this
  have hDne : D.det ≠ 0 := by
    rw [hD, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun t _ => ?_
    split_ifs
    · exact neg_ne_zero.2 (two_mul_delta_ne_zero Q)
    · exact one_ne_zero
  have hWb : ∀ s c, ‖W s c‖ ≤ max (n * (RN * Ra)) 1 := by
    intro s c
    simp only [W, Matrix.of_apply]
    split_ifs
    · exact (hV _ _).trans (le_max_left _ _)
    · simp
    · simp
  have hWi := hRWi W hdetW hWb
  have hYe : Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 (fun _ => 0) = D * W⁻¹ := by
    rw [← hYW, Matrix.mul_nonsing_inv_cancel_right _ _ (by rw [hdetW]; exact isUnit_iff_ne_zero.2 hDne)]
  have hYb := mul_bdd Q hRD hWi
  rw [← splitBlockSectionMatrix_zero_apply_baseCoord Q n r j hn p.2.2.2.1 t, hYe]
  exact hYb _ _

end ArtinGaloisProofs.OrbitMatrixBounds
