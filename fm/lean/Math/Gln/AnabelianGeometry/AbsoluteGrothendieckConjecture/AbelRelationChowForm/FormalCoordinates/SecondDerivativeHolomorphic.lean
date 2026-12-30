import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.Holomorphy
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.SeparationOnLines

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def thetaDirectionalDerivative (la : Fin (d + 1 + e) → ℂ_[p]) : padicComplexPowerSeries p (d + 1 + e) →+ padicComplexPowerSeries p (d + 1 + e) where
  toFun G := ∑ j : Fin (d + 1), C (la (Fin.castAdd e j)) * pderiv (R := ℂ_[p]) (Fin.castAdd e j) G
  map_zero' := by simp
  map_add' F G := by simp only [map_add, mul_add, Finset.sum_add_distrib]

theorem dl_eq_sum_C_mul_pderiv (la : Fin (d + 1 + e) → ℂ_[p]) (G : padicComplexPowerSeries p (d + 1 + e)) :
    thetaDirectionalDerivative la G = ∑ j : Fin (d + 1), C (la (Fin.castAdd e j)) * pderiv (R := ℂ_[p]) (Fin.castAdd e j) G := rfl

theorem dl_C_mul (la : Fin (d + 1 + e) → ℂ_[p]) (a : ℂ_[p]) (G : padicComplexPowerSeries p (d + 1 + e)) :
    thetaDirectionalDerivative la (C a * G) = C a * thetaDirectionalDerivative la G := by
  rw [dl_eq_sum_C_mul_pderiv, dl_eq_sum_C_mul_pderiv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [pderiv_C_mul_padicComplex, mul_left_comm]

theorem dl_rescale (la : Fin (d + 1 + e) → ℂ_[p]) (q : ℂ_[p]) (G : padicComplexPowerSeries p (d + 1 + e)) :
    thetaDirectionalDerivative la (rescale (fun _ => q) G) = C q * rescale (fun _ => q) (thetaDirectionalDerivative la G) := by
  rw [dl_eq_sum_C_mul_pderiv, dl_eq_sum_C_mul_pderiv, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mvPowerSeries_pderiv_rescale, mul_left_comm]
  congr 1
  ext I
  rw [coeff_C_mul, coeff_rescale, coeff_rescale, coeff_C_mul, mul_left_comm]

theorem dl_mem_PT (hHT : openActionHodgeTateData p d e act c up) (la : Fin (d + 1 + e) → ℂ_[p]) {G : padicComplexPowerSeries p (d + 1 + e)}
    (hG : G ∈ allTateCoordinateSubring c up) : thetaDirectionalDerivative la G ∈ allTateCoordinateSubring c up := by
  rw [dl_eq_sum_C_mul_pderiv]
  exact Subring.sum_mem _ fun _ _ => Subring.mul_mem _ (PT_C _) (PT_der hHT _ hG)

theorem dl_comp_Lx (hHT : openActionHodgeTateData p d e act c up) (l x : Fin (d + 1 + e) → ℤ_[p]) (hx : ∀ l, up l (toV p x) = 0)
    (a : MvPowerSeries (Fin 1) ℂ_[p]) :
    thetaDirectionalDerivative (fun k => ∑ i, linearFormMatrixInv c up k i * GaussFieldAbelConverse.zc p (l i)) (oneVarSubst a (linearFormInCoordinates c up x)) =
      C (GaussFieldAbelConverse.zc p (l ⬝ᵥ x)) * oneVarSubst (pderiv (R := ℂ_[p]) 0 a) (linearFormInCoordinates c up x) := by
  have h1 := appendedLinearForms_dual_linearFormMatrixInv hHT (RingHom.id ℂ_[p]) x fun i => GaussFieldAbelConverse.zc p (l i)
  have h0 : ∀ m, appendedLinearForms c up (Fin.natAdd (d + 1) m) (toV p x) = 0 := fun m => by
    rw [appendedLinearForms, Fin.append_right, hx]
  rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := Finset.univ) (f := fun m : Fin e => _)
    (fun m _ => by rw [h0 m, map_zero, zero_mul]), add_zero] at h1
  have h2 : GaussFieldAbelConverse.zc p (l ⬝ᵥ x) = ∑ i, RingHom.id ℂ_[p] (GaussFieldAbelConverse.zc p (x i)) * GaussFieldAbelConverse.zc p (l i) := by
    rw [dotProduct, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm, RingHom.id_apply]
  rw [h2, ← h1, dl_eq_sum_C_mul_pderiv, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comp_der, map_mul, mul_left_comm, mul_assoc]
  rfl

theorem exists_eq_coord_smul_padicInt {h : ℕ} [Nonempty (Fin h)] (x : Fin h → ℤ_[p]) :
    ∃ (j : Fin h) (x' : Fin h → ℤ_[p]), x = x j • x' := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖x j‖
  have h1 : ∀ k, x j ∣ x k := fun k => by
    by_cases h0 : x j = 0
    · have h2 := hj k
      rw [h0, norm_zero, norm_le_zero_iff] at h2
      rw [h2]; exact dvd_zero _
    · have h3 : ((x j : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h => h0 (Subtype.ext h)
      refine ⟨⟨(x k : ℚ_[p]) / x j, ?_⟩, Subtype.ext ?_⟩
      · rw [norm_div]
        exact div_le_one_of_le₀ (hj k) (norm_nonneg _)
      · exact (mul_div_cancel₀ _ h3).symm
  choose x' hx' using h1
  exact ⟨j, x', funext hx'⟩

theorem hol_second_derivative_on_line (fn : FunAuxiliaryStatement p) (hHT : openActionHodgeTateData p d e act c up) {N : ℕ} {x : Fin N → Fin (d + 1 + e) → ℤ_[p]}
    {f μ B : padicComplexPowerSeries p (d + 1 + e)} {a : Fin N → MvPowerSeries (Fin 1) ℂ_[p]} (hf : memAllTateAlgebras f) (hμ : memAllTateAlgebras μ)
    (hD : isFrobeniusDifferenceDecomposition c up x f μ a B) (hN : 3 ≤ N)
    (hs : ∃ m : ℕ, ∀ t : Fin N → ℤ_[p], ∑ i, t i = 0 →
      ∃ l : Fin (d + 1 + e) → ℤ_[p], ∀ i, l ⬝ᵥ x i = (p : ℤ_[p]) ^ m * t i)
    {g : ℕ} (G : GaussField₂ p g) (β : (Fin (d + 1 + e) → ℤ_[p]) → G.CC)
    (hβ : ∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (i : Fin N) :
    ∃ (j : Fin (d + 1 + e)) (x' : Fin (d + 1 + e) → ℤ_[p]), x i = x i j • x' ∧
      Hol (fun a : Fin (d + 1 + e) → ℤ_[p] => β (a j • x'))
        (PowerSeries.derivative (R := G.CC) (PowerSeries.derivative (R := G.CC) (lineEval G.io (fun _ => β (x i)) (a i)))) := by
  classical
  have : Nonempty (Fin (d + 1 + e)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j, x', hx⟩ := exists_eq_coord_smul_padicInt (x i)
  refine ⟨j, x', hx, ?_⟩
  set β' : (Fin (d + 1 + e) → ℤ_[p]) → G.CC := fun a => β (a j • x') with hβ'
  have hl : ∀ a, β' a = ∑ k, G.io (GaussFieldAbelConverse.zc p (a k)) * β' (Pi.single k 1) := fun a => by
    rw [Finset.sum_eq_single j]
    · simp only [hβ', Pi.single_eq_same, Hv.linear_beta_map_smul hβ, map_one, one_mul]
    · intro b _ hb
      simp only [hβ', Pi.single_eq_of_ne (Ne.symm hb), Hv.linear_beta_map_smul hβ, map_zero, zero_mul, mul_zero]
    · simp
  have hy : β' (x i) = β (x i) := by rw [hβ']; exact (congrArg β hx).symm
  obtain ⟨m, hm⟩ := hs
  obtain ⟨i1, i2, h1, h2, h12⟩ := Hv.exists_two_other_indices_of_three_le hN i
  obtain ⟨l1, hl1⟩ := hm (Pi.single i1 1 - Pi.single i 1) (by simp [Finset.sum_sub_distrib])
  obtain ⟨l2, hl2⟩ := hm (Pi.single i2 1 - Pi.single i 1) (by simp [Finset.sum_sub_distrib])
  obtain ⟨-, hup, hB, hE⟩ := hD
  set D1 := thetaDirectionalDerivative (fun k => ∑ i, linearFormMatrixInv c up k i * GaussFieldAbelConverse.zc p (l1 i)) with hD1
  set D2 := thetaDirectionalDerivative (fun k => ∑ i, linearFormMatrixInv c up k i * GaussFieldAbelConverse.zc p (l2 i)) with hD2
  have hB0 : D2 B = 0 := by
    rw [hD2, dl_eq_sum_C_mul_pderiv]
    exact Finset.sum_eq_zero fun k _ => by rw [pderiv_B hB, mul_zero]
  have hS : D1 (D2 (∑ k, oneVarSubst (a k) (linearFormInCoordinates c up (x k)))) = C (((p : ℂ_[p]) ^ m) ^ 2) *
      oneVarSubst (pderiv (R := ℂ_[p]) 0 (pderiv (R := ℂ_[p]) 0 (a i))) (linearFormInCoordinates c up (x i)) := by
    rw [map_sum, map_sum, Finset.sum_eq_single i]
    · rw [hD1, hD2, dl_comp_Lx hHT _ _ (hup i), dl_C_mul, dl_comp_Lx hHT _ _ (hup i), hl1, hl2, ← mul_assoc,
        ← map_mul]
      simp [h1, h2, sq]
    · intro b _ hb
      rw [hD1, hD2, dl_comp_Lx hHT _ _ (hup b), dl_C_mul, dl_comp_Lx hHT _ _ (hup b), hl1, hl2]
      by_cases hb1 : b = i1
      · simp [hb1, h12, h1.symm]
      · simp [hb1, hb]
    · simp
  have hK := congrArg (fun F => lineEvalRingHom G.io (coordinatePointOfBeta c up G.io β') (D1 (D2 F))) hE
  simp only [map_add, map_sub, hB0, zero_add, hS] at hK
  rw [hD1, hD2, dl_C_mul, dl_C_mul, dl_rescale, dl_C_mul, dl_rescale, ← hD1, ← hD2] at hK
  simp only [map_mul, lineEvalRingHom_C, ev_rescale, evH_tau_comp_Lx G.io hl hHT, hy, map_natCast] at hK
  have p1 := hol_lineEvalRingHom_of_mem_allTate G.io hl fn G.io_norm hHT (dl_mem_PT hHT _ (dl_mem_PT hHT _ (PT_Phi hHT hf)) :
    D1 (D2 (toFormalCoordinates c up f)) ∈ _)
  have p2 := hol_lineEvalRingHom_of_mem_allTate G.io hl fn G.io_norm hHT (dl_mem_PT hHT _ (dl_mem_PT hHT _ (PT_Eul hHT (PT_Phi hHT hμ))) :
    D1 (D2 (partialEulerOperator₂ (toFormalCoordinates c up μ))) ∈ _)
  have p3 := (Hv.hol_rescale_and_val_rescale fn G.io G.io_norm G.norm_p hl p1).1
  have hp0 : G.io (((p : ℂ_[p]) ^ m) ^ 2) ≠ 0 := by
    rw [map_ne_zero]
    exact pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  have hi : (PowerSeries.C (G.io (((p : ℂ_[p]) ^ m) ^ 2))⁻¹ : PowerSeries G.CC) *
      PowerSeries.C (G.io (((p : ℂ_[p]) ^ m) ^ 2)) = 1 := by rw [← map_mul, inv_mul_cancel₀ hp0, map_one]
  have hC := hol_powerSeries_C G.io hl
  have hA := @hol_add_powerSeries _ _ _ _ _ _ _ G.io _ hl _ _ _ fn G.io_norm
  have hM := @hol_mul_powerSeries _ _ _ _ _ _ _ G.io _ hl _ _ _ fn G.io_norm
  have p4 := hM (hM (hC (β (x i))) (hC (β (x i)))) (hM (hC (G.io (((p : ℂ_[p]) ^ m) ^ 2))⁻¹)
    (hA (hA p1 (hM (hC (-1)) p2)) (hM (hC (-1)) (hM (hC (G.io (p : ℂ_[p])⁻¹)) (hM (hC p) (hM (hC p) p3))))))
  convert p4 using 1
  rw [lineEval_eq_lineEvalRingHom, derivative_lineEvalRingHom, Fin.sum_univ_one, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
    derivative_lineEvalRingHom, Fin.sum_univ_one, smul_eq_mul, mul_assoc]
  congr 2
  simp only [map_neg, map_one, map_natCast]
  linear_combination (-(lineEvalRingHom G.io (fun _ : Fin 1 => β (x i)) (pderiv (R := ℂ_[p]) 0 (pderiv (R := ℂ_[p]) 0 (a i))))) * hi -
    PowerSeries.C (G.io (((p : ℂ_[p]) ^ m) ^ 2))⁻¹ * hK

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
