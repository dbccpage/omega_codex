import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.ThetaClass

open Complex Matrix Finset
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
section
variable {R S : Type} [CommRing R] [CommRing S] (π : Equiv.Perm (Fin 4)) (h : ℕ) (t t' μ κ : R) (w u : Fin 4 → R) (i i' i'' : Fin 4)
def msN : R := ![0, 0, -1, -t] i * w 1 ^ 2 + ![0, -t, t, t] i * w 0 ^ 2
def msW : R := ((w i * w i') ^ 4) ^ h
def msU : R := (rt t i' - rt t i) ^ (2 * h + 1) * msW h w i'' 0
def msA : R := (κ * μ - rt t i + μ ^ 2 * rt t' (π i)) * w i ^ 2 + 2 * h * msN t w i
def msB : R := μ ^ 2 * (rt t' (π i') - rt t' (π i)) * msW h w i i' - msU h t w i i' i''
def msL : R := fiT t ![0, 1, 1, 1] w i i ^ h * u (π i)
def msR : R := ![μ, 1, 1, 1] i * u i * fiT t u w i i ^ h
def VeluCoordinateRelation : Prop := (∀ i ≠ 0, msA π h t t' μ κ w i = 0) ∧ ∀ i i' i'', [0, i, i', i''].Nodup → msB π h t t' μ w i i' i'' = 0
variable (f : R →+* S)
theorem legendre_root_map : f (rt t i) = rt (f t) i := by fin_cases i <;> simp [rt]
theorem map_veluWeight : f (msW h w i i') = msW h (f <| w ·) i i' := by simp [msW]
theorem map_veluUnit : f (msU h t w i i' i'') = msU h (f t) (f <| w ·) i i' i'' := by simp [msU, map_veluWeight, legendre_root_map]
theorem map_veluFirstRelation : f (msA π h t t' μ κ w i) = msA π h (f t) (f t') (f μ) (f κ) (f <| w ·) i := by
  have : f (msN t w i) = msN (f t) (f <| w ·) i := by fin_cases i <;> simp [msN]
  simp [msA, legendre_root_map, this, map_ofNat]
theorem map_veluSecondRelation : f (msB π h t t' μ w i i' i'') = msB π h (f t) (f t') (f μ) (f <| w ·) i i' i'' := by simp [msB, map_veluUnit, map_veluWeight, legendre_root_map]
theorem map_veluLeftSide : f (msL π h t w u i) = msL π h (f t) (f <| w ·) (f <| u ·) i := by fin_cases i <;> simp [msL, fiT, sigmaMonomial, map_sigmaCoefficientMatrix, fiP, sigmaExponentTable]
theorem map_veluRightSide : f (msR h t μ w u i) = msR h (f t) (f μ) (f <| w ·) (f <| u ·) i := by fin_cases i <;> simp [msR, fiT, sigmaMonomial, map_sigmaCoefficientMatrix]
theorem sigmaAdditionTerm_diag_smul (c d : R) : fiT t (d * u ·) (c * w ·) i i = (d * c) ^ 2 * fiT t u w i i := by simp only [fiT, sigmaMonomial]; ring
theorem veluRightSide_smul (c d : R) : msR h t μ (c * w ·) (d * u ·) i = d * ((d * c) ^ 2) ^ h * msR h t μ w u i := by
  rw [msR, sigmaAdditionTerm_diag_smul, msR, mul_pow _ _ h]; ring
theorem veluLeftSide_eq : msL π h t w u i = (![-1, 1, 1, 1] i * w i ^ 2) ^ h * u (π i) := by fin_cases i <;> simp [msL, fiT, sigmaMonomial, sigmaCoefficientMatrix, fiP, sigmaExponentTable, sq]
theorem veluWeight_smul (c : R) : msW h (c * w ·) i i' = (c ^ 8) ^ h * msW h w i i' := by rw [msW, msW, ← mul_pow]; congr 1; ring
variable {π h t t' μ κ w}
theorem VeluCoordinateRelation.map (r : VeluCoordinateRelation π h t t' μ κ w) : VeluCoordinateRelation π h (f t) (f t') (f μ) (f κ) (f <| w ·) :=
  ⟨fun i a => by rw [← map_veluFirstRelation, r.1 i a, map_zero], fun _ _ _ a => by rw [← map_veluSecondRelation, r.2 _ _ _ a, map_zero]⟩
theorem VeluCoordinateRelation.smul (r : VeluCoordinateRelation π h t t' μ κ w) (c : R) : VeluCoordinateRelation π h t t' μ κ (c * w ·) :=
  ⟨fun i a => by have := r.1 i a; simp only [msA, msN] at this ⊢; linear_combination c ^ 2 * this,
    fun _ _ _ a => by have := r.2 _ _ _ a; simp only [msB, msU, veluWeight_smul] at this ⊢; linear_combination (c ^ 8) ^ h * this⟩
theorem nodup_perm_symm_fin_four (z : π 0 = 0) {a b c : Fin 4} (n : [0, a, b, c].Nodup) : [0, π.symm a, π.symm b, π.symm c].Nodup := by
  simpa only [List.map, (Equiv.symm_apply_eq _).2 z.symm] using n.map π.symm.injective
theorem VeluCoordinateRelation.three (r : VeluCoordinateRelation π h t t' μ κ w) (z : π 0 = 0) : μ ^ 2 * msW h w (π.symm 1) (π.symm 2) = msU h t w (π.symm 1) (π.symm 2) (π.symm 3) ∧
    μ ^ 2 * t' * msW h w (π.symm 1) (π.symm 3) = msU h t w (π.symm 1) (π.symm 3) (π.symm 2) ∧
    μ ^ 2 * (t' - 1) * msW h w (π.symm 2) (π.symm 3) = msU h t w (π.symm 2) (π.symm 3) (π.symm 1) := by
  have a := r.2 _ _ _ (nodup_perm_symm_fin_four z (a := 1) (b := 2) (c := 3) (by decide))
  have b := r.2 _ _ _ (nodup_perm_symm_fin_four z (a := 1) (b := 3) (c := 2) (by decide))
  have c := r.2 _ _ _ (nodup_perm_symm_fin_four z (a := 2) (b := 3) (c := 1) (by decide))
  simp only [msB, Equiv.apply_symm_apply, show rt t' 1 = 0 from rfl, show rt t' 2 = 1 from rfl, show rt t' 3 = t' from rfl] at a b c
  exact ⟨by linear_combination a, by linear_combination b, by linear_combination c⟩
end
variable {π : Equiv.Perm (Fin 4)} {h : ℕ}
theorem VeluCoordinateRelation.uniq {F : Type} [CommRing F] [IsDomain F] {t t' μ κ t'' μ' κ' : F} {w} (r : VeluCoordinateRelation π h t t' μ κ w) (r' : VeluCoordinateRelation π h t t'' μ' κ' w) (z : π 0 = 0)
    (n : ∀ i, w i ≠ 0) (m : μ ≠ 0) : (μ' = μ ∨ μ' = -μ) ∧ t'' = t' ∧ κ' * μ' = κ * μ := by
  have W : ∀ i i', msW h w i i' ≠ 0 := fun i i' => by simp [msW, n]
  have a := mul_right_cancel₀ (W _ _) ((r'.three z).1.trans (r.three z).1.symm)
  have b := mul_right_cancel₀ (W _ _) ((r'.three z).2.1.trans (r.three z).2.1.symm)
  rw [a] at b
  have b := mul_left_cancel₀ (pow_ne_zero 2 m) b
  have c := (r'.1 1 (by decide)).trans (r.1 1 (by decide)).symm
  rw [msA, msA, a, b] at c
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.1 a, b, mul_right_cancel₀ (pow_ne_zero 2 (n 1)) (by linear_combination c)⟩
section
variable {p : ℕ} [Fact p.Prime] {t t' μ κ : ℂ_[p]} {w : Fin 4 → ℂ_[p]} (n : ∀ i, ‖w i‖ = 1)
include n
theorem norm_veluWeight_eq_one (i i') : ‖msW h w i i'‖ = 1 := by simp [msW, n]
theorem norm_veluUnit_eq_one (g : Gd t) {i i' i''} (d : [0, i, i', i''].Nodup) : ‖msU h t w i i' i''‖ = 1 := by
  have : ‖rt t i' - rt t i‖ = 1 := by
    have := g.1; have := g.2; have := (norm_sub_rev _ _).trans g.2
    fin_cases i <;> fin_cases i' <;> simp_all [rt]
  rw [msU, norm_mul, norm_pow, this, norm_veluWeight_eq_one n, one_pow, one_mul]
theorem VeluCoordinateRelation.gd (r : VeluCoordinateRelation π h t t' μ κ w) (z : π 0 = 0) (g : Gd t) : Gd t' := by
  obtain ⟨a, b, c⟩ := r.three z
  apply_fun norm at a b c
  rw [norm_mul, norm_veluWeight_eq_one n, norm_veluUnit_eq_one n g (nodup_perm_symm_fin_four z (by decide)), mul_one] at a b c
  rw [norm_mul, a, one_mul] at b c
  exact ⟨b, c⟩
end

variable {g : M2 ℤ} {m : Fin 2 → ℤ} {τ : Pt}
theorem det_levelThree_periodMatrix (y : τ ∈ Φ₃.T) : (Φ₃.per τ).det = -(2 * Real.pi * I)⁻¹ := by
  have := (th_sig y).leg
  rw [Matrix.det_fin_two, (thFam.per_eq τ 0).1, (thFam.per_eq τ 1).1, (thFam.per_eq τ 0).2, (thFam.per_eq τ 1).2]
  have e := mul_inv_cancel₀ two_pi_I_ne_zero
  change thFam.η τ 0 * thFam.P τ 1 - thFam.η τ 1 * thFam.P τ 0 = _ at this
  linear_combination -(2 * Real.pi * I)⁻¹ ^ 2 * this - (2 * Real.pi * I)⁻¹ * e
theorem isUnit_det_legendre_period_matrix (y : τ ∈ Φ₃.T) : IsUnit (Φ₃.per τ).det := by rw [det_levelThree_periodMatrix y]; exact (neg_ne_zero.2 (inv_ne_zero two_pi_I_ne_zero)).isUnit
theorem automorphy_mul_periodMatrix (g : M2 ℤ) (y : τ ∈ Φ₃.T) : PeriodChangeMatrix g τ * Φ₃.per τ = Φ₃.per (moebiusAction₄ g τ) * g.map (↑) := Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_det_legendre_period_matrix y)
theorem velu_torsion_coordinates_proportional (M : LegendreMoebiusStatement) (V : VeluIsogenyStatement) (hh : h ≤ 1) (pm : Prim 3 m) (k : Ker (2 * h + 1) g m) (q : Prm g π) (y : τ ∈ Φ₃.T) :
    VeluCoordinateRelation π h (thT (τ 0)) (thT (moebiusAction₄ g τ 0)) (PeriodChangeMatrix g τ 0 0) (PeriodChangeMatrix g τ 1 0) (Φ₃.Y 3 m · τ) ∧ ∀ N m', ∃ c ≠ 0, ∀ i,
      msL π h (thT (τ 0)) (Φ₃.Y 3 m · τ) (Φ₃.Y N (g *ᵥ m') · (moebiusAction₄ g τ)) i = c * msR h (thT (τ 0)) (PeriodChangeMatrix g τ 0 0) (Φ₃.Y 3 m · τ) (Φ₃.Y N m' · τ) i := by
  have hc : h = 0 ∨ h = 1 := by omega
  have v := V h g m π τ y (hc.imp_right fun e => by rw [e]; exact ⟨by norm_num, pm⟩) k q
  have pr : ∀ f : (Fin 4 → ℂ) → ℂ, ∏ k ∈ range h, f (fun i => Φ₃.Y (2 * h + 1) ((k + 1) • m) i τ) = f (Φ₃.Y 3 m · τ) ^ h := fun f => by
    rcases hc with rfl | rfl <;> simp
  refine ⟨⟨fun i a => ?_, fun i i' i'' a => ?_⟩, fun N m' => ?_⟩
  · have := v.sum i a
    rcases hc with rfl | rfl
    · simp only [msA, sum_range_zero, Nat.cast_zero] at this ⊢; linear_combination -(Φ₃.Y 3 m i τ) ^ 2 * this
    · have n := v.ne 0 one_pos i
      simp only [msA, msN, sum_range_one, Nat.cast_one, zero_add, one_smul, Nat.reduceMul, Nat.reduceAdd] at this n ⊢
      field_simp at this; linear_combination -this
  · have := v.prd i i' i'' a
    rw [pr fun w => (w i * w i') ^ 4, pr fun w => (w i'' * w 0) ^ 4] at this
    exact sub_eq_zero.2 this
  obtain ⟨c, c0, e⟩ := exists_raw_Y_eq_mul_sigma thFam 3 N m' τ
  obtain ⟨c', c0', e'⟩ := exists_raw_Y_eq_mul_sigma thFam 3 N (g *ᵥ m') (moebiusAction₄ g τ)
  set z := 8 * m' 0 / N * thFam.P τ 0 + 8 * m' 1 / N * thFam.P τ 1 with hz
  have P : ∀ a, PeriodChangeMatrix g τ 0 0 * thFam.P τ a = thFam.P (moebiusAction₄ g τ) 0 * g 0 a + thFam.P (moebiusAction₄ g τ) 1 * g 1 a := fun a => by
    have := congrFun (congrFun (automorphy_mul_periodMatrix g y) 0) a
    rw [Matrix.mul_apply, Matrix.mul_apply, th_sum, th_sum, (M.2.2.1 g (by rw [k.1]; positivity) τ y).2.2.2.1, (thFam.per_eq τ a).1,
      (thFam.per_eq _ 0).1, (thFam.per_eq _ 1).1, Matrix.map_apply, Matrix.map_apply] at this
    exact mul_left_cancel₀ (inv_ne_zero two_pi_I_ne_zero) (by linear_combination this)
  have Z : 8 * (g *ᵥ m') 0 / N * thFam.P (moebiusAction₄ g τ) 0 + 8 * (g *ᵥ m') 1 / N * thFam.P (moebiusAction₄ g τ) 1 = PeriodChangeMatrix g τ 0 0 * z := by
    have gm : ∀ a, (g *ᵥ m') a = g a 0 * m' 0 + g a 1 * m' 1 := fun a => Fin.sum_univ_two fun s => g a s * m' s
    rw [hz, gm, gm]; push_cast
    linear_combination -(8 * (m' 0 : ℂ) / N) * P 0 - 8 * (m' 1 : ℂ) / N * P 1
  refine ⟨c' * exp (PeriodChangeMatrix g τ 1 0 * PeriodChangeMatrix g τ 0 0 / 2 * z ^ 2) / (c * ((c * 1) ^ 2) ^ h), by simp [c0, c0'], fun i => ?_⟩
  have := v.map i z
  rw [pr fun w => fiT _ ![0, 1, 1, 1] w i i, pr fun w => fiT _ (thS (τ 0) · z) w i i] at this
  have r := veluRightSide_smul h (thT (τ 0)) (PeriodChangeMatrix g τ 0 0) (Φ₃.Y 3 m · τ) (thS (τ 0) · z) i 1 c
  simp only [one_mul] at r
  rw [show (fun i : Fin 4 => Φ₃.Y N m' i τ) = (c * thS (τ 0) · z) from funext e, r, ← mul_assoc, div_mul_cancel₀ _ (by simp [c0]), msL, msR, e', Z]
  change _ * (_ * thS _ _ _) = _
  linear_combination c' * this

end MumfordTateTateForms.LG.Sd
