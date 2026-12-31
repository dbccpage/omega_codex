import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.AdditiveCharacterMeasures

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical NNReal

noncomputable section
namespace GeneralLinearForms.LocalBijection.CharacterLc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)

open GeneralLinearForms.Pairs.Stable
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} (L : Place v) {c : (kv v)ˣ} {r : ℝ≥0} {β : Multiset ℂ} {ψ : AddChar (kv v) ℂ}

theorem cell_measure (r0 : r ≠ 0) : cell (m := m) (r • L.μ) L.ϖ = cell L.μ L.ϖ := funext₂ fun A l => by
  have := L.self.haar
  rw [cell, cell, matrixMeasure_smul, setAverage_eq, setAverage_eq, measureReal_nnreal_smul_apply, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_smul,
    mul_comm _ (Measure.real _ _), mul_inv, inv_mul_cancel_right₀ (by simp [r0])]
theorem ratio_measure (r0 : r ≠ 0) : IsRatio (m := m) (r • L.μ) L.ϖ n = IsRatio L.μ L.ϖ n := by
  unfold IsRatio Converges zeta; rw [cell_measure L r0]
theorem ratio_left [AdeleTopologyProperties K] {A B : GLv v m → ℂ} {t : Fin m → (kv v)ˣ} {j : Fin m → ℤ} {b : ℂ} (b0 : b ≠ 0) (ht : ∀ i, ‖(t i).val‖ = q v ^ (-j i)) (hA : ∀ h, A (dg t * h) = b * B h) {F}
    (h : IsRatio L.μ L.ϖ n β A F) : IsRatio L.μ L.ϖ n β B ((fun s => (q v : ℂ) ^ twoRhoPairing j * b * qs v (s - (n - m) / 2) ^ ∑ i, j i)⁻¹ * F) := by
  have M := mono_shift (v := v) (mul_ne_zero (zpow_ne_zero (twoRhoPairing j) (Cell.q0 (v := v))) b0) ((n - m) / 2) (∑ i, j i)
  refine ⟨M.inv.mul_mem h.1, fun s hs => ?_, fun s hs => ?_⟩
  · have d0 (g : GLv v m) : ‖g.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (GeneralLinearGroup.det g).ne_zero
    have e (g) : (‖power n A s (dg t * g)‖ : ℂ) = ‖b * exp ((s - (n - m) / 2) * Real.log ‖(dg t).val.det‖)‖ * (‖power n B s g‖ : ℂ) := by
      rw [← ofReal_mul, ← norm_mul, power, power, hA, Units.val_mul, det_mul, norm_mul (Matrix.det _), Real.log_mul (d0 _) (d0 _), ofReal_add, mul_add, exp_add]
      congr 2; ring
    have := (Equiv.addLeft j).summable_iff.2 (h.2.1 s hs)
    simp only [Function.comp_def, Equiv.coe_addLeft, cell_left L _ t j ht, e, cell_smul] at this
    rwa [summable_mul_left_iff (zpow_ne_zero _ Cell.q0), summable_mul_left_iff (by simp [b0])] at this
  · rw [Pi.mul_apply, Pi.inv_apply, inv_mul_eq_iff_eq_mul₀ (M.ne s), h.2.2 s hs, mul_left_comm, zeta, zeta, ← (Equiv.addLeft j).tsum_eq]
    congr 1
    rw [← tsum_mul_left]
    congr 1; funext l
    rw [Equiv.coe_addLeft, cell_power', cell_power', cell_left L _ t j ht, funext hA, cell_smul]
    simp only [Pi.add_apply, Finset.sum_add_distrib, zpow_add₀ (residueCardPow_ne_zero _)]
    ring

theorem model_shift (π : Irr v n) (c : (kv v)ˣ) (y : GLv v n) {W} (h : W ∈ whittakerModel π.ρ ψ) : (fun g => W (torus n c * g * y)) ∈ whittakerModel π.ρ (ψ.mulShift c.val) := by
  obtain ⟨Λ, x, a, rfl⟩ := h
  exact ⟨_, π.ρ y x, Models.Functional.shift a c, funext fun g => by simp [WeightedShifting.coef]⟩
theorem model_unshift (π : Irr v n) (y : GLv v n) {W} (h : W ∈ whittakerModel π.ρ (ψ.mulShift c.val)) : (fun g => W ((torus n c)⁻¹ * g * y)) ∈ whittakerModel π.ρ ψ := by
  have := model_shift π c⁻¹ y h
  rwa [AddChar.mulShift_mulShift, c.mul_inv, AddChar.mulShift_one, show torus n c⁻¹ = (torus n c)⁻¹ by rw [torus, torus, diagonal_units_inv₂]; congr 1] at this
theorem model_central [AdeleTopologyProperties K] (π : Irr v n) {W} (h : W ∈ whittakerModel π.ρ ψ) : Central π.central W := by
  obtain ⟨Λ, x, -, rfl⟩ := h
  intro z g
  rw [WeightedShifting.coef, map_mul, Module.End.mul_apply, π.scalarMatrix_action_eq_central_smul, map_smul]; rfl
theorem inv_shift : (ψ.mulShift c.val)⁻¹ = ψ⁻¹.mulShift c.val := AddChar.ext _ _ fun x => by simp [AddChar.inv_apply]

theorem right_smul (le : m ≤ n) (d : Datum v n m) (h : GLv v m) : d.right (r • L.μ) (L.ψ.mulShift c.val) h = ((r : ℝ) : ℂ) ^ (m * ((n : ℤ) - m - 1).natAbs) *
    (rowIntegral L.μ (sharp m d.W) h * sharp m d.W' h * if m = n then hat L.μ L.ψ d.Φ (c.val • lastRow₄ h) else 1) := by
  have := L.self.haar
  simp only [Datum.right, rowIntegral, hat, WeightedShifting.vec, matrixMeasure_smul, pi_smul, integral_smul_nnreal_measure, NNReal.smul_def, real_smul, NNReal.coe_pow, ofReal_pow, dotProduct_smul, smul_eq_mul,
    AddChar.mulShift_apply]
  split_ifs with e
  · subst e
    simp only [Nat.sub_self, Nat.zero_sub, mul_zero, pow_zero, sub_self, zero_sub, Int.natAbs_neg, Int.natAbs_one, mul_one]
    ring
  · rw [show ((n : ℤ) - m - 1).natAbs = n - m - 1 by omega]
    ring

theorem pairs [AdeleTopologyProperties K] (hr : (r : ℝ) = √‖c.val‖) (le : m ≤ n) (π : Irr v n) (π' : Irr v m) {P}
    (h : HasFactors L.μ L.ψ L.ϖ le (rankinSelbergData (whittakerModel π.ρ L.ψ) (whittakerModel π'.ρ L.ψ⁻¹)) β P) :
    HasFactors (r • L.μ) (L.ψ.mulShift c.val) L.ϖ le (rankinSelbergData (whittakerModel π.ρ (L.ψ.mulShift c.val)) (whittakerModel π'.ρ (L.ψ.mulShift c.val)⁻¹)) β
      fun s => π.central c ^ m * π'.central c ^ n * absPow ((n * m : ℕ) * (s - 1 / 2)) c * P s := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := π'.pos; omega⟩
  have c0 := norm_pos_iff.2 c.ne_zero
  have r0 : r ≠ 0 := fun e => (Real.sqrt_pos.2 c0).ne (by rw [← hr, e]; rfl)
  obtain ⟨J, hJ⟩ := norm_zpow c
  have nrm : ∀ N : ℕ, ‖(c ^ N).val‖ = q v ^ (J * N) := fun N => by rw [Units.val_pow_eq_pow_val, norm_pow, hJ, _root_.zpow_mul, zpow_natCast]
  rw [inv_shift]
  set D' := rankinSelbergData (whittakerModel π.ρ (L.ψ.mulShift c.val)) (whittakerModel π'.ρ (L.ψ⁻¹.mulShift c.val))
  have into : ∀ d ∈ D', Stable.moved c d ∈ rankinSelbergData (whittakerModel π.ρ L.ψ) (whittakerModel π'.ρ L.ψ⁻¹) := fun d hd =>
    ⟨model_unshift π _ hd.1, by simpa only [mul_one, Stable.moved] using model_unshift π' 1 hd.2.1, hd.2.2⟩
  have onto : ∀ d ∈ rankinSelbergData (whittakerModel π.ρ L.ψ) (whittakerModel π'.ρ L.ψ⁻¹), ∃ d' ∈ D', Stable.moved c d' = d := fun d hd =>
    ⟨⟨_, _, d.Φ⟩, ⟨model_shift π c (tail n (m + 1) c)⁻¹ hd.1, model_shift π' c 1 hd.2.1, hd.2.2⟩, by simp [Stable.moved, mul_assoc]⟩
  have ne := π.central_ne_zero
  have ne' := π'.central_ne_zero
  have y0 : (√‖c.val‖ : ℂ) ^ ((m + 1) * ((n : ℤ) - (m + 1 : ℕ) - 1).natAbs) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (Real.sqrt_pos.2 c0).ne')
  have b1 := pow_ne_zero (n - (m + 1)) (ne' c)
  have b2 : π.central c⁻¹ ^ (m + 1) * π'.central c⁻¹ ^ (m + 1) * (∏ i : Fin (n - (m + 1) - 1), ‖(c ^ i.val).val‖⁻¹ ^ (m + 1) : ℝ) / _ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ne _)) (pow_ne_zero _ (ne' _))) (ofReal_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => by simp))) y0
  have z1 := fun d (hd : d ∈ D') F => ratio_left L (n := n) (β := β) (F := F) (j := fun i => -(J * (n - 1 - i.val))) b1
    (fun i => by rw [nrm, neg_neg]; congr 2; have := i.2; omega) (moved_left le d (model_central π' hd.2.1))
  have z2 := fun d (hd : d ∈ D') F => ratio_left L (n := n) (β := β.map (starRingEnd ℂ)) (F := F) (j := fun i => -(J * ((m + 1 : ℕ) - i.val))) (B := d.right (r • L.μ) (L.ψ.mulShift c.val)) b2
    (fun i => by rw [nrm, neg_neg]; congr 2; have := i.2; omega) fun h => (moved_right L le d (model_central π hd.1) (model_central π' hd.2.1) h).trans (by
      rw [right_smul L le, hr, ← mul_assoc (_ / _), div_mul_cancel₀ _ y0])
  have M1 := mono_shift (v := v) (mul_ne_zero (zpow_ne_zero (twoRhoPairing fun i : Fin (m + 1) => -(J * (n - 1 - i.val))) (Cell.q0 (v := v))) b1) ((n - (m + 1 : ℕ)) / 2) (∑ i : Fin (m + 1), -(J * (n - 1 - i.val)))
  have M2 := mono_shift (v := v) (mul_ne_zero (zpow_ne_zero (twoRhoPairing fun i : Fin (m + 1) => -(J * ((m + 1 : ℕ) - i.val))) (Cell.q0 (v := v))) b2) ((n - (m + 1 : ℕ)) / 2)
    (∑ i : Fin (m + 1), -(J * ((m + 1 : ℕ) - i.val)))
  refine ⟨fun d hd => ?_, M1.inv.span h.left (fun _ ⟨_, _, k⟩ => k.1) ?_, M2.inv.span h.right (fun _ ⟨_, _, k⟩ => k.1) ?_⟩
  · obtain ⟨F, F', a, b, e⟩ := h.equation _ (into d hd)
    rw [ratio_measure L r0]
    refine ⟨_, _, z1 d hd F a, z2 d hd F' b, fun s => ?_⟩
    have Q := powers le hJ s
    have inv : ∀ η : (kv v)ˣ →* ℂ, η c⁻¹ = (η c)⁻¹ := fun η => eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
    have C : π.central c⁻¹ ^ (m + 1) * π'.central c⁻¹ ^ (m + 1) * (π.central c ^ (m + 1) * π'.central c ^ n) = π'.central c ^ (n - (m + 1)) := by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le le
      have := ne c; have := ne' c
      rw [inv, inv, Nat.add_sub_cancel_left, inv_pow, inv_pow, pow_add _ (m + 1)]
      field_simp
    have E : (‖c.val‖ : ℂ) ^ ((n * (m + 1) : ℕ) * (1 / 2 - s)) * absPow ((n * (m + 1) : ℕ) * (s - 1 / 2)) c = 1 := by
      rw [absPow, cpow_def_of_ne_zero (ofReal_ne_zero.2 c0.ne'), ← ofReal_log c0.le, ← exp_add, ← exp_zero]; congr 1; ring
    have N := mul_inv_cancel₀ (M1.ne s)
    rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Pi.inv_apply, inv_mul_eq_iff_eq_mul₀ (M2.ne _), e, twoRho_shift_invariant J _ (n - 1), mul_div_assoc, mul_assoc (_ ^ twoRhoPairing _), mul_assoc _ (_ / _), Q]
    beta_reduce at N
    rw [← C] at N ⊢
    generalize π.central c⁻¹ ^ (m + 1) * π'.central c⁻¹ ^ (m + 1) = x at N ⊢
    generalize π.central c ^ (m + 1) * π'.central c ^ n = x' at N ⊢
    linear_combination (-P s * F s) * E - P s * F s * ((‖c.val‖ : ℂ) ^ ((n * (m + 1) : ℕ) * (1 / 2 - s)) * absPow ((n * (m + 1) : ℕ) * (s - 1 / 2)) c) * N
  · rintro F ⟨d, hd, a⟩
    obtain ⟨d, hd', rfl⟩ := onto d hd
    rw [ratio_measure L r0]
    exact ⟨d, hd', z1 d hd' F a⟩
  · rintro F ⟨d, hd, a⟩
    obtain ⟨d, hd', rfl⟩ := onto d hd
    rw [ratio_measure L r0]
    exact ⟨d, hd', z2 d hd' F a⟩

end GeneralLinearForms.LocalBijection.CharacterLc
