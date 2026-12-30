import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
variable {g g' : M2 ℤ} {τ : Pt}

theorem det2 {S : Type} [CommRing S] (a : M2 S) : a.det = a 0 0 * a 1 1 - a 0 1 * a 1 0 := det_fin_two a
theorem mul2 {S : Type} [CommRing S] (a b : M2 S) (i j) : (a * b) i j = a i 0 * b 0 j + a i 1 * b 1 j := Fin.sum_univ_two fun k => a i k * b k j
theorem per0 (y j) : Φ₃.per y 0 j = (2 * Real.pi * I)⁻¹ * thP (y 0) j := rfl
theorem per1 (y j) : Φ₃.per y 1 j = (2 * Real.pi * I)⁻¹ * thE (y 0) j := rfl
theorem per_det (h : τ ∈ Φ₃.T) : (Φ₃.per τ).det = -(2 * Real.pi * I)⁻¹ := by
  have l := (th_sig (τ := τ 0) h).leg
  have := two_pi_I_ne_zero
  rw [det2, per0, per0, per1, per1]
  generalize 2 * Real.pi * I = x at *
  field_simp; linear_combination -l
theorem isUnit_det_periodMatrix (h : τ ∈ Φ₃.T) : IsUnit (Φ₃.per τ).det := by rw [per_det h]; simpa using two_pi_I_ne_zero
theorem am_mul (h : τ ∈ Φ₃.T) : PeriodChangeMatrix g τ * Φ₃.per τ = Φ₃.per (moebiusAction₄ g τ) * g.map (↑) := nonsing_inv_mul_cancel_right _ _ (isUnit_det_periodMatrix h)
theorem moebius_denominator_ne_zero (d : 0 < g.det) (h : τ ∈ Φ₃.T) : (g 1 1 - τ 0 * g 1 0 : ℂ) ≠ 0 := fun e => by
  have h : 0 < (τ 0).im := h
  have a : g 1 0 = 0 := by simpa [h.ne'] using congrArg im e
  have b : g 1 1 = 0 := by simpa [a] using e
  simp [det2, a, b] at d
theorem mob_mem (d : 0 < g.det) (h : τ ∈ Φ₃.T) : moebiusAction₄ g τ ∈ Φ₃.T := by
  have n := normSq_pos.2 (moebius_denominator_ne_zero d h)
  have h : 0 < (τ 0).im := h
  have d' : (0 : ℝ) < g 0 0 * g 1 1 - g 0 1 * g 1 0 := by rw [det2] at d; exact_mod_cast d
  show 0 < (_ / _ : ℂ).im
  rw [div_im, ← sub_div]
  refine div_pos ?_ n
  simp; nlinarith [mul_pos h d']
theorem am_row (h : τ ∈ Φ₃.T) (a) : PeriodChangeMatrix g τ 0 0 * thP (τ 0) a + PeriodChangeMatrix g τ 0 1 * thE (τ 0) a = g 0 a * thP (moebiusAction₄ g τ 0) 0 + g 1 a * thP (moebiusAction₄ g τ 0) 1 ∧
    PeriodChangeMatrix g τ 1 0 * thP (τ 0) a + PeriodChangeMatrix g τ 1 1 * thE (τ 0) a = g 0 a * thE (moebiusAction₄ g τ 0) 0 + g 1 a * thE (moebiusAction₄ g τ 0) 1 := by
  have p := congrFun₂ (am_mul (g := g) h) 0 a
  have q := congrFun₂ (am_mul (g := g) h) 1 a
  simp only [mul2, per0, per1, map_apply] at p q
  have := inv_ne_zero two_pi_I_ne_zero
  exact ⟨mul_left_cancel₀ this (by linear_combination p), mul_left_cancel₀ this (by linear_combination q)⟩
theorem automorphy_zero_one_eq_zero (d : 0 < g.det) (h : τ ∈ Φ₃.T) : PeriodChangeMatrix g τ 0 1 = 0 := by
  have a := (am_row (g := g) h 0).1
  have b := (am_row (g := g) h 1).1
  have l := (th_sig (τ := τ 0) h).leg
  have m : moebiusAction₄ g τ 0 * (g 1 1 - τ 0 * g 1 0) = τ 0 * g 0 0 - g 0 1 := div_mul_cancel₀ _ (moebius_denominator_ne_zero d h)
  simp only [thP, cons_val] at a b l
  refine mul_left_cancel₀ two_pi_I_ne_zero ?_
  linear_combination thW (τ 0) * (τ 0 * a - b) - PeriodChangeMatrix g τ 0 1 * l - thW (τ 0) * thW (moebiusAction₄ g τ 0) * m
theorem am_det (d : 0 < g.det) (h : τ ∈ Φ₃.T) : PeriodChangeMatrix g τ 0 0 * PeriodChangeMatrix g τ 1 1 = g.det := by
  have := congrArg det (am_mul (g := g) h)
  rw [det_mul, det_mul, per_det h, per_det (mob_mem d h), mul_comm, det2 (PeriodChangeMatrix g τ), automorphy_zero_one_eq_zero d h, zero_mul, sub_zero] at this
  rw [mul_left_cancel₀ (neg_ne_zero.2 (inv_ne_zero two_pi_I_ne_zero)) this, Int.cast_det]
theorem moebius_action_mul (d : 0 < g.det) (d' : 0 < g'.det) (h : τ ∈ Φ₃.T) : moebiusAction₄ (g' * g) τ = moebiusAction₄ g' (moebiusAction₄ g τ) := funext fun _ => by
  have a := moebius_denominator_ne_zero d h
  have b := moebius_denominator_ne_zero d' (mob_mem d h)
  have c := moebius_denominator_ne_zero (g := g' * g) (by rw [det_mul]; positivity) h
  have m : moebiusAction₄ g τ 0 * (g 1 1 - τ 0 * g 1 0) = τ 0 * g 0 0 - g 0 1 := div_mul_cancel₀ _ a
  refine (div_eq_div_iff c b).2 ?_
  simp only [mul2]; push_cast
  linear_combination -((g' 0 0 : ℂ) * g' 1 1 - g' 0 1 * g' 1 0) * m
theorem intCast_tensorPower {k} (c : TensorCoordinates₂ 1 k ℤ) : (fun s => ((tp g c s : ℤ) : ℂ)) = slotwiseTensorAction (fun _ => g.map (↑)) fun s => (c s : ℂ) := by
  funext s; simp [tp, slotwiseTensorAction]
theorem moebius_rotation_basePoint {a b : ℤ} (n : a ^ 2 + b ^ 2 ≠ 0) : moebiusAction₄ !![a, -b; b, a] z₀ = z₀ ∧ PeriodChangeMatrix !![a, -b; b, a] z₀ = !![a + b * I, 0; 0, a - b * I] := by
  have h : z₀ ∈ Φ₃.T := show 0 < I.im by simp
  have e : moebiusAction₄ !![a, -b; b, a] z₀ = z₀ := funext fun _ => by
    refine (div_eq_iff (moebius_denominator_ne_zero (g := !![a, -b; b, a]) (by rw [det2]; simp; have := n.symm.lt_of_le (by positivity); nlinarith) h)).2 ?_
    simp [z₀]; linear_combination b * I_sq
  refine ⟨e, ?_⟩
  rw [PeriodChangeMatrix, e, ← mul_nonsing_inv_cancel_right _ (!![a + b * I, 0; 0, a - b * I] : M2 ℂ) (isUnit_det_periodMatrix h)]
  congr 1
  have p : thP I 1 = I * thP I 0 := mul_comm _ _
  have q : thE I 1 = -I * thE I 0 := by simp [thE, th_I.2]; ring
  ext i j
  rw [mul2, mul2]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, per0, per1, z₀, p, q] <;> generalize (2 * Real.pi * I)⁻¹ = x <;> simp <;>
    have := I_sq <;> grind

theorem permutes_half_periods_iff_mod_two (g : M2 ℤ) (π) : Prm g π ↔ ∀ i, !![(g 0 0 : ZMod 2), g 0 1; g 1 0, g 1 1] *ᵥ hv i = hv (π i) := by
  rw [show (!![(g 0 0 : ZMod 2), g 0 1; g 1 0, g 1 1] : M2 (ZMod 2)) = g.map (↑) from (eta_fin_two (g.map ((↑) : ℤ → ZMod 2))).symm]; rfl
theorem exists_permutation_of_odd_det (o : Odd g.det) : ∃ π, π 0 = 0 ∧ Prm g π := by
  have k : ∀ a b c d : ZMod 2, a * d - b * c = 1 → ∃ π ∈ [1, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3, Equiv.swap 1 2 * Equiv.swap 1 3,
      Equiv.swap 1 3 * Equiv.swap (1 : Fin 4) 2], π 0 = 0 ∧ ∀ i, !![a, b; c, d] *ᵥ hv i = hv (π i) := by decide
  obtain ⟨π, -, p, q⟩ := k (g 0 0) (g 0 1) (g 1 0) (g 1 1) (by
    have := (ZMod.intCast_eq_one_iff_odd).2 o
    rw [det2] at this; exact_mod_cast this)
  exact ⟨π, p, (permutes_half_periods_iff_mod_two _ _).2 q⟩
theorem Prm.mul {π π'} (a : Prm g π) (b : Prm g' π') : Prm (g' * g) (π' * π) := fun i => by
  rw [show (g' * g).map ((↑) : ℤ → ZMod 2) = g'.map (↑) * g.map (↑) from Matrix.map_mul (f := Int.castRingHom _), ← mulVec_mulVec, a, b]; rfl
theorem exists_det_one_of_permutation (π : Equiv.Perm (Fin 4)) (p : π 0 = 0) : ∃ g : M2 ℤ, g.det = 1 ∧ Prm g π := by
  have k : ∀ x y z : Fin 4, [0, x, y, z].Nodup → ∃ q ∈ [((1, 0, 0, 1) : ℤ × ℤ × ℤ × ℤ), (0, -1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1), (0, -1, 1, 1), (1, -1, 1, 0)],
      q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1 ∧ ∀ i, !![(q.1 : ZMod 2), q.2.1; q.2.2.1, q.2.2.2] *ᵥ hv i = hv (![0, x, y, z] i) := by decide
  obtain ⟨q, -, a, b⟩ := k (π 1) (π 2) (π 3) (by simpa only [List.map, p] using (show [(0 : Fin 4), 1, 2, 3].Nodup by decide).map π.injective)
  refine ⟨!![q.1, q.2.1; q.2.2.1, q.2.2.2], (det2 _).trans a, (permutes_half_periods_iff_mod_two _ _).2 fun i => (b i).trans (congrArg hv ?_)⟩
  fin_cases i <;> simp [p]
theorem mv2 (g : M2 ℤ) (m : Fin 2 → ℤ) (a) : (g *ᵥ m) a = g a 0 * m 0 + g a 1 * m 1 := Fin.sum_univ_two fun k => g a k * m k
theorem ker_ex {N : ℕ} (p : N.Prime) (d : g.det = N) : ∃ m, Prim N m ∧ Ker N g m := by
  have e := (det2 g).symm.trans d
  by_cases c : Prim N ![g 1 1, -g 1 0]
  · exact ⟨_, c, d, Fin.forall_fin_two.2 ⟨⟨1, by rw [mv2]; simp; linarith⟩, ⟨0, by rw [mv2]; simp; ring⟩⟩⟩
  by_cases c' : Prim N ![-g 0 1, g 0 0]
  · exact ⟨_, c', d, Fin.forall_fin_two.2 ⟨⟨0, by rw [mv2]; simp; ring⟩, ⟨1, by rw [mv2]; simp; linarith⟩⟩⟩
  simp only [Prim, not_not, Fin.forall_fin_two, cons_val, dvd_neg] at c c'
  have : (N : ℤ) * N ∣ N * 1 := (dvd_sub (mul_dvd_mul c'.2 c.1) (mul_dvd_mul c'.1 c.2)).trans (by rw [e, mul_one])
  have := (mul_dvd_mul_iff_left (by exact_mod_cast p.ne_zero)).1 this
  exact absurd (by exact_mod_cast this) p.not_dvd_one
theorem ker_13 {N : ℕ} (n : N ∈ [1, 3]) (m) : ∃ g, Ker N g m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at n
  rcases n with rfl | rfl
  · exact ⟨1, by simp, by simp⟩
  by_cases c : 3 ∣ m 1
  · exact ⟨!![3, 0; 0, 1], by rw [det2]; simp, Fin.forall_fin_two.2 ⟨by rw [mv2]; simp, by rw [mv2]; simpa using c⟩⟩
  obtain ⟨x, hx⟩ : ∃ x, 3 ∣ m 0 + x * m 1 := by
    have : 3 ∣ m 0 + 0 * m 1 ∨ 3 ∣ m 0 + 1 * m 1 ∨ 3 ∣ m 0 + 2 * m 1 := by
      have a : m 0 % 3 = 0 ∨ m 0 % 3 = 1 ∨ m 0 % 3 = 2 := by omega
      have b : m 1 % 3 = 1 ∨ m 1 % 3 = 2 := by omega
      rcases a with a | a | a <;> rcases b with b | b <;> omega
    rcases this with h | h | h <;> exact ⟨_, h⟩
  exact ⟨!![1, x; 0, 3], by rw [det2]; simp, Fin.forall_fin_two.2 ⟨by rw [mv2]; simpa using hx, by rw [mv2]; simp⟩⟩

theorem legendre_moebius : LegendreMoebiusStatement := by
  refine ⟨fun τ => funext fun i => by simp [moebiusAction₄, Subsingleton.elim i 0], fun a b => moebius_rotation_basePoint, fun g d τ h => ⟨mob_mem d h, ?_, funext fun _ => ?_, automorphy_zero_one_eq_zero d h, am_det d h,
    fun k c => funext fun s => ?_, fun g' d' => ⟨moebius_action_mul d d' h, ?_⟩⟩, fun g => exists_permutation_of_odd_det, fun N g => ker_ex, fun N n m π p => ?_⟩
  · have a : AnalyticAt ℂ (fun y : Pt => y 0) τ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt τ
    exact analyticAt_pi_iff.2 fun _ => ((a.mul analyticAt_const).sub analyticAt_const).div (analyticAt_const.sub (a.mul analyticAt_const)) (moebius_denominator_ne_zero d h)
  · rw [moebiusAction₄, moebiusAction₄, ← neg_div_neg_eq]; simp only [neg_apply]; push_cast; congr 1 <;> ring
  · simp only [deRhamFormOfTensor]
    rw [intCast_tensorPower, ← tensorPower_mul₃, ← am_mul h, tensorPower_mul₃]
    generalize slotwiseTensorAction (fun _ => Φ₃.per τ) (fun s => (c s : ℂ)) = v
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  · rw [PeriodChangeMatrix, moebius_action_mul d d' h, show (g' * g).map ((↑) : ℤ → ℂ) = g'.map (↑) * g.map (↑) from Matrix.map_mul (f := Int.castRingHom _), ← Matrix.mul_assoc,
      ← am_mul (mob_mem d h), PeriodChangeMatrix, PeriodChangeMatrix]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, a, b⟩ := ker_13 n m
    obtain ⟨π', p', q⟩ := exists_permutation_of_odd_det (g := g) (by
      rw [a, Int.odd_coe_nat]; exact (show ∀ N ∈ [1, 3], Odd N by decide) N n)
    obtain ⟨u, du, r⟩ := exists_det_one_of_permutation (π * π'⁻¹) (by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2 p'.symm, p])
    refine ⟨u * g, ⟨by rw [det_mul, du, a, one_mul], fun i => ?_⟩, by simpa using q.mul r⟩
    rw [← mulVec_mulVec, mv2 u]
    exact dvd_add ((b 0).mul_left _) ((b 1).mul_left _)

end MumfordTateTateForms.LG.Sd
