import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.ChangeOfVariables
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Cells

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)

namespace Monomials
open Localised Stable
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} (L : Place v) {c e : (kv v)ˣ}
theorem zeta_move [AdeleTopologyProperties K] (hC : L.Cells) (hI : St_invariant K) (he : ‖e.val‖ < 1) (t : Fin (m + 1) → (kv v)ˣ) (n : ℕ) (k : ℤ) : ∃ z, ∃ C ≠ (0 : ℂ), ∀ (b s : ℂ),
    zeta L.μ L.ϖ n (fun h => b * (coset e 1).indicator 1 ((dg t)⁻¹ * (h * z))) s = b * C * qs v s ^ k := by
  obtain ⟨r, r0, hr⟩ := zeta_coset L hC he (m + 1)
  choose j hj using fun i => norm_zpow (t i)
  let B : GLv v (m + 1) → ℂ := fun h => (coset e 1).indicator 1 ((dg t)⁻¹ * h)
  have Z := hr n B t (-j) 1 1 (one_mem _) (by simp [hj]) (by simp [B])
  set J := ∑ i, (-j) i
  have q1 (s) : qs v s ≠ 0 := cpow_ne_zero_iff.2 (.inl Cell.q0)
  have C0 : (q v : ℂ) ^ twoRhoPairing (-j) * 1 * r ≠ 0 := by simp [zpow_ne_zero _ Cell.q0, r0.ne']
  have S : SmN v B := ⟨fun y g hy => by
    have U : Uni ((dg t)⁻¹ * y * dg t) := unipotent_diag_conj hy t⁻¹
    refine if_congr ⟨fun ⟨u, hu, k, hk, E⟩ => ⟨_, uni_mul (uni_inv U) hu, k, hk, ?_⟩, fun ⟨u, hu, k, hk, E⟩ => ⟨_, uni_mul U hu, k, hk, ?_⟩⟩ rfl rfl
    all_goals rw [mul_assoc _ u, mul_assoc _ (u * 1), ← E]; group, e, e.ne_zero, fun κ a b g => by simpa only [B, mul_assoc] using Cells.sml 1 κ a b ((dg t)⁻¹ * g)⟩
  let z := dg (fun i => L.ϖ ^ (Pi.single 0 (J - k) : Fin (m + 1) → ℤ) i) * 1
  have hz : ‖z.val.det‖ = q v ^ (k - J) := by rw [norm_det_cell L (one_mem _)]; simp
  refine ⟨z, _, mul_ne_zero C0 (zpow_ne_zero k (q1 (-((n - (m + 1 : ℕ)) / 2)))), fun b s => ?_⟩
  have N : (fun h => (‖power n B s h‖ : ℂ)) = power n B s.re := funext fun h => by
    simp only [power, B, Set.indicator_apply]
    split_ifs
    · simp [Complex.norm_exp, -Nat.cast_add]
    · simp
  have I := hI v L _ _ z (smoothUnipotentInvariant_power n S s) (by
    rw [N]
    by_contra hh
    exact mul_ne_zero C0 (zpow_ne_zero _ (q1 _)) ((Z _).symm.trans (tsum_eq_zero_of_not_summable hh)))
  have E : power n (fun h => b * B (h * z)) s = fun h => b * qs v (s - (n - (m + 1 : ℕ)) / 2) ^ (k - J) * power n B s (h * z) := funext fun h => by
    rw [power, power, Units.val_mul, det_mul, norm_mul, Real.log_mul (x := ‖h.val.det‖) (y := ‖z.val.det‖) (norm_ne_zero_iff.2 (WeightedShifting.det_mx_ne_zero h)) (norm_ne_zero_iff.2 (WeightedShifting.det_mx_ne_zero z)), hz, qs, cpow_def_of_ne_zero Cell.q0,
      ← Complex.exp_int_mul, Real.log_zpow, ← Complex.ofReal_log (zero_lt_one.trans one_lt_q).le, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have split : qs v (s - (n - (m + 1 : ℕ)) / 2) = qs v (-((n - (m + 1 : ℕ)) / 2)) * qs v s := by
    rw [qs, qs, qs, ← cpow_add _ _ Cell.q0]; congr 1; ring
  rw [zeta, E]
  simp only [cell_smul]
  rw [tsum_mul_left, I.tsum_eq, ← zeta, Z, mul_mul_mul_comm b, mul_comm (_ ^ (k - J)), mul_assoc b, mul_assoc b, mul_assoc _ (qs v _ ^ k), ← mul_zpow, ← split, ← zpow_add₀ (q1 _)]
  simp
theorem sup_lower {b : GLv v n} (h : ∀ i j, i < j → b.val i j = 0) : sup 0 b = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun a => h i j (Fin.lt_def.2 (by omega))
variable {L} (hM : L.Mirabolic) (hs : L.Scale c e) {H : GLv v n → ℂ} (hH : IsHowe (L.ψ.mulShift c) e H)
include hM hs hH
theorem pair (le : m + 1 ≤ n) {H' : GLv v (m + 1) → ℂ} (hH' : IsHowe (L.ψ.mulShift (-c).val) e H') (h1 : H 1 = 1) (h1' : H' 1 = 1) (h : GLv v (m + 1)) :
    H (up le h) * H' h * (if m + 1 = n then ballTruncatedRowCharacter L.ψ e (lastRow₄ 1) 0 (lastRow₄ h) else 1) = (coset e 1).indicator 1 h := by
  by_cases hh : h ∈ coset e 1
  · rw [Set.indicator_of_mem hh]
    obtain ⟨u, u1, k, k1, rfl⟩ := hh
    obtain ⟨u', -, b, b1, u2, b2, rfl⟩ := gauss hs.1 k1
    have U := uni_mul u1 u2
    have a1 := hH.right 1 _ (Kl_up le b1)
    have a2 := hH'.right 1 _ b1
    rw [one_mul, sup_lower fun i j a => by
      rw [up_apply]
      split_ifs with a1 a2
      exacts [b2 _ _ a, (a.ne a2).elim, rfl]] at a1
    rw [one_mul, sup_lower b2] at a2
    rw [mul_one, ← mul_assoc, map_mul, hH.left _ _ (uni_up le U).1, hH'.left _ _ U, (uni_up le U).2, lastRow_unipotent_mul₄ U, a1, a2, h1, h1', ballTruncatedRowCharacter, ite_eq_left (norm_lastRow_sub_le_of_mem_Kl b1)]
    simp [← AddChar.map_add_eq_mul]
  · rw [Set.indicator_of_notMem hh]
    by_contra h0
    obtain ⟨⟨a1, a2⟩, a3⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
    split_ifs at a3 with E
    · obtain ⟨k, k1, g, g1, rfl⟩ := exists_row hs.1 h (by_contra fun a => a3 (ite_eq_right a))
      rw [hH'.right _ _ k1] at a2
      refine hh (coset_Kl ((hM _ _ _ _ hs.neg hH').1 g (.inl fun a b ha _ => ?_) (right_ne_zero_of_mul a2)) k1)
      rw [lastRow_succ, lastRow_succ] at g1
      rw [Fin.last_le_iff.1 (show Fin.last m ≤ a from ha), g1]
      exact one_apply
    · exact hh ((hM _ _ _ _ hs hH).2 _ (le.lt_of_ne E) h 0 (by rwa [extendByZero_block le, rows_zero, mul_one])).1
theorem rows_val (le : m ≤ n) (h : GLv v m) (x) : H (up le h * rows le x) = {x | ‖x‖ ≤ ‖e.val‖}.indicator (fun _ => H (up le h)) x := by
  by_cases hx : ‖x‖ ≤ ‖e.val‖
  · rw [Set.indicator_of_mem (by exact hx), hH.right _ _ (rows_Kl le hs.1 hx), sup_lower fun i j a => ?_]
    · simp
    · have := Fin.lt_def.1 a
      simp only [rows, of_apply, block, Units.val_one, one_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
  · rw [Set.indicator_of_notMem (by exact hx)]
    by_contra h0
    refine hx ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_le_pi_norm x i).trans ?_)
    exact ((hM _ _ _ _ hs hH).2 _ (by have := i.2; omega) h x (by rwa [extendByZero_block le])).2
omit hM hs hH
theorem rows_conj (le : m ≤ n) (T : Fin n → (kv v)ˣ) (x) : rows le x * dg T = dg T * rows le fun i => x i ᵥ* (dg fun k => T (k.castLE le) / T ⟨m + i, by omega⟩).val := by
  refine Units.ext (Matrix.ext fun i k => ?_)
  rw [Units.val_mul, Units.val_mul, val_diagonalUnit_eq_diagonal, mul_diagonal, diagonal_mul]
  have e : ∀ y, (rows le y : GLv v n).val i k = block n 1 y i k := fun _ => rfl
  rw [e, e]
  unfold block
  split_ifs with h1 h2 h3 h4
  · simp only [Units.val_one, one_apply, Fin.mk.injEq, Fin.val_inj]
    split_ifs with h <;> simp [*]
  · simp only [val_diagonalUnit_eq_diagonal, vecMul_diagonal, Nat.add_sub_cancel' (not_lt.1 h2), Fin.eta, Fin.castLE_mk, Units.val_div_eq_div_val]
    field_simp
  · simp
  · simp [h4]
  · simp
theorem torus_up (le : m ≤ n) (h : GLv v m) : torus n c * up le ((torus m c)⁻¹ * (h * torus m c)) = up le h * torus n c := by
  refine Units.ext (Matrix.ext fun i k => ?_)
  rw [Units.val_mul, Units.val_mul, torus, torus, diagonal_units_inv₂, val_diagonalUnit_eq_diagonal, mul_diagonal, diagonal_mul, up_apply, up_apply]
  split_ifs with h1 h2
  · rw [Units.val_mul, Units.val_mul, val_diagonalUnit_eq_diagonal, val_diagonalUnit_eq_diagonal, diagonal_mul, mul_diagonal, show n - 1 - i.val = m - 1 - i.val + (n - m) by omega, show n - 1 - k.val = m - 1 - k.val + (n - m) by omega]
    simp [pow_add]; field_simp
  · simp [h2]
  · simp
variable (L) in
theorem core [AdeleTopologyProperties K] (h1 : St_cells K) (hI : St_invariant K) (h2 : St_howe K) (h3 : St_mirabolic K) (le : m + 1 ≤ n) {W : GLv v n → ℂ} {W' : GLv v (m + 1) → ℂ} (k : ℤ)
    (hW : IsWhittaker L.ψ W) (hW' : IsWhittaker L.ψ⁻¹ W') (W0 : W ≠ 0) (W0' : W' ≠ 0) : ∃ d ∈ rankinSelbergData (translates W) (translates W'), (∀ s, zeta L.μ L.ϖ n (d.left le) s = qs v s ^ k) ∧
      ∃ U ∈ translates W, ∀ s, zeta L.μ L.ϖ n (fun h => rowIntegral L.μ U h * d.W' h * if m + 1 = n then d.Φ (lastRow₄ h) else 1) s = qs v s ^ k := by
  obtain ⟨_, ⟨ρ, rfl⟩, one⟩ := exists_one W0
  obtain ⟨_, ⟨ρ', rfl⟩, one'⟩ := exists_one W0'
  obtain ⟨l, t, t0, sm⟩ := hW.act ρ
  obtain ⟨l', t', t0', sm'⟩ := hW'.act ρ'
  obtain ⟨ε, ε0, hε⟩ := h2 v L n t t0
  obtain ⟨ε', ε0', hε'⟩ := h2 v L.inv (m + 1) t' t0'
  obtain ⟨c, e, hs, he⟩ := L.exists_scale (lt_min ε0 ε0')
  obtain ⟨ν, hν⟩ := hε c e hs (he.trans (min_le_left _ _))
  obtain ⟨ν', hν'⟩ := hε' c e hs (he.trans (min_le_right _ _))
  obtain ⟨v1, hH⟩ := hν _ l sm
  obtain ⟨v1', hH'⟩ := hν' _ l' sm'
  rw [show L.inv.ψ.mulShift c = L.ψ.mulShift (-c).val from AddChar.ext _ _ fun x => by
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply, Units.val_neg, neg_mul]; rfl] at hH'
  have m1 := act_mem_translates (W := W) ⟨ρ, rfl⟩ ν
  have m2 := act_mem_translates (W := W') ⟨ρ', rfl⟩ ν'
  have P := pair (h3 v L) hs hH le hH' (by simpa using v1.trans one) (by simpa using v1'.trans one')
  have Q := rows_val (h3 v L) hs hH le
  generalize act ν (act ρ W) = U at m1 P Q
  generalize act ν' (act ρ' W') = U' at m2 P
  obtain ⟨z, C, C0, Z⟩ := zeta_move L (h1 v L) hI hs.1 (fun i : Fin (m + 1) => c ^ (m + 1 - 1 - i.val)) n k
  obtain ⟨y, rfl⟩ : ∃ y, z = y * torus (m + 1) c := ⟨_, (inv_mul_cancel_right _ _).symm⟩
  let T : (Fin (m + 1) → kv v) ≃ₜ (Fin (m + 1) → kv v) :=
    { toFun x := x ᵥ* (y * torus (m + 1) c).val
      invFun x := x ᵥ* (y * torus (m + 1) c)⁻¹.val
      left_inv x := by simp only [vecMul_vecMul, Units.mul_inv, vecMul_one]
      right_inv x := by simp only [vecMul_vecMul, Units.inv_mul, vecMul_one]
      continuous_toFun := Continuous.matrix_vecMul continuous_id continuous_const
      continuous_invFun := Continuous.matrix_vecMul continuous_id continuous_const }
  have w := isLocallyConstant_hasCompactSupport_wave L e (lastRow₄ (1 : GLv v (m + 1))) 0
  let d : Datum v n (m + 1) := ⟨fun g => C⁻¹ * U (g * up le y), fun h => 1 * U' (h * y), ballTruncatedRowCharacter L.ψ e (lastRow₄ 1) 0 ∘ T⟩
  have D (s) : zeta L.μ L.ϖ n (d.left le) s = qs v s ^ k := by
    rw [← one_mul (qs v s ^ k), ← inv_mul_cancel₀ C0, ← Z]
    congr 1
    ext h
    rw [← P, ← torus, ← mul_assoc h, torus_up, mul_inv_cancel_right, mul_inv_cancel_left, mul_inv_cancel_right, torus, diagonal_units_inv₂, lastRow_diagonalUnit_mul, mul_assoc h, lastRow_mul₂]
    simp [Datum.left, d, T, mul_assoc, torus]
  let g : Fin (n - (m + 1) - 1) → GLv v (m + 1) := fun i => y * dg fun k => c ^ (n - 1 - k.val) / c ^ (n - 1 - (m + 1 + i.val))
  set V : ℝ := (∏ i, ‖(g i).val.det‖⁻¹) * (‖e.val‖ / √‖L.δ.val‖) ^ ((n - (m + 1) - 1) * (m + 1)) with hV
  have V0 : (V : ℂ) ≠ 0 := by
    have := norm_pos_iff.2 e.ne_zero
    have := norm_pos_iff.2 L.δ.ne_zero
    exact ofReal_ne_zero.2 (mul_pos (Finset.prod_pos fun i _ => inv_pos.2 (norm_pos_iff.2 (WeightedShifting.det_mx_ne_zero (g i)))) (by positivity)).ne'
  refine ⟨d, ⟨right_mem_translates m1 _ _, right_mem_translates m2 _ _, w.1.comp_continuous T.continuous, w.2.comp_homeomorph T⟩, D, _,
    right_mem_translates m1 (C⁻¹ * (V : ℂ)⁻¹) (up le y), fun s => ?_⟩
  rw [← D]
  congr 1
  ext h
  have E (x) : U (up le h * rows le x * up le y) = {x | ‖x‖ ≤ ‖e.val‖}.indicator (fun _ => U (up le h * up le y)) fun i => x i ᵥ* (g i).val := by
    have := Q ((torus (m + 1) c)⁻¹ * (h * y * torus (m + 1) c)) fun i => x i ᵥ* (g i).val
    simp only [← mul_assoc (torus n c), torus_up, mul_inv_cancel_right] at this
    rw [← map_mul, ← this, mul_assoc, rows_up, ← mul_assoc, ← map_mul, mul_assoc, mul_assoc, ← mul_assoc (torus n c), eq_mul_inv_of_mul_eq (rows_conj le (fun i => c ^ (n - 1 - i.val)) _)]
    simp only [g, Units.val_mul, ← vecMul_vecMul]
    rfl
  rw [rowIntegral_eq _ le]
  simp only [E]
  rw [integral_const_mul, integral_rows, integral_indicator_const _ (isClosed_le continuous_norm continuous_const).measurableSet, volume_ball, real_smul, ← mul_assoc (ofReal _),
    ← ofReal_mul, ← hV, mul_assoc C⁻¹, inv_mul_cancel_left₀ V0]
  rfl
end Monomials

theorem s_monomials (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h1 : St_cells K) (h23 : St_invariant K) (h2 : St_howe K) (h3 : St_mirabolic K) : St_monomials K := by
  intro v L n m le W W' k m0 hW hW' W0 W0'
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨(Monomials.core L h1 h23 h2 h3 le k hW hW' W0 W0').imp fun d h => ⟨h.1, h.2.1⟩, ?_⟩
  have ne {n} (le : m + 1 ≤ n) {W : GLv v n → ℂ} (h : W ≠ 0) : sharp (m + 1) W ≠ 0 := fun E => h (by
    rw [← sharp_sharp le W, E]; exact funext fun g => sharp_eq le _ g)
  obtain ⟨d, ⟨-, d2, d3, d4⟩, -, U, u1, Z⟩ := Monomials.core L.inv h1 h23 h2 h3 le k (hW.sharp le) (hW'.sharp le_rfl) (ne le W0) (ne le_rfl W0')
  refine ⟨⟨sharp (m + 1) U, sharp (m + 1) d.W', hat L.μ L.ψ⁻¹ d.Φ⟩, ⟨sharp_sharp le W ▸ sharp_mem_translates le u1, sharp_sharp le_rfl W' ▸ sharp_mem_translates le_rfl d2,
    (test_hat L.inv d3 d4).1, (test_hat L.inv d3 d4).2.1⟩, fun s => ?_⟩
  rw [← Z]
  congr 1
  ext h
  simp only [Datum.right, sharp_sharp le, sharp_sharp le_rfl, (test_hat L d3 d4).2.2]
  rfl

end GeneralLinearForms.Pairs
