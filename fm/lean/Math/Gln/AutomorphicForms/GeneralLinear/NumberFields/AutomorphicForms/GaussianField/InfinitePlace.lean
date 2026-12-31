import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Doubling
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.ProductBounds

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.ConverseTheoremPreliminaries (tR)
open scoped ComplexOrder

theorem no_quarter {Φ : Sys ℚ → Multiset CharacterEntry} (F : ArchimedeanParameterRules Φ) (mv : St_moves) (gr : St_growth) (fam : ∃ᶠ M in atTop, ∃ P₀ σ, Family M P₀ σ) (fe : St_fejer) (li : St_lines)
    (γ : Sys ℚ) (h : IsWeaklyAutomorphic γ) (x : CharacterEntry) (hx : x ∈ Φ γ) : x.2.re ≠ 1 / 4 := fun x4 => by
  obtain ⟨D, hD⟩ : ∃ D, D = IR GaussianRationalField (tn γ (cj γ)) := ⟨_, rfl⟩
  have wD : IsWeaklyAutomorphic D := hD ▸ mv.ir.down _ (mv.ir.up _ (weaklyAutomorphic_tensorSystem mv.2.2 h (weaklyAutomorphic_conj h)))
  obtain ⟨N, hN⟩ := (was ℚ).tm D wD
  obtain ⟨P₁, bD⟩ := big_zero wD (hN.mono fun _ => And.left)
  obtain ⟨C₀, fe⟩ := fe
  obtain ⟨M, ⟨P₀, σ, Y⟩, MN, MC⟩ := (fam.and_eventually ((eventually_ge_atTop N).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (80 * |C₀| * (N + 1) + 2)))).exists
  obtain ⟨P₂, gr⟩ := gr ℚ
  obtain ⟨P, s0, s1, s2⟩ : ∃ P, P₀ ⊆ P ∧ P₁ ⊆ P ∧ P₂ ⊆ P := ⟨P₀ ∪ P₁ ∪ P₂, fun v h => by simp [h], fun v h => by simp [h], fun v h => by simp [h]⟩
  obtain ⟨c, G⟩ := gr P s2
  replace bD := bD.mono s1
  have fl := fun a => bD.flat.tn ((Y.flat a).mono s0 le_rfl)
  have rk := fun a ha => (Y.cusp a ha).1.mono s0
  choose! B hB using Y.size P s0
  obtain ⟨C₁, hC⟩ := s_cond ℚ P c G (M + 2) 2 (2 ^ (M + 2)) 0 B 2 one_lt_two
  have a1 : ∀ a : ℤ, a ≠ 0 → (1 : ℝ) ≤ (a : ℝ) ^ 2 := fun a ha => by exact_mod_cast (one_le_sq_iff_one_le_abs a).2 (Int.one_le_abs ha)
  have cb : ∀ a ≠ 0, ∀ y, c (σ a) y ≤ |C₁| * ((a : ℝ) ^ 2) ^ 2 * (1 + |y|) ^ ((M + 2) * 2) := fun a ha y => by
    obtain ⟨Λ, hΛ, -⟩ := hB 2 le_rfl a ha
    have := hC (σ a) 1 (fun _ => σ a) (fun _ => M + 2) Λ (fun y => (a : ℝ) ^ 2 * (1 + |y|) ^ (M + 2)) ⟨fun _ => rk a ha, by simp⟩ (by simp) (by simp) hΛ
      (fun y => ⟨one_le_mul_of_one_le_of_one_le (a1 a ha) (one_le_pow₀ (by simp)), fun y' e => by
        rw [mul_left_comm, ← mul_pow]
        gcongr
        linarith [abs_sub_abs_le_abs_sub y' y, abs_nonneg y]⟩) (fun j j2 _ y => by
        obtain ⟨Λ', h', b⟩ := hB j j2 a ha
        obtain rfl := hΛ.uniq h'
        simpa using b y) y
    rw [Fin.prod_univ_one, Real.rpow_two, mul_pow, ← pow_mul (1 + |y|), ← mul_assoc] at this
    exact this.trans (by gcongr; exact le_abs_self _)
  obtain ⟨b, b0, hK⟩ := G.left (M := M + 2) bD (by omega)
  obtain ⟨K, K0, hK⟩ := hK (b + 3)
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = ⌈N * (b + 3) + b⌉₊ := ⟨_, rfl⟩
  obtain ⟨C', li⟩ := li P (N * (M + 2)) ((M + 2) * 2 * e) (K * |C₁| ^ e) (b + 3) (by linarith)
  obtain ⟨E, C, pos, hE⟩ := fe P (N * (M + 2))
  obtain ⟨J, J1, hJ⟩ := ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (C + |C₀| * (|C'| + 1) + M / 2))).exists
  have off : ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ 3 ^ J → E J (tn D (σ a)) ≤ |C₀| * (|C'| + 1) + M / 2 - J := fun a ha aJ => by
    obtain ⟨Λ, hΛ, bd⟩ := hK _ (rk a ha)
    have wσ := (rk a ha).cuspCondition₂.wa
    have A1 : (1 : ℝ) ≤ ((a : ℝ) ^ 2) ^ 2 := one_le_pow₀ (a1 a ha)
    refine ((hE J J1 _ (fl a)).2 Λ M (|C'| + 1 + 40 * (N + 1) * J) hΛ (fun s hs => ?_) ?_ (by positivity) fun s hs => ?_).trans ?_
    · obtain ⟨S, H, U, m, nz⟩ := riemannHypothesisIsobaric_holds _ (weaklyAutomorphic_tensorSystem mv.2.2 wD wσ)
      exact (ordersIndependentOmittedPlaces_holds ℚ _ _ _ _ _ _ _ _ (hΛ.mer (fl a)) m .rfl s (by linarith)).2 rfl (nz s hs)
    · have := F.forced (weaklyAutomorphic_tensorSystem mv.2.2 wσ h) h hx x4.ge (hΛ.mer (fl a)) ((ev_notMem P).mono fun p hp => by
        rw [hD, IR, ← prj ((rk a ha).card p hp).2, ← baseChange_tensorSystem, tensorSystem_comm _ (σ a)]
        exact congrArg (IR GaussianRationalField · p) (funext fun v => (tensor_assoc₃ ..).symm))
      rw [x4, show ((2 * (1 / 4) : ℝ) : ℂ) = 1 / 2 by push_cast; ring, F.count mv wσ h (by linarith) (by linarith)] at this
      refine le_trans (Nat.cast_le.2 (le_trans ?_ (le_count 0 hx (zero_add x)))) this
      obtain ⟨-, L, l, hL⟩ := Y.cusp a ha
      refine (hL (Rat.castHom ℂ)).trans_eq ?_
      rw [(exact_transfers_aux_one ℚ).1 _ _ _ _ l (F.inf _ wσ) .rfl, Multiset.count_map, Multiset.count_eq_card_filter_eq]
      refine congrArg _ (Multiset.filter_congr fun y hy => ⟨fun e => ?_, fun e => by simp [← e, rA_complex_eq]⟩)
      have l := abs_lt.1 ((F.ht _ wσ).2 y hy)
      have r := congrArg re e
      simp only [rA_complex_eq, zero_re, add_re, div_ofNat_re, intCast_re] at r
      have u : y.1 < 1 := by exact_mod_cast (show (y.1 : ℝ) < 1 by linarith)
      have l : -1 < y.1 := by exact_mod_cast (show (-1 : ℝ) < y.1 by linarith)
      have z : y.1 = 0 := by omega
      exact Prod.ext z.symm (by simpa [rA_complex_eq, z] using e)
    · refine (li ((((a : ℝ) ^ 2) ^ 2) ^ e) (one_le_pow₀ A1) _ Λ (fl a) hΛ (fun x y hx => (bd x y hx).trans ?_) s hs).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      · rw [pow_mul (1 + |y|), mul_assoc, mul_assoc K, ← mul_pow, ← mul_pow, ← mul_assoc |C₁|]
        refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (z := e) (G.one _ _) (le_trans (by gcongr) (he ▸ Nat.le_ceil _))).trans ?_) K0
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (zero_le_one.trans (G.one _ _)) (cb a ha y) _
      · rw [Real.exp_add]
        refine mul_le_mul (by linarith [le_abs_self C', Real.add_one_le_exp (|C'| + 1)]) ?_ (by positivity) (by positivity)
        have e1 : (e : ℝ) * (5 / (b + 3 + 3)) ≤ 5 * (N + 1) := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity), he]
          nlinarith [Nat.ceil_lt_add_one (show 0 ≤ N * (b + 3) + b by positivity), N.cast_nonneg (α := ℝ)]
        have e2 : ((a : ℝ) ^ 2) ^ 2 ≤ Real.exp (8 * J) := by
          rw [← sq_abs (a : ℝ), ← pow_mul, show (8 * J : ℝ) = (2 * 2 : ℕ) * (J * 2) by push_cast; ring, Real.exp_nat_mul, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (abs_nonneg _) (aJ.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 2]) _)) _
        rw [← Real.rpow_natCast_mul (by positivity)]
        refine (Real.rpow_le_rpow_of_exponent_le A1 e1).trans ((Real.rpow_le_rpow (by positivity) e2 (by positivity)).trans_eq ?_)
        rw [← Real.exp_mul]; congr 1; ring
    · have := mul_le_mul_of_nonneg_right (le_abs_self C₀) (show 0 ≤ |C'| + 1 + 40 * (N + 1) * J by positivity)
      have := mul_le_mul_of_nonneg_right MC (J.cast_nonneg (α := ℝ))
      linarith
  have := pos J _ (Finset.range (3 ^ J + 1) ×ˢ Finset.range (3 ^ J + 1)) (fun p => tn D (σ (p.1 - p.2))) (fun p _ => fl _) fun v hv j => by
    simp only [tn, powerSum_tensor₆, ← Finset.mul_sum]
    rw [Finset.sum_product' (f := fun a a' : ℕ => FunctorialLifts₂.ps j (σ (a - a') v))]
    refine mul_nonneg ?_ (Y.pos _ j v fun c => hv (s0 c))
    obtain ⟨m, -, -, e⟩ := mv.ir.pow v j
    have : FunctorialLifts₂.ps j (cj γ v) = conj (FunctorialLifts₂.ps j (γ v)) := by simp [FunctorialLifts₂.ps, cj, map_multiset_sum]
    rw [hD, e, tn, powerSum_tensor₆, this]
    exact mul_nonneg m.cast_nonneg (mul_star_self_nonneg _)
  rw [Finset.sum_product' (f := fun a a' : ℕ => E J (tn D (σ (a - a'))))] at this
  refine this.not_gt (Finset.sum_neg (fun a ha => ?_) (by simp))
  rw [← Finset.add_sum_erase _ _ ha]
  have := Finset.sum_le_card_nsmul ((Finset.range (3 ^ J + 1)).erase a) _ _ fun a' h => off (a - a') (by have := Finset.ne_of_mem_erase h; omega) (by
    have u : a ≤ 3 ^ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have v : a' ≤ 3 ^ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_of_mem_erase h))
    have u : (a : ℝ) ≤ 3 ^ J := by exact_mod_cast u
    have v : (a' : ℝ) ≤ 3 ^ J := by exact_mod_cast v
    push_cast
    exact abs_le.2 ⟨by linarith [a.cast_nonneg (α := ℝ)], by linarith [a'.cast_nonneg (α := ℝ)]⟩)
  rw [Finset.card_erase_of_mem ha, Finset.card_range, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have p : (0 : ℝ) < 3 ^ J := by positivity
  nlinarith [(hE J J1 _ (fl (a - a))).1]

theorem inf_of (gr : St_growth) (fam : St_family) (fe : St_fejer) (li : St_lines) : St_inf := fun aut mv =>
  let ⟨_, F⟩ := s_phi s_euler mv
  F.infinityType_rat_gaussian mv (no_quarter F mv gr (fam s_euler s_unr local_factors_product_induction aut) fe li)

end GeneralLinearForms.NoTransfers
