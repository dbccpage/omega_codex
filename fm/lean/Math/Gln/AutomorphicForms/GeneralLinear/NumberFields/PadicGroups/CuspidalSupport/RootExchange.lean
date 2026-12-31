import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.CompactWhittakerSpace

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.SymmetricFunctions (Uni sup dg)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs

namespace RootExchange

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m i j l : ℕ} {t : kv v} (L : Place v) {W : GLv v n → ℂ}

theorem near_eq (h : m + j = i) (W : GLv v n → ℂ) (a : GLv v m) : near L m i W a = absDet a (-((n : ℝ) - m) / 2) * ∫ x, W (spot n 0 a * put n m 0 x) ∂muM L.μ j m := by
  obtain rfl : j = i - m := by omega
  rfl
theorem far_eq (h : i + 1 + l = n) (W : GLv v n → ℂ) (a : GLv v m) :
    far L m i W a = absDet a (((n : ℝ) - m) / 2 - 1) * ∫ y, W (signedCycle n ^ m * spot n 0 a * put n 0 (i + 1) y) ∂muM L.μ m l := by
  obtain rfl : l = n - 1 - i := by omega
  rfl

theorem rows_bound (h : m + j < n) (ht : t ≠ 0) : ∃ r : ℝ, ∀ (W : GLv v n → ℂ) (a : GLv v m) (x : Fin j → Fin m → kv v), Left L.ψ W → IsCongruenceRightInvariant v t W → W (spot n 0 a * put n m 0 x) ≠ 0 → ‖x‖ ≤ r := by
  have le : m ≤ n := by omega
  refine (Series.support L le ht).imp fun r H W a x h1 h2 h0 => le_trans ?_ (H W a (fun c => if e : c.val < j then x ⟨c, e⟩ else 0) h1 h2 ?_)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => le_of_eq_of_le (by simp) (norm_le_pi_norm _ ⟨c, by omega⟩)
  · convert h0 using 3
    · exact (spot_zero le a).symm
    · refine Units.ext (Matrix.ext fun b c => ?_)
      simp only [offDiagBlock_apply (show m + j ≤ 0 ∨ 0 + m ≤ m by omega), rows, block, of_apply, Units.val_one, one_apply, Fin.ext_iff]
      split_ifs <;> first | omega | rfl

theorem swap (hi : m + j ≤ i) (hn : i + 1 + (1 + l) = n) (hW : Left L.ψ W) (a : GLv v m) (b : GLv v j) (x : Fin 1 → Fin m → kv v) (y : Fin m → Fin 1 → kv v) (z : Fin m → Fin l → kv v) :
    W (signedCycle n ^ m * spot n 0 a * spot n m b * put n 0 (i + 1) (fun c => Fin.append (y c) (z c)) * put n i 0 x) =
      L.ψ (of x * of (-y)).trace * W (signedCycle n ^ m * spot n 0 a * spot n m b * put n 0 (i + 1) fun c => Fin.append (y c) (z c)) := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + m := ⟨i - m, by omega⟩
  have s {l} (h : 0 < l) (x : Fin 1 → Fin l → kv v) : sup 0 (put n p (p + 1) x) = x 0 ⟨0, h⟩ := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 h
    exact sup_elementaryBlock_row (by omega) x
  have e : signedCycle n ^ m * spot n 0 a * spot n m b * put n (p + m) 0 x =
      put n p (n - m) ((-1 : kv v) ^ (n - 1) • of.symm (of x * a⁻¹.val)) * (signedCycle n ^ m * spot n 0 a * spot n m b) := by
    rw [← mul_assoc, ← mul_assoc, ← signedCycle_pow_mul_elementaryBlock_smul (i := p + m) (k := 0), mul_assoc _ _ (spot n 0 a), elementaryBlock_mul_spot, mul_assoc, spot_elementaryBlock_comm]
    · simp [smul_smul, ← mul_pow, mul_assoc]
    all_goals omega
  have e' (w : Fin 1 → Fin (1 + l) → kv v) : signedCycle n ^ m * spot n 0 a * spot n m b * put n (p + m) (p + m + 1) w = put n p (p + 1) w * (signedCycle n ^ m * spot n 0 a * spot n m b) := by
    rw [← mul_assoc, ← mul_assoc, ← signedCycle_pow_mul_elementaryBlock (i := p + m) (k := p + m + 1), mul_assoc _ _ (spot n 0 a), ← spot_elementaryBlock_comm, mul_assoc, spot_elementaryBlock_comm]
    · simp only [mul_assoc]
    all_goals omega
  rw [mul_assoc, elementaryBlock_commutator, ← mul_assoc, ← mul_assoc, e, mul_assoc (put n p _ _), e', mul_assoc, hW _ _ (uni_elementaryBlock _ _), mul_assoc, hW _ _ (uni_elementaryBlock le_rfl _), sup_elementaryBlock_eq_zero, s (by omega)]
  · simp [mul_apply, trace, show ∀ c, Fin.append (y c) (z c) 0 = y c 0 from fun c => Fin.append_left _ _ 0]
  all_goals omega

theorem cols_bound (l : ℕ) : ∀ i, ∀ t ≠ (0 : kv v), m + j ≤ i → i + 1 + l = n → ∃ r : ℝ, ∀ (W : GLv v n → ℂ) (a : GLv v m) (b : GLv v j) (y : Fin m → Fin l → kv v), Left L.ψ W → IsCongruenceRightInvariant v t W →
    W (signedCycle n ^ m * spot n 0 a * spot n m b * put n 0 (i + 1) y) ≠ 0 → ‖y‖ ≤ r := by
  induction l with
  | zero => exact fun _ _ _ _ _ => ⟨0, fun _ _ _ y _ _ _ => (norm_of_subsingleton y).le⟩
  | succ l ih =>
    rw [add_comm l]
    intro i t ht hi hn
    obtain ⟨s, s0, s1, s2, -⟩ := exists_small ht ht
    lift s to (kv v)ˣ using s0.isUnit
    obtain ⟨t', ht', H'⟩ := exists_level_mul_elementaryBlock (n := n) (show 0 + m ≤ i + 1 ∨ i + 1 + 1 ≤ 0 by omega) ht ‖(L.δ / s).val‖
    obtain ⟨r, H⟩ := ih (i + 1) t' ht' (by omega) (by omega)
    refine ⟨max ‖(L.δ / s).val‖ r, fun W a b w h1 h2 h0 => ?_⟩
    obtain ⟨y, z, rfl⟩ : ∃ y z : Fin m → _, w = fun c => Fin.append (y c) (z c) := ⟨_, _, funext fun c => Fin.append_castAdd_natAdd.symm⟩
    have hy : ‖y‖ ≤ ‖(L.δ / s).val‖ := by
      by_contra c
      have := integral_char L s (-y)
      rw [norm_neg, ite_eq_right c, setIntegral_congr_fun (isCompact_ball _).measurableSet (g := fun _ => 1) fun x hx => ?_, setIntegral_const, Pairs.volume_ball] at this
      · simp [Real.sqrt_eq_zero] at this
      · have := swap L hi hn h1 a b x y z
        rw [smoothOfLevel_iff.1 (smoothOfLevel_mono h2 s2) _ (elementaryBlock_mem_Kl (by omega) s1 hx)] at this
        exact (mul_eq_right₀ h0).1 this.symm
    rw [elementaryBlock_append_cols (by omega), offDiagBlock_comm, ← mul_assoc] at h0
    · exact (norm_cols y z).trans_le (max_le_max hy (H _ a b z (left_right h1 _) (H' y hy W h2) h0))
    all_goals omega
theorem cols_bound' (ht : t ≠ 0) (hi : m ≤ i) (hn : i + 1 + l = n) : ∃ r : ℝ, ∀ (W : GLv v n → ℂ) (a : GLv v m) (y : Fin m → Fin l → kv v), Left L.ψ W → IsCongruenceRightInvariant v t W →
    W (signedCycle n ^ m * spot n 0 a * put n 0 (i + 1) y) ≠ 0 → ‖y‖ ≤ r :=
  (cols_bound (j := 0) L l i t ht hi hn).imp fun _ H W a y h1 h2 h0 => H W a 1 y h1 h2 (by rwa [spot_one (by omega), mul_one])
theorem integrable_cols (hi : m ≤ i) (hn : i + 1 + l = n) (hW : IsWhittaker L.ψ W) (a : GLv v m) :
    Integrable (fun y => W (signedCycle n ^ m * spot n 0 a * put n 0 (i + 1) y)) (muM L.μ m l) :=
  let ⟨_, ht, h⟩ := hW.2; let ⟨_, H⟩ := cols_bound' L ht hi hn
  integrable_of_bound L ((whittaker_continuous hW).comp ((continuous_offDiagBlock (by omega)).const_mul _)) fun y => H W a y hW.1 h

theorem step (hi : m ≤ i) (hn : i + 1 < n) (hW : IsWhittaker L.ψ W) : ∃ W' ∈ translates W, near L m i W' = near L m (i + 1) W ∧ far L m i W' = far L m (i + 1) W := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨l, hl⟩ : ∃ l, m + j + 1 + (1 + l) = n := ⟨n - (m + j + 2), by omega⟩
  obtain ⟨t, ht, h2⟩ := hW.2
  obtain ⟨s, s0, s1, s2, -⟩ := exists_small ht ht
  obtain ⟨r, H⟩ := rows_bound L (j := j + 1) hn ht
  obtain ⟨c, hc⟩ := L.self.exists_large (max r (‖L.δ.val‖ / ‖s‖))
  obtain ⟨ν, hν⟩ := ball_act L (n := n) (show m + j + 1 ≤ 0 ∨ 0 + m ≤ m + j by omega) ht ‖c.val‖
  refine ⟨act ν W, ⟨ν, rfl⟩, funext fun a => ?_, funext fun a => ?_⟩
  · rw [near_eq L rfl, near_eq L (add_assoc m j 1).symm, (integral_rows L (integrable_of_bound L ((whittaker_continuous hW).comp' ((continuous_offDiagBlock (by omega)).const_mul _)) fun x => H W a x hW.1 h2)).1]
    congr 2; ext x
    rw [integral_eq_ball L fun y h0 => ((le_max_right _ _).trans ((norm_append x y).ge.trans (H W a _ hW.1 h2 h0))).trans ((le_max_left _ _).trans hc.le)]
    simp only [← hν W h2, elementaryBlock_append_rows (show m + (j + 1) ≤ 0 ∨ 0 + m ≤ m by omega), mul_assoc]
  · rw [far_eq L hl, far_eq L (l := l) (by omega), (integral_cols L (integrable_cols L hi hl (hW.act ν) a)).2]
    congr 2; ext z
    have := swap L (j := 0) hi hl hW.1 a 1
    simp only [spot_one (show m + 0 ≤ n by omega), mul_one] at this
    simp only [← hν W h2, this, integral_mul_const, integral_char, norm_neg]
    rw [integral_eq_ball L (r := ‖(L.δ / c).val‖) fun y h0 => by_contra fun e => h0 (by rw [ite_eq_right e, zero_mul]),
      setIntegral_congr_fun (isCompact_ball _).measurableSet (g := fun _ => (((‖c.val‖ / √‖L.δ.val‖) ^ (1 * m) : ℝ) : ℂ) * _) fun y hy => ?_,
      setIntegral_const, Pairs.volume_ball, real_smul, ← mul_assoc, ← ofReal_mul, one_mul m, mul_one m, ← mul_pow,
      mul_comm (_ / _), volume_dual, one_pow, ofReal_one, one_mul]
    rw [ite_eq_left (show ‖y‖ ≤ _ from hy), elementaryBlock_append_cols (by omega), offDiagBlock_comm, ← mul_assoc, smoothOfLevel_iff.1 (smoothOfLevel_mono h2 s2) _ (elementaryBlock_mem_Kl (by omega) s1 (le_trans hy _))]
    · rw [Units.val_div_eq_div_val, norm_div, div_le_comm₀ (by simp) (by simpa)]; exact (le_max_right _ _).trans hc.le
    all_goals omega

theorem isPair (hi : m ≤ i) : i < n → ∀ W : GLv v n → ℂ, IsWhittaker L.ψ W → IsPair L W (near L m i W) (far L m i W) := by
  induction hi with
  | refl => exact fun _ W _ => ⟨W, self_mem_translates W, rfl, rfl⟩
  | step hi ih =>
    intro hn W hW
    obtain ⟨W', a, b, c⟩ := step L hi hn hW
    obtain ⟨W₁, d, e⟩ := ih (by omega) W' (whittaker_of_translates hW a)
    exact ⟨W₁, translates_trans a d, b ▸ c ▸ e⟩
end RootExchange

theorem s_exchange {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_exchange L := fun n m i _ hi hn => ⟨fun t ht => by
  obtain ⟨r, H⟩ := RootExchange.rows_bound L (show m + (i - m) < n by omega) ht
  obtain ⟨r', H'⟩ := RootExchange.cols_bound (n := n) (m := m) (j := i - m) L (n - 1 - i) i t ht (by omega) (by omega)
  exact ⟨max r r', fun W a h1 h2 => ⟨fun x h => le_max_of_le_left (H W a x h1 h2 h), fun b y h => le_max_of_le_right (H' W a b y h1 h2 h)⟩⟩, RootExchange.isPair L hi hn⟩

end GeneralLinearForms.Deligne
