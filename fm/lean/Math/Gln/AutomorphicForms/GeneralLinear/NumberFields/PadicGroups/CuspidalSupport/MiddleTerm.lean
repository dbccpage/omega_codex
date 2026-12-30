import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.WhittakerShells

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
open RootExchange WhittakerShells

theorem s_middle {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_middle L := fun n m₁ m₂ W _ _ h hW => by
  obtain ⟨l, hl⟩ : ∃ l, m₁ + m₂ + 1 + l = n := ⟨n - (m₁ + m₂ + 1), by omega⟩
  obtain ⟨t, ht, h2⟩ := hW.2
  obtain ⟨r, H⟩ := cols_bound (m := m₁) (j := m₂) L l _ t ht le_rfl hl
  obtain ⟨r', H'⟩ := cols_bound' L ht le_rfl hl
  obtain ⟨ν, hν⟩ := ball_act L (n := n) (show 0 + m₁ ≤ m₁ + m₂ + 1 ∨ m₁ + m₂ + 1 + l ≤ 0 by omega) ht (max r r')
  have q0 := one_pos.trans (one_lt_q (v := v))
  have ad (a : GLv v m₁) (b : GLv v m₂) x y : absDet (bl a b * lower x) y = absDet a y * absDet b y := by rw [absDet_mul, absDet_blockDiag, absDet_unit (degree_lower x), mul_one]
  have sl (a : GLv v m₁) (b : GLv v m₂) x : spot n 0 (bl a b * lower x) = spot n 0 a * spot n m₁ b * put n m₁ 0 x := by
    rw [spot_mul, blockEmbedding_blockDiag, lower, spot_elementaryBlock_eq, zero_add] <;> omega
  have c₁ (a : GLv v m₁) := cycle_spot' (show m₁ ≤ n by omega) (show n - m₁ + m₁ = 0 + n by omega) (by omega) a
  have c₂ (b : GLv v m₂) := cycle_spot (show m₁ ≤ n by omega) (zero_add m₁).symm h.le b
  refine ⟨_, (double L h (whittaker_right (hW.act ν) (signedCycle n ^ m₁))).absDet (((n : ℝ) - m₁) / 2 - 1) (-((n : ℝ) - m₂) / 2), fun b => ?_, fun a => ?_⟩
  · have hb := right_mem_translates (self_mem_translates W) (absDet b (-((n : ℝ) - m₂) / 2)) (spot n m₁ b)
    obtain ⟨W₁, d, e, e'⟩ := isPair L (m₁.le_add_right m₂) h _ (whittaker_of_translates hW hb)
    refine ⟨W₁, translates_trans hb d, e ▸ funext fun a => ?_, e' ▸ funext fun a => ?_⟩
    · simp only [near_eq L (j := m₂) rfl, constant, near_self L h.le, ad, sl, integral_const_mul, mul_assoc (spot n 0 a), spot_mul_elementaryBlock h.le b (show m₁ + m₂ ≤ 0 ∨ 0 + m₁ ≤ m₁ by omega)]
      rw [integral_left L b fun x => W (_ * (put n m₁ 0 x * _))]
      simp only [modulus, absDet_eq, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add q0]
      congr 3; push_cast; ring
    · have (y : Fin m₁ → Fin l → kv v) : put n 0 (m₁ + m₂ + 1) y * spot n m₁ b = spot n m₁ b * put n 0 (m₁ + m₂ + 1) y := by rw [spot_elementaryBlock_comm] <;> omega
      simp only [far_eq L hl, integral_const_mul, mul_assoc _ _ (spot n m₁ b), this]
      simp only [← mul_assoc]
      rw [integral_eq_ball L fun y h0 => le_max_of_le_left (H W a b y hW.1 h2 h0), hν W h2, c₁, mul_assoc (spot n (n - m₁) a), c₂, ← mul_assoc, spot_comm] <;> omega
  · have ha := right_mem_translates ⟨ν, rfl⟩ (absDet a (((n : ℝ) - m₁) / 2 - 1)) (signedCycle n ^ m₁ * spot n 0 a) (W := W)
    refine ⟨_, ha, funext fun b => ?_, funext fun b => ?_⟩
    · simp only [near_self L (show m₂ ≤ n by omega), c₁, mul_assoc, mul_left_comm]
    have hl' : m₂ + 1 + (l + m₁) = n := by omega
    have e (x : Fin m₂ → Fin m₁ → kv v) (z : Fin m₂ → Fin l → kv v) : signedCycle n ^ m₂ * spot n 0 b * put n 0 (m₂ + 1) (fun c => Fin.append (z c) (x c)) * (signedCycle n ^ m₁ * spot n 0 a) =
        signedCycle n ^ (m₁ + m₂) * spot n 0 (bl a b * lower (of.symm (of x * ((-1) ^ (n - 1) * a).val))) * put n m₁ (m₁ + m₂ + 1) z := by
      have : of.symm (of x * ((-1) ^ (n - 1) * a).val) = of.symm (of ((-1 : kv v) ^ (n - 1) • x) * a.val) := by
        rcases (n - 1).even_or_odd with e | e <;> simp [e.neg_one_pow, ← neg_of]
      rw [this, sl, spot_comm (i := 0), mul_assoc (spot n m₁ b), ← elementaryBlock_mul_spot, elementaryBlock_append_cols, offDiagBlock_comm, add_comm m₁ m₂, pow_add]
      simp only [mul_assoc]
      rw [spot_elementaryBlock_comm (i := 0) (a := a), ← mul_assoc (_ ^ m₁) (spot n m₁ b), c₂, mul_assoc, ← mul_assoc (_ ^ m₁), signedCycle_pow_mul_elementaryBlock_smul (i' := 0) (k' := m₂ + 1 + l), mul_assoc, ← mul_assoc (_ ^ m₁),
        signedCycle_pow_mul_elementaryBlock (i' := 0) (k' := m₂ + 1), mul_assoc]
      all_goals omega
    have e' (g : GLv v (m₁ + m₂)) : far L (m₁ + m₂) (m₁ + m₂) W g =
        absDet g (((n : ℝ) - (m₁ + m₂ : ℕ)) / 2 - 1) * ∫ z, act ν W (signedCycle n ^ (m₁ + m₂) * spot n 0 g * put n m₁ (m₁ + m₂ + 1) z) ∂muM L.μ m₂ l := by
      rw [far_eq L hl, (integral_rows L (integrable_cols L le_rfl hl hW g)).2]
      congr 2; ext z
      rw [integral_eq_ball L fun y h0 => le_max_of_le_right ((le_max_left _ _).trans ((norm_append y z).ge.trans (H' W g _ hW.1 h2 h0))), ← hν W h2]
      congr 1; ext y
      rw [elementaryBlock_append_rows, offDiagBlock_comm, zero_add, ← mul_assoc] <;> omega
    rw [far_eq L hl', (integral_cols L (integrable_cols L le_rfl hl' (whittaker_of_translates hW ha) b)).2]
    simp only [constant, e, e', ad, integral_const_mul]
    rw [integral_right L _ fun x => ∫ z, act ν W (_ * spot n 0 (bl a b * lower x) * put n m₁ _ z) ∂_, absDet_mul, absDet_unit (h := (-1) ^ (n - 1)) (degree_unit (by simp [det_neg])), one_mul]
    simp only [modulus, absDet_eq, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add q0]
    congr 3; push_cast; ring

end GeneralLinearForms.Deligne
