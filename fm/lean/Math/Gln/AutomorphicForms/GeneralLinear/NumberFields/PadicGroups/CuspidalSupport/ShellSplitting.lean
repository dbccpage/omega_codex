import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.BlockNorms

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.Pairs (Place Left IsWhittaker translates model)
open GeneralLinearForms.Pairs (extendByZero_val)
open GeneralLinearForms.Main.Top

namespace StandardInductionStep
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {m₁ m₂ : ℕ} (L : Place v) {ρ : (kv v)ˣ} {t : kv v} {c : GLv v (m₁ + m₂) → ℂ} {c₁ : GLv v m₁ → ℂ} {c₂ : GLv v m₂ → ℂ}
  (low : ∀ z g, c (lower z * g) = c g) (e : ℤ) (a : GLv v m₁) (b : Fin m₁ → Fin m₂ → kv v)
include low

omit [AdeleTopologyProperties K] in
theorem term_shift (z₀ : Fin m₂ → Fin m₁ → kv v) (h : ‖z₀‖ ≤ ‖ρ.val‖) (h' : ‖of.symm (of z₀ * of b)‖ ≤ ‖ρ.val‖) (z d) :
    term L ‖ρ.val‖ c e (blocks (of.symm a.val) (of.symm (a.val * of b)) (z + z₀) (d + of.symm (of z₀ * of b))) =
      L.ψ (-(of z₀ * of b).trace) * term L ‖ρ.val‖ c e (blocks (of.symm a.val) (of.symm (a.val * of b)) z d) := by
  set x := blocks (of.symm a.val) (of.symm (a.val * of b)) z d with hx
  set x' := blocks (of.symm a.val) (of.symm (a.val * of b)) (z + z₀) (d + of.symm (of z₀ * of b)) with hx'
  have p : of x' = (lower (of.symm (of z₀ * a⁻¹.val))).val * of x := by
    simp [hx, hx', of_blocks, lower_val, fromBlocks_multiply, ← of_add_of, add_comm, Matrix.mul_assoc]
  have dt : (of x').det = (of x).det := by rw [p, det_mul, det_lower, one_mul]
  have ex : ex0 c x' = ex0 c x := by
    obtain u | ⟨g, hg⟩ := cases x
    · rw [extendByZero_eq_zero_of_not_isUnit _ u, extendByZero_eq_zero_of_not_isUnit _ (by rwa [WeightedShifting.isUnit_iff, dt, ← WeightedShifting.isUnit_iff])]
    · rw [show x' = of.symm (lower _ * g).val from p.trans (by rw [hg]; rfl), hg, extendByZero_val, extendByZero_val, low]
  have n {X : Type} [SeminormedAddCommGroup X] [IsUltrametricDist X] (y : X) {y₀ : X} (h : ‖y₀‖ ≤ ‖ρ.val‖) : ‖y + y₀‖ ≤ ‖ρ.val‖ ↔ ‖y‖ ≤ ‖ρ.val‖ :=
    ⟨fun s => by simpa using (IsUltrametricDist.norm_add_le_max _ (-y₀)).trans (max_le s (by simpa)), fun s => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le s h)⟩
  simp only [term, base, ord, dt, ex]
  simp only [hx, hx', norm_blocks _ _ _ _ (norm_nonneg _), n z h, n d h', trace_blocks, ← of_add_of, trace_add, neg_add, AddChar.map_add_eq_mul, Equiv.apply_symm_apply]
  split_ifs <;> ring

theorem vanish (hρ : ‖L.δ.val‖ < ‖ρ.val‖) (hb : ¬‖b‖ ≤ ‖(L.δ / ρ).val‖) :
    ∫ p : _ × _, term L ‖ρ.val‖ c e (blocks (of.symm a.val) (of.symm (a.val * of b)) p.1 p.2) ∂(muM L.μ m₂ m₁).prod (muM L.μ m₂ m₂) = 0 := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := Pairs.Cell.haar L m₂ m₁
  have := Pairs.Cell.haar L m₂ m₂
  have : SigmaFinite (muM L.μ m₂ m₁) := inferInstance
  have : SigmaFinite (muM L.μ m₂ m₂) := inferInstance
  have r0 : 0 < ‖ρ.val‖ := by simp
  obtain ⟨i, j, hij⟩ : ∃ i j, ‖b‖ ≤ ‖b i j‖ := by
    by_contra! s
    have b0 := (norm_nonneg _).trans_lt (not_le.1 hb)
    exact ((pi_norm_lt_iff b0).2 fun i => (pi_norm_lt_iff b0).2 (s i)).false
  obtain ⟨w, w1, w2, w3⟩ : ∃ w : kv v, ‖w‖ ≤ ‖ρ.val‖ ∧ ‖w‖ * ‖b‖ ≤ ‖ρ.val‖ ∧ ¬‖w * b i j‖ ≤ ‖L.δ.val‖ := by
    by_cases s : ‖b‖ ≤ 1
    · refine ⟨ρ, le_rfl, mul_le_of_le_one_right r0.le s, fun u => hb (hij.trans ?_)⟩
      rwa [Units.val_div_eq_div_val, norm_div, le_div_iff₀' r0, ← norm_mul]
    · have s := (not_le.1 s).trans_le hij
      have b0 := one_pos.trans s
      refine ⟨ρ / b i j, ?_, ?_, by rw [div_mul_cancel₀ _ (norm_pos_iff.1 b0)]; exact hρ.not_ge⟩ <;> rw [norm_div]
      exacts [div_le_self r0.le s.le, (mul_le_mul_of_nonneg_left hij (by positivity)).trans_eq (div_mul_cancel₀ _ b0.ne')]
  obtain ⟨u, u1, u2⟩ : ∃ u, ‖u‖ ≤ 1 ∧ L.ψ (u * (w * b i j)) ≠ 1 := by simpa using mt (L.self.ker _).1 w3
  let z₀ : Fin m₂ → Fin m₁ → kv v := Pi.single j (Pi.single i (-(u * w)))
  have n : ‖z₀‖ ≤ ‖w‖ := by simpa [z₀, Pi.norm_single] using mul_le_of_le_one_left (norm_nonneg w) u1
  have tr : -(of z₀ * of b).trace = u * (w * b i j) := by simp [trace, mul_apply, z₀, Pi.single_apply, ite_apply, mul_assoc]
  have := integral_add_right_eq_self (μ := (muM L.μ m₂ m₁).prod (muM L.μ m₂ m₂))
    (fun p : _ × _ => term L ‖ρ.val‖ c e (blocks (of.symm a.val) (of.symm (a.val * of b)) p.1 p.2)) (z₀, of.symm (of z₀ * of b))
  simp only [Prod.fst_add, Prod.snd_add, term_shift L low e a b z₀ (n.trans w1) ((norm_mul_le' _ _).trans (le_trans (by gcongr) w2)), integral_const_mul, tr] at this
  exact by_contra fun s => u2 ((mul_eq_right₀ s).1 this)

variable (t1 : ‖t‖ < 1) (ht : IsCongruenceRightInvariant v t c) (dia : ∀ a d, c (bl a d) = modulus a d * c₁ a * c₂ d) (hρ : ‖(L.δ / ρ).val‖ ≤ ‖t‖)
include t1 ht dia hρ
omit [AdeleTopologyProperties K] in
theorem term_small (hb : ‖b‖ ≤ ‖(L.δ / ρ).val‖) (z d) : term L ‖ρ.val‖ c e (blocks (of.symm a.val) (of.symm (a.val * of b)) z (d + of.symm (of z * of b))) =
    (if ‖z‖ ≤ ‖ρ.val‖ then ((‖a.val.det‖ : ℂ) ^ m₂)⁻¹ * base L ‖ρ.val‖ c₁ (of.symm a.val) else 0) * term L ‖ρ.val‖ c₂ (e - degree a) d := by
  have b1 := (hb.trans hρ).trans t1.le
  split_ifs with hz
  swap
  · simp [term, base, norm_blocks, hz]
  have zb : ‖of.symm (of z * of b)‖ ≤ ‖L.δ.val‖ := (norm_mul_le' _ _).trans ((mul_le_mul hz hb (norm_nonneg _) (norm_nonneg _)).trans_eq (by rw [← norm_mul, ← Units.val_mul, mul_div_cancel]))
  have := term_shift L low e a b z hz ((norm_mul_le' _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) b1).trans hz)) 0 d
  rw [zero_add] at this
  rw [this, L.self.eq_one (y := -(of z * of b).trace) ((norm_neg _).trans_le <| IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => (norm_entry _ i i).trans zb), one_mul]
  set x := blocks (of.symm a.val) (of.symm (a.val * of b)) 0 d with hx
  have dt : (of x).det = a.val.det * (of d).det := by simp [hx, of_blocks]
  obtain u | ⟨g, rfl⟩ := cases d
  · simp [term, base, extendByZero_eq_zero_of_not_isUnit _ u, extendByZero_eq_zero_of_not_isUnit c (x := x) (by simpa [WeightedShifting.isUnit_iff, dt, a.det_ne_zero] using u)]
  have p : x = of.symm (bl a g * put (m₁ + m₂) 0 m₁ b).val := of.injective (by simp [hx, of_blocks, upper_val, bl, fromBlocks_multiply])
  have ex : ex0 c x = modulus a g * c₁ a * c₂ g := by rw [p, extendByZero_val, Pairs.smoothOfLevel_iff.1 ht _ (elementaryBlock_mem_Kl (by omega) t1 (hb.trans hρ)), dia]
  have o : ord x = e ↔ ord (of.symm g.val) = e - degree a := by
    rw [ord, dt, map_mul, WithZero.log_mul (by simp [a.det_ne_zero]) (by simp [g.det_ne_zero]), ord, degree]; omega
  have n : ‖of.symm a.val‖ ≤ ‖ρ.val‖ → ‖of.symm (a.val * of b)‖ ≤ ‖ρ.val‖ := fun s => (norm_mul_le' (of.symm a.val) b).trans ((mul_le_of_le_one_right (norm_nonneg _) b1).trans s)
  have a0 : 0 < ‖a.val.det‖ := norm_pos_iff.2 a.det_ne_zero
  have g0 : 0 < ‖g.val.det‖ := norm_pos_iff.2 g.det_ne_zero
  have pw : ‖a.val.det‖ ^ (-(m₂ : ℝ) / 2) * ‖g.val.det‖ ^ ((m₁ : ℝ) / 2) * (‖a.val.det‖ * ‖g.val.det‖) ^ (-(((m₁ + m₂ : ℕ) : ℝ) + 1) / 2) =
      (‖a.val.det‖ ^ m₂)⁻¹ * ‖a.val.det‖ ^ (-((m₁ : ℝ) + 1) / 2) * ‖g.val.det‖ ^ (-((m₂ : ℝ) + 1) / 2) := by
    rw [Real.mul_rpow a0.le g0.le, mul_mul_mul_comm, ← Real.rpow_natCast, ← Real.rpow_neg a0.le, ← Real.rpow_add a0, ← Real.rpow_add a0, ← Real.rpow_add g0]
    congr 2 <;> push_cast <;> ring
  replace pw := congrArg ((↑) : ℝ → ℂ) pw
  simp only [ofReal_mul, ofReal_inv, ofReal_pow, neg_add] at pw
  simp only [term, base, o, ex, dt, extendByZero_val, modulus, absDet, norm_mul]
  simp only [hx, norm_blocks _ _ _ _ (norm_nonneg _), and_iff_left_of_imp n, norm_zero, norm_nonneg, true_and, trace_blocks, neg_add, AddChar.map_add_eq_mul, Equiv.apply_symm_apply, ite_and]
  split_ifs <;> first | (linear_combination (L.ψ (-a.val.trace) * L.ψ (-g.val.trace) * c₁ a * c₂ g) * pw) | simp

theorem split (t0 : t ≠ 0) : Integrable (fun x => shellInt L ‖ρ.val‖ c₂ (e - ord x) * base L ‖ρ.val‖ c₁ x) (muM L.μ m₁ m₁) ∧
    shellInt L ‖ρ.val‖ c e = ∫ x, shellInt L ‖ρ.val‖ c₂ (e - ord x) * base L ‖ρ.val‖ c₁ x ∂muM L.μ m₁ m₁ := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := Pairs.Cell.haar L
  have lin := (s_GodementJacquet_St_lin _ _ _ _ (s_GodementJacquet_St_lcF2 K v L.μ L.self.haar)).2 m₁ m₂
  have mp := preserving_blocks (m₁ := m₁) (m₂ := m₂) L
  have i₀ := integrable L ‖ρ.val‖ (Pairs.isLocallyConstant_of_smoothOfLevel t0 ht).continuous e
  have i₁ := mp.integrable_comp_of_integrable i₀
  have ball {i j} (r : ℝ) : MeasurableSet {z : Fin i → Fin j → kv v | ‖z‖ ≤ r} := (isClosed_le continuous_norm continuous_const).measurableSet
  set X := fun x => shellInt L ‖ρ.val‖ c₂ (e - ord x) * base L ‖ρ.val‖ c₁ x with hX
  let H (p : Mx m₁ (kv v) × (Fin m₁ → Fin m₂ → kv v)) : ℂ :=
    if ‖of.symm ((of p.1)⁻¹ * of p.2)‖ ≤ ‖(L.δ / ρ).val‖ then (muM L.μ m₂ m₁).real {z | ‖z‖ ≤ ‖ρ.val‖} * ((‖(of p.1).det‖ : ℂ) ^ m₂)⁻¹ * X p.1 else 0
  have A : (fun p => ∫ p' : _ × _, term L ‖ρ.val‖ c e (blocks p.1 p.2 p'.1 p'.2) ∂(muM L.μ m₂ m₁).prod (muM L.μ m₂ m₂)) =ᵐ[(muM L.μ m₁ m₁).prod (muM L.μ m₁ m₂)] H := by
    filter_upwards [i₁.prod_right_ae, Measure.quasiMeasurePreserving_fst.ae lin.1] with ⟨x, y⟩ i u
    obtain ⟨a, rfl⟩ := (cases x).resolve_left (not_not.2 u)
    obtain ⟨b, rfl⟩ : ∃ b, y = of.symm (a.val * of b) := ⟨of.symm (a⁻¹.val * of y), by simp⟩
    have : of.symm (a.val⁻¹ * (a.val * of b)) = b := by simp
    simp only [H, Equiv.apply_symm_apply, this]
    split_ifs with hb
    · refine (integral_prod _ i).trans ?_
      refine (integral_congr_ae (.of_forall fun z => (integral_add_right_eq_self _ (of.symm (of z * of b))).symm)).trans ?_
      simp only [Function.comp, term_small L low e a b t1 ht dia hρ hb, integral_const_mul, integral_mul_const]
      refine (congrArg (· * _) (integral_indicator_const _ (ball _))).trans ?_
      simp only [real_smul, hX, shellInt, show ord (of.symm a.val) = degree a from rfl]
      ring
    · exact vanish L low e a b (by simpa [div_lt_one] using hρ.trans_lt t1) hb
  have B : (fun x => ∫ y, H (x, y) ∂muM L.μ m₁ m₂) =ᵐ[muM L.μ m₁ m₁] X := by
    filter_upwards [lin.1] with x u
    obtain ⟨a, rfl⟩ := (cases x).resolve_left (not_not.2 u)
    have ms : Measurable fun y : Fin m₁ → Fin m₂ → kv v => of.symm (a⁻¹.val * of y) := Continuous.measurable (by exact continuous_const.matrix_mul (B := fun y : Fin m₁ → Fin m₂ → kv v => of y) continuous_id)
    have := congrArg (fun ν : Measure _ => ν.real {z | ‖z‖ ≤ ‖(L.δ / ρ).val‖}) (lin.2.2.1 a⁻¹)
    simp only [map_measureReal_apply ms (ball _), measureReal_ennreal_smul_apply, Pairs.volume_ball] at this
    simp only [H, Equiv.apply_symm_apply, ← Matrix.coe_units_inv]
    refine (integral_indicator_const _ (ms (ball _))).trans ?_
    rw [this, Pairs.volume_ball, ENNReal.toReal_ofReal (by positivity), real_smul, ← mul_assoc]
    convert one_mul _
    norm_cast
    rw [mul_comm m₂, mul_assoc, ← mul_assoc (_ ^ (m₁ * m₂)), ← mul_pow, mul_comm (_ / _), volume_dual]
    simp [a.det_ne_zero]
  have i₂ := i₁.integral_prod_left.congr A
  refine ⟨i₂.integral_prod_left.congr B, ?_⟩
  rw [shellInt, ← mp.map_eq, integral_map mp.aemeasurable (mp.map_eq.symm ▸ i₀.1), ← integral_congr_ae B, ← integral_prod _ i₂, ← integral_congr_ae A]
  exact integral_prod _ i₁
end StandardInductionStep

end GeneralLinearForms.Deligne
