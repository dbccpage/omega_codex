import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.CongruenceConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation GeneralLinearForms.Proofs₂.MirabolicTowerConvergence GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem near_mono {S : Set (Pl k)} {M M1 : (Ad k)ˣ} {y : G k n} (h : Near S 0 M y) (hle : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M1.val‖) : Near S 0 M1 y :=
  ⟨h.1, h.2.1, fun v => ⟨(h.2.2 v).1, fun a b => le_trans ((h.2.2 v).2 a b) (hle v)⟩⟩

theorem pv_sub_one_apply (v : Pl k) (y : G k m) (i j : Fin m) : pv v ((y.val - 1) i j) = ((gv v y).val - 1) i j := by
  rw [Matrix.sub_apply, Matrix.sub_apply, map_sub]
  congr 1
  rw [one_apply, one_apply]
  split_ifs <;> simp

theorem dep_dot (hb : St_base) {T : Finset (Pl k)} {b : Fin m → Ad k} (hbb : ∀ i, pinf (b i) = 0 ∧ ∀ v ∉ T, pv v (b i) = 0) (g h : G k m)
    (hgh : ∀ v ∈ T, gv v g = gv v h) : lastEntry (g.val *ᵥ b) = lastEntry (h.val *ᵥ b) := by
  rw [lst_mulVec_eq_dotProduct hb, lst_mulVec_eq_dotProduct hb]
  refine (hb.bas k).ext _ _ ?_ fun v => ?_
  · rw [dotProduct, dotProduct, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, (hbb i).1, mul_zero, mul_zero]
  · rw [dotProduct, dotProduct, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul]
    by_cases hv : v ∈ T
    · rw [localComponent_lastRow, localComponent_lastRow, hgh v hv]
    · rw [(hbb i).2 v hv, mul_zero, mul_zero]

theorem wq (hb : St_base) {T : Finset (Pl k)} {a : G k m → ℂ} (ha : IsWhittakerWeight T a) {h₁ : G k m} (h1 : IsTrivialOffPlaces T h₁) {b : Fin m → Ad k}
    (hbb : ∀ i, pinf (b i) = 0 ∧ ∀ v ∉ T, pv v (b i) = 0) : IsWhittakerWeight T (mirabolicTwistedWeight a h₁ b) := by
  obtain ⟨C, hC0, hC⟩ := exists_lastRow_bound_on_support hb ha h₁
  refine ⟨fun g h hgh => ?_, fun y g hy hyT => ?_, ?_, ⟨C, fun h hh v hv => (pi_norm_le_iff_of_nonneg hC0.le).2 (hC h (right_ne_zero_of_mul hh) v hv)⟩⟩
  · unfold mirabolicTwistedWeight
    rw [dep_dot hb hbb g h hgh, ha.dep (g * h₁) (h * h₁) fun v hv => by rw [map_mul, map_mul, hgh v hv]]
  · unfold mirabolicTwistedWeight
    rw [mul_assoc, ha.typ y _ hy hyT, lst_mulVec_eq_dotProduct hb, lst_mulVec_eq_dotProduct hb, lastRow_unipotent_mul₇ (hb.mat _ m) y g hy]
    ring
  obtain ⟨Ma, hMa0, hMa⟩ := ha.lev
  obtain ⟨M1, hM10, hM1⟩ := GeneralLinearForms.Proofs₂.DualWhittakerFunction.lev_tr (hb.cmp k m) (T := T) (M := Ma) (fun y => h₁⁻¹ * y * h₁)
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt (by simp)
    (fun y e1 e2 => ⟨by simp [e1], fun v hv => by simp [e2 v hv]⟩)
  obtain ⟨D, hD0, hD⟩ := fb T (fun v (i : Fin m) => ‖pv v (b i)‖) fun _ _ => norm_nonneg _
  have hp : 0 < C * (D + 1) := by positivity
  obtain ⟨M2, hM20, hM2⟩ := exists_modulus_norm_le (hb.bas k) T (C * (D + 1))⁻¹ (inv_pos.2 hp)
  refine ⟨M1 * M2, GeneralLinearForms.Proofs₂.L_c69.isModulus_mul hM10 hM20, fun y g hy => ?_⟩
  have n1 : Near (↑T) 0 M1 y := near_mono hy fun v => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hM20.2.1 v)
  have ea : a (g * y * h₁) = a (g * h₁) := by
    rw [← hMa _ (g * h₁) (hM1 y n1)]; congr 1; group
  unfold mirabolicTwistedWeight
  rw [ea]
  by_cases h0 : a (g * h₁) = 0
  · rw [h0, mul_zero, mul_zero]
  congr 1
  have e : (g * y).val *ᵥ b = g.val *ᵥ b + g.val *ᵥ ((y.val - 1) *ᵥ b) := by
    rw [← mulVec_add, sub_mulVec, one_mulVec, add_sub_cancel, Units.val_mul, mulVec_mulVec]
  have el : lastEntry ((g * y).val *ᵥ b) = lastEntry (g.val *ᵥ b) + lastEntry (g.val *ᵥ ((y.val - 1) *ᵥ b)) := by
    rw [e]; unfold lastEntry; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [el, (hb.psi k).1, psi_last_mulVec_eq_one_of_small hb (T := T) g ((y.val - 1) *ᵥ b) C hC0 ?_ ?_ ?_ (hC g h0), mul_one]
  · intro i
    rw [mulVec, dotProduct, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, (hbb j).1, mul_zero]
  · intro i v hv
    rw [mulVec, dotProduct, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, (hbb j).2 v hv, mul_zero]
  · intro i v hv
    rw [mulVec, dotProduct, map_sum]
    refine GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.sum_le (hb.bas k) v _ _ (inv_nonneg.2 hC0.le) fun j _ => ?_
    rw [map_mul, norm_mul, pv_sub_one_apply]
    have q1 : ‖((gv v y).val - 1) i j‖ ≤ (C * (D + 1))⁻¹ := by
      refine le_trans ((hy.2.2 v).2 i j) ?_
      rw [Units.val_mul, map_mul, norm_mul]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hM10.2.1 v)) (hM2 v hv)
    have q2 : ‖pv v (b j)‖ ≤ D + 1 := le_trans (hD v hv j) (by linarith)
    calc _ ≤ (C * (D + 1))⁻¹ * (D + 1) := mul_le_mul q1 q2 (norm_nonneg _) (inv_nonneg.2 hp.le)
      _ = C⁻¹ := by field_simp

end GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates
