import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.HeckeTranslateVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.DualWeight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation GeneralLinearForms.Proofs₂.MirabolicTowerConvergence GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem fb {α ι : Type} [Fintype ι] (T : Finset α) (f : α → ι → ℝ) (h0 : ∀ v i, 0 ≤ f v i) : ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ T, ∀ i, f v i ≤ D :=
  ⟨∑ v ∈ T, ∑ i, f v i, Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => h0 v i, fun v hv i =>
    le_trans (Finset.single_le_sum (f := fun i => f v i) (fun i _ => h0 v i) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun v => ∑ i, f v i) (fun v _ => Finset.sum_nonneg fun i _ => h0 v i) hv)⟩

theorem lastRow_mul₃ {R : Type} [CommRing R] (x y : GL (Fin m) R) (i : Fin m) : RankinSelbergDefinitions.lastRow₄ (x * y) i = ∑ j, RankinSelbergDefinitions.lastRow₄ x j * y.val j i := by
  simp only [lastRow_apply₃, Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem localComponent_lastRow (v : Pl k) (h : G k m) (i : Fin m) : pv v (RankinSelbergDefinitions.lastRow₄ h i) = RankinSelbergDefinitions.lastRow₄ (gv v h) i := by
  rw [lastRow_apply₃, lastRow_apply₃, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rfl
  · simp

theorem lst_mulVec_eq_dotProduct (hb : St_base) (h : G k m) (d : Fin m → Ad k) : lastEntry (h.val *ᵥ d) = RankinSelbergDefinitions.lastRow₄ h ⬝ᵥ d :=
  ((hb.mat (Ad k) (m + 1)).cj m m.le_succ h d).2

theorem psi_last_mulVec_eq_one_of_small (hb : St_base) {T : Finset (Pl k)} (h : G k m) (d : Fin m → Ad k) (C : ℝ) (hC : 0 < C) (d0 : ∀ i, pinf (d i) = 0)
    (d1 : ∀ i, ∀ v ∉ T, pv v (d i) = 0) (d2 : ∀ i, ∀ v ∈ T, ‖pv v (d i)‖ ≤ C⁻¹) (hh : ∀ v ∈ T, ∀ i, ‖RankinSelbergDefinitions.lastRow₄ (gv v h) i‖ ≤ C) :
    psi (lastEntry (h.val *ᵥ d)) = 1 := by
  rw [lst_mulVec_eq_dotProduct hb, (hb.psi k).2.2.2.2]
  · rw [dotProduct, map_sum, Finset.sum_eq_zero fun i _ => by rw [map_mul, d0, mul_zero]]
    simp [ee]
  · intro v
    rw [dotProduct, map_sum]
    refine GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.sum_le (hb.bas k) v _ _ zero_le_one fun i _ => ?_
    rw [map_mul, norm_mul]
    by_cases hv : v ∈ T
    · rw [localComponent_lastRow]
      calc _ ≤ C * C⁻¹ := mul_le_mul (hh v hv i) (d2 i v hv) (norm_nonneg _) hC.le
        _ = 1 := mul_inv_cancel₀ hC.ne'
    · rw [d1 i v hv, norm_zero, mul_zero]; exact zero_le_one

theorem exists_lastRow_bound_on_support (hb : St_base) {T : Finset (Pl k)} {a : G k m → ℂ} (ha : IsWhittakerWeight T a) (h₁ : G k m) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, a (h * h₁) ≠ 0 → ∀ v ∈ T, ∀ i, ‖RankinSelbergDefinitions.lastRow₄ (gv v h) i‖ ≤ C := by
  obtain ⟨C, hC⟩ := ha.row
  obtain ⟨D, hD0, hD⟩ := fb T (fun v (p : Fin m × Fin m) => ‖(gv v h₁⁻¹).val p.1 p.2‖) fun _ _ => norm_nonneg _
  refine ⟨|C| * D + 1, by positivity, fun h hh v hv i => ?_⟩
  have e : gv v h = gv v (h * h₁) * gv v h₁⁻¹ := by rw [← map_mul, mul_inv_cancel_right]
  rw [e, lastRow_mul₃]
  refine GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.sum_le (hb.bas k) v _ _ (by positivity) fun j _ => ?_
  rw [norm_mul]
  have h1 : ‖RankinSelbergDefinitions.lastRow₄ (gv v (h * h₁)) j‖ ≤ |C| := le_trans (norm_le_pi_norm _ j) (le_trans (hC _ hh v hv) (le_abs_self C))
  have := mul_le_mul h1 (hD v hv (j, i)) (norm_nonneg _) (abs_nonneg C)
  linarith

theorem near_of (T : Finset (Pl k)) (M : (Ad k)ˣ) (y : G k n) (h1 : glInfiniteComponent y = 1) (h2 : IsTrivialOff (↑T) y) (h3 : Cong T M y) : Near (↑T) 0 M y := by
  refine ⟨by rw [h1]; simp, h2, fun v => ?_⟩
  by_cases hv : v ∈ T
  · exact h3 v hv
  · rw [h2 v hv]
    exact ⟨one_mem _, fun a b => by simp⟩

theorem exists_modulus_congruence_conj (hb : St_base) (T : Finset (Pl k)) (M : (Ad k)ˣ) (x : G k n) :
    ∃ M' : (Ad k)ˣ, IsModulus₂ (↑T) M' ∧ ∀ y, Cong T M' y → Cong T M (x⁻¹ * y * x) := by
  obtain ⟨x', hx1, hx2⟩ := exists_adelicGL_truncation (hb.cmp k n) T x
  obtain ⟨M', hM', h⟩ := GeneralLinearForms.Proofs₂.DualWhittakerFunction.lev_tr (hb.cmp k n) (T := T) (M := M) (fun y => x'⁻¹ * y * x')
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt (by simp)
    (fun y h1 h2 => ⟨by simp [h1], fun v hv => by simp [h2 v hv]⟩)
  refine ⟨M', hM', fun y hy v hv => ?_⟩
  obtain ⟨y', hy1, hy2⟩ := exists_adelicGL_truncation (hb.cmp k n) T y
  have hn := h y' (near_of T M' y' hy1 (fun v hv => by rw [hy2]; exact if_neg fun h => hv h) fun v hv => by rw [hy2, if_pos hv]; exact hy v hv)
  have := hn.2.2 v
  simp only [map_mul, map_inv, hx2, hy2, if_pos hv] at this
  simpa only [map_mul, map_inv] using this

end GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates
