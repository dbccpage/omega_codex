import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.LevelDrop.PrimitiveColumn

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelDrop
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)
open GeneralLinearForms.Proofs₂.FourierFinitePlace (pr norm_matrixPairing_le RightMulMatrix₂)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

def E1 : Mx (m + 1) (v.adicCompletion k) := fun a b => if a = b then 1 else 0

theorem row_iff (t : v.adicCompletion k) (x : Mx (m + 1) (v.adicCompletion k)) : Row v t x ↔ ‖LastRowAsColumn x - LastRowAsColumn E1‖ ≤ ‖t‖ := by
  rw [← RR_sub_eq_sub, norm_RR_le_iff _ (norm_nonneg _)]
  refine forall_congr' fun b => ?_
  simp only [Pi.sub_apply, E1, eq_comm]

theorem per (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} (ht1 : ‖t‖ < 1) {x z : Mx (m + 1) (v.adicCompletion k)} (hz : ‖z‖ ≤ ‖t‖)
    {y : GL (Fin (m + 1)) (v.adicCompletion k)} (hy : y ∈ KO v (m + 1)) (hx : of x = y.val) :
    ∃ κ ∈ KO v (m + 1), Row v t κ.val ∧ of (x + z) = (κ * y).val := by
  have hb : ∀ a b, ‖(of z * y.inv) a b‖ ≤ ‖t‖ := fun a b => by
    have := mul_le Bs (of z) y.inv a b (norm_nonneg t) zero_le_one (fun i => (nle z (norm_nonneg _)).1 hz a i) (fun i => (norm_entries_le_one_of_mem_integralGL₂ Bs hy i b).2)
    simpa using this
  obtain ⟨κ, hκ, hk⟩ := GeneralLinearForms.Proofs₂.GeneralLinearWeakApproximation.exists_mem_maximalCompact_of_norm_sub_one_lt Bs v (1 + of z * y.inv) (fun a b => by
    rw [add_sub_cancel_left]; exact (hb a b).trans_lt ht1)
  refine ⟨κ, hk, fun b => ?_, ?_⟩
  · rw [hκ]
    have : (1 + of z * y.inv) (Fin.last m) b - (if b = Fin.last m then 1 else 0) = (of z * y.inv) (Fin.last m) b := by
      simp [Matrix.add_apply, Matrix.one_apply, eq_comm]
    rw [this]; exact hb _ _
  · rw [Units.val_mul, hκ, add_mul, one_mul, Matrix.mul_assoc, y.inv_val, mul_one, ← hx]
    rfl

theorem eK_add_eq_of_norm_le (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} (ht1 : ‖t‖ < 1) (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ)
    (hf : ∀ κ ∈ KO v (m + 1), Row v t κ.val → ∀ y, f (κ * y) = f y) {x z : Mx (m + 1) (v.adicCompletion k)} (hz : ‖z‖ ≤ ‖t‖) :
    eK f (x + z) = eK f x := by
  by_cases h : ∃ y ∈ KO v (m + 1), of x = y.val
  · obtain ⟨y, hy, hx⟩ := h
    obtain ⟨κ, hκ, hr, e⟩ := per Bs ht1 hz hy hx
    rw [extendFromIntegralGL_apply_of_mem f (mul_mem hκ hy) e, extendFromIntegralGL_apply_of_mem f hy hx, hf κ hκ hr]
  · push Not at h
    rw [extendFromIntegralGL_eq_zero f h, extendFromIntegralGL_eq_zero f]
    intro y hy hx
    obtain ⟨κ, hκ, -, e⟩ := per Bs ht1 (z := -z) (by rwa [norm_neg]) hy hx
    rw [add_neg_cancel_right] at e
    exact h _ (mul_mem hκ hy) e

theorem eK_TB_eq_comp_mul_right (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) {κ : GL (Fin (m + 1)) (v.adicCompletion k)} (hκ : κ ∈ KO v (m + 1))
    (x : Mx (m + 1) (v.adicCompletion k)) : eK f (RightMulMatrix₂ κ.val x) = eK (fun y => f (y * κ)) x := by
  by_cases h : ∃ y ∈ KO v (m + 1), of x = y.val
  · obtain ⟨y, hy, hx⟩ := h
    rw [extendFromIntegralGL_apply_of_mem _ hy hx, extendFromIntegralGL_apply_of_mem f (mul_mem hy hκ) (x := RightMulMatrix₂ κ.val x) (by simp [RightMulMatrix₂, hx])]
  · push Not at h
    rw [extendFromIntegralGL_eq_zero _ h, extendFromIntegralGL_eq_zero f]
    intro y hy hx
    refine h (y * κ⁻¹) (mul_mem hy (inv_mem hκ)) ?_
    have : of x * κ.val = y.val := by simpa [RightMulMatrix₂] using hx
    rw [Units.val_mul, ← this, Matrix.mul_assoc, Units.mul_inv, mul_one]

theorem exists_mem_of_extendFromIntegralGL_ne_zero (Bs : AdeleComponentProperties k) (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) {x : Mx (m + 1) (v.adicCompletion k)} (h : eK f x ≠ 0) :
    ∃ y ∈ KO v (m + 1), of x = y.val := by
  by_contra h'
  push Not at h'
  exact h (extendFromIntegralGL_eq_zero f h')

theorem norm_le_one_of_eq_integralGL (Bs : AdeleComponentProperties k) {x : Mx (m + 1) (v.adicCompletion k)} {y : GL (Fin (m + 1)) (v.adicCompletion k)} (hy : y ∈ KO v (m + 1))
    (hx : of x = y.val) : ‖x‖ ≤ 1 :=
  (nle x zero_le_one).2 fun a b => by
    have := (norm_entries_le_one_of_mem_integralGL₂ Bs hy a b).1
    rw [← hx] at this
    exact this

theorem row_mul (Bs : AdeleComponentProperties k) {κ : GL (Fin (m + 1)) (v.adicCompletion k)} (hκ : κ ∈ KO v (m + 1)) (z : Mx (m + 1) (v.adicCompletion k)) {c : ℝ} (hc : 0 ≤ c) :
    ‖LastRowAsColumn (RightMulMatrix₂ κ.val z)‖ ≤ c ↔ ‖LastRowAsColumn z‖ ≤ c := by
  have key : ∀ (κ : GL (Fin (m + 1)) (v.adicCompletion k)), κ ∈ KO v (m + 1) → ∀ z : Mx (m + 1) (v.adicCompletion k), ‖LastRowAsColumn z‖ ≤ c → ‖LastRowAsColumn (RightMulMatrix₂ κ.val z)‖ ≤ c := by
    intro κ hκ z hz
    rw [norm_RR_le_iff _ hc] at hz ⊢
    intro b
    have := mul_le Bs (of z) κ.val (Fin.last m) b hc zero_le_one hz (fun i => (norm_entries_le_one_of_mem_integralGL₂ Bs hκ i b).1)
    simpa [RightMulMatrix₂] using this
  refine ⟨fun h => ?_, key κ hκ z⟩
  have := key κ⁻¹ (inv_mem hκ) _ h
  have e : RightMulMatrix₂ (κ⁻¹).val (RightMulMatrix₂ κ.val z) = z := by
    simp [RightMulMatrix₂, Matrix.mul_assoc]
  rwa [e] at this

end GeneralLinearForms.Proofs₂.LocalLevelDrop
