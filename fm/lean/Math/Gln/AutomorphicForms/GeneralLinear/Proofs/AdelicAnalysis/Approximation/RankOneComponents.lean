import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.WeakAdditive

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicWeakApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.TwistCentralCharacter
variable {k : Type} [Field k] [NumberField k]

def ph (χ : (Ad k)ˣ →* ℂ) : G k 1 →* ℂ := χ.comp GeneralLinearGroup.det

theorem character_finiteEmbedding_rank_one_eq_one (χ : (Ad k)ˣ →* ℂ) (v : Pl k) (h : IsUnramifiedWithValueAt χ v 1) (y : GL (Fin 1) (v.adicCompletion k)) : ph χ (finitePlaceEmbedding v y) = 1 := by
  have h0 : Valued.v (GeneralLinearGroup.det y).val ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (GeneralLinearGroup.det y).ne_zero
  have := h (GeneralLinearGroup.det y) (-(WithZero.log (Valued.v (GeneralLinearGroup.det y).val))) (by
    rw [neg_neg, WithZero.exp_log h0])
  rw [dia_one_det_eq_self, _root_.one_zpow] at this
  exact this

theorem fin_supp (hc : AdelicGLComponentProperties k 1) (χ : (Ad k)ˣ →* ℂ) (T : Finset (Pl k)) :
    (∀ v ∈ T, ∀ y, ph χ (finitePlaceEmbedding v y) = 1) → ∀ b : G k 1, glInfiniteComponent b = 1 → (∀ v ∉ T, gv v b = 1) → ph χ b = 1 := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ b h1 h2
    have : b = 1 := hc.ext b 1 (by rw [h1, map_one]) (fun v => by rw [h2 v (by simp), map_one])
    rw [this, map_one]
  | insert v T hv ih =>
    intro hT b h1 h2
    have hb : b = finitePlaceEmbedding v (gv v b) * ((finitePlaceEmbedding v (gv v b))⁻¹ * b) := by group
    rw [hb, map_mul, hT v (by simp), one_mul]
    refine ih (fun w hw => hT w (by simp [hw])) _ ?_ fun w hw => ?_
    · rw [map_mul, map_inv, (hc.jF v _).1, h1]; simp
    · by_cases e : w = v
      · subst e; rw [map_mul, map_inv, (hc.jF w _).2.1]; simp
      · rw [map_mul, map_inv, (hc.jF v _).2.2 w e, h2 w (by simp [e, hw])]; simp

theorem unit_ae (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) : ∀ᶠ v in cofinite, ‖pv v a.val‖ = 1 := by
  filter_upwards [hb.ae a.val, hb.ae (a⁻¹).val] with v h1 h2
  have h3 : ‖pv v a.val‖ * ‖pv v (a⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (pv v a.val), norm_nonneg (pv v (a⁻¹).val)]

theorem ko1 (hc : AdelicGLComponentProperties k 1) (v : Pl k) (y : GL (Fin 1) (v.adicCompletion k)) (h : ‖y.val 0 0‖ = 1) : y ∈ KO v 1 := by
  rw [hc.ko]
  intro a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  have h1 : y.val 0 0 * y.inv 0 0 = 1 := by
    have := congrFun (congrFun y.val_inv 0) 0
    simpa [Matrix.mul_apply] using this
  have h2 := congrArg norm h1
  rw [norm_mul, h, one_mul, norm_one] at h2
  exact ⟨h.le, h2.le⟩

theorem norm_matrix_fin_one {α : Type} [SeminormedAddCommGroup α] (A : Matrix (Fin 1) (Fin 1) α) : ‖A‖ = ‖A 0 0‖ := by
  simp [linfty_opNorm_def]

theorem pos_lb {ι : Type} (S : Finset ι) (f : ι → ℝ) (h : ∀ v ∈ S, 0 < f v) : ∃ c : ℝ, 0 < c ∧ ∀ v ∈ S, c ≤ f v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert v T hv ih =>
    obtain ⟨c, hc, h1⟩ := ih fun w hw => h w (by simp [hw])
    refine ⟨min c (f v), lt_min hc (h v (by simp)), fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h1 w hw)

theorem localPart_diagOne_apply (v : Pl k) (a : (Ad k)ˣ) : (gv v (blockScalarDiagonal 1 a : G k 1)).val 0 0 = pv v a.val := by
  simp [gv, blockScalarDiagonal]

theorem infinitePart_diagOne_apply (a : (Ad k)ˣ) : (glInfiniteComponent (blockScalarDiagonal 1 a : G k 1)).val 0 0 = pinf a.val := by
  simp [glInfiniteComponent, blockScalarDiagonal]

end GeneralLinearForms.Proofs₂.AdelicWeakApproximation
