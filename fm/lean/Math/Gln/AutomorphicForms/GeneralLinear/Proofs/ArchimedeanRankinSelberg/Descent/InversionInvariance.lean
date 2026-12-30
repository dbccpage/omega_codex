import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Descent
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Convolution.FunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TateIntegrals.RankOneMatrixForm
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Convolution.Integrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentLeftSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜]

lemma exists_entryBound_mul_right {n : ℕ} (c : GL (Fin n) 𝕜) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (y : GL (Fin n) 𝕜) (C : ℝ), 0 ≤ C → HasEntriesBoundedBy C y → HasEntriesBoundedBy (C * M) (y * c) := by
  refine ⟨1 + ∑ a, ∑ b, (‖c.val a b‖ + ‖c.inv a b‖), ?_, ?_⟩
  · have : 0 ≤ ∑ a, ∑ b, (‖c.val a b‖ + ‖c.inv a b‖) := by positivity
    linarith
  intro y C hC hy a b
  have e1 : ∀ k b, ‖c.val k b‖ ≤ ∑ b, (‖c.val k b‖ + ‖c.inv k b‖) := fun k b =>
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) (Finset.single_le_sum (f := fun b => ‖c.val k b‖ + ‖c.inv k b‖) (fun _ _ => by positivity) (Finset.mem_univ b))
  have e2 : ∀ a k, ‖c.inv a k‖ ≤ ‖c.val a k‖ + ‖c.inv a k‖ := fun a k => le_add_of_nonneg_left (norm_nonneg _)
  constructor
  · have : (y * c).val a b = ∑ k, y.val a k * c.val k b := by simp [Matrix.mul_apply]
    rw [this]
    calc ‖∑ k, y.val a k * c.val k b‖ ≤ ∑ k, ‖y.val a k * c.val k b‖ := norm_sum_le _ _
      _ ≤ ∑ k, C * ∑ b, (‖c.val k b‖ + ‖c.inv k b‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hy a k).1 (e1 k b) (norm_nonneg _) hC
      _ = C * ∑ k, ∑ b, (‖c.val k b‖ + ‖c.inv k b‖) := by rw [Finset.mul_sum]
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hC; linarith
  · have : (y * c).inv a b = ∑ k, c.inv a k * y.inv k b := by
      show ((y * c)⁻¹).val a b = _
      rw [_root_.mul_inv_rev]; simp [Matrix.mul_apply]
    rw [this]
    calc ‖∑ k, c.inv a k * y.inv k b‖ ≤ ∑ k, ‖c.inv a k * y.inv k b‖ := norm_sum_le _ _
      _ ≤ ∑ k, C * (‖c.val a k‖ + ‖c.inv a k‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul (hy k b).2 (e2 a k) (norm_nonneg _) hC
      _ = C * ∑ k, (‖c.val a k‖ + ‖c.inv a k‖) := by rw [Finset.mul_sum]
      _ ≤ C * ∑ a, ∑ k, (‖c.val a k‖ + ‖c.inv a k‖) := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact Finset.single_le_sum (f := fun a => ∑ k, (‖c.val a k‖ + ‖c.inv a k‖)) (fun _ _ => by positivity) (Finset.mem_univ a)
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hC; linarith

lemma lg_mul_right {n m : ℕ} (F : GL (Fin n) 𝕜 → ℂ) (hF : LG (MonoidHom.id _) F) (j : GL (Fin m) 𝕜 →* GL (Fin n) 𝕜) (hjc : Continuous j)
    (hjb : ∀ x (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C x → HasEntriesBoundedBy C (j x)) (c : GL (Fin n) 𝕜) : LG j (fun y => F (y * c)) := by
  obtain ⟨r, h⟩ := hF
  refine ⟨r, fun g' => ?_⟩
  obtain ⟨hc, B, hB⟩ := h g'
  obtain ⟨M, hM, hb⟩ := exists_entryBound_mul_right c
  refine ⟨?_, B * M ^ r, fun x C hC hx => ?_⟩
  · have := hc.comp (hjc.mul (continuous_const (y := c)))
    refine this.congr fun x => ?_
    simp [mul_assoc]
  · have h1 := hB (j x * c) (C * M) (by nlinarith) (hb _ C (by linarith) (hjb x C hC hx))
    simp only [MonoidHom.id_apply] at h1
    show ‖F (g' * j x * c)‖ ≤ _
    rw [mul_assoc g']
    calc _ ≤ _ := h1
      _ = _ := by rw [mul_pow]; ring

def jl (i l : ℕ) : GL (Fin l) 𝕜 →* GL (Fin (i + l)) 𝕜 := MonoidHom.mk' (fun h => bl 1 h) (fun a b => by
  ext1; simp [bl, fromBlocks_multiply])

lemma jl_eq_bl_one (i l : ℕ) (h : GL (Fin l) 𝕜) : jl i l h = bl 1 h := rfl

lemma continuous_jl (i l : ℕ) : Continuous (jl (𝕜 := 𝕜) i l) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun h : GL (Fin l) 𝕜 => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : GL (Fin i) 𝕜).val 0 0 h.val)
    exact (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const Units.continuous_val).matrix_reindex _ _
  · show Continuous fun h : GL (Fin l) 𝕜 => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : GL (Fin i) 𝕜).inv 0 0 h.inv)
    exact (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const Units.continuous_coe_inv).matrix_reindex _ _

lemma bn_jl_of_bn (i l : ℕ) (x : GL (Fin l) 𝕜) (C : ℝ) (hC : 1 ≤ C) (hx : HasEntriesBoundedBy C x) : HasEntriesBoundedBy C (jl i l x) := by
  intro a b
  have o : ∀ p q : Fin i, ‖(1 : Matrix (Fin i) (Fin i) 𝕜) p q‖ ≤ C := fun p q => by
    rw [Matrix.one_apply]; split_ifs <;> simp <;> linarith
  constructor
  · show ‖reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : GL (Fin i) 𝕜).val 0 0 x.val) a b‖ ≤ C
    rw [reindex_apply, submatrix_apply]
    rcases finSumFinEquiv.symm a with p | p <;> rcases finSumFinEquiv.symm b with q | q
    · simpa using o p q
    · simp; linarith
    · simp; linarith
    · simpa using (hx p q).1
  · show ‖reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : GL (Fin i) 𝕜).inv 0 0 x.inv) a b‖ ≤ C
    rw [reindex_apply, submatrix_apply]
    rcases finSumFinEquiv.symm a with p | p <;> rcases finSumFinEquiv.symm b with q | q
    · simpa using o p q
    · simp; linarith
    · simp; linarith
    · simpa using (hx p q).2

lemma IU_comp_inv (hhu : UnitsIntegralIsHaar) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (f : 𝕜ˣ → ℂ) :
    UnitsIntegral μ (fun u => f u⁻¹) = UnitsIntegral μ f ∧ (IUc μ f → IUc μ (fun u => f u⁻¹)) := by
  obtain ⟨hB, ν, hν, H⟩ := hhu 𝕜 μ hμ
  constructor
  · rw [(H _).2, (H _).2]; exact integral_inv_eq_self f ν
  · intro h; rw [(H _).1] at h ⊢; exact h.comp_inv

end GeneralLinearForms.Proofs₂.DescentLeftSide
