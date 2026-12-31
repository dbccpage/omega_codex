import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.DecayWeight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.ConvolutionRealPlace (un toUnit_val_of_isUnit continuousOn_toUnit isOpen_U ent_le exists_one_le_entryBound₂ smooth_zero_function wd_cons wd_smul smooth_smul_function smooth_wordDeriv_forall cont_wd
  wd_zero smooth_smul_add₂ wd_add smooth_rightTranslate₃)

variable {n : ℕ}

theorem UB_of_le {r N N' : ℕ} {B : ℝ} {Φ : GL (Fin n) ℝ → ℂ} (h : HasDerivativeGrowthBound r N B Φ) (hN : N' ≤ N) : HasDerivativeGrowthBound r N' B Φ :=
  fun w hw => h w (hw.trans hN)

section r1
variable (h1 : ConverseTheoremPreliminaries.St_r1)
include h1

theorem smo_sum_and_wd_sum {ι : Type} (s : Finset ι) (G : ι → GL (Fin n) ℝ → ℂ) (hG : ∀ i, IsSmoothOnRealGroup (G i)) :
    IsSmoothOnRealGroup (∑ i ∈ s, G i) ∧ ∀ w, wd w (∑ i ∈ s, G i) = ∑ i ∈ s, wd w (G i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨smooth_zero_function, fun w => wd_zero h1 w⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have e : G i + ∑ j ∈ s, G j = (1 : ℂ) • G i + ∑ j ∈ s, G j := by rw [one_smul]
    refine ⟨e ▸ smooth_smul_add₂ h1 (hG i) ih.1 1, fun w => ?_⟩
    rw [e, wd_add h1 (hG i) ih.1, one_smul, ih.2, Finset.sum_insert hi]

theorem norm_wd_mul_right_le {y : GL (Fin n) ℝ} {Cy : ℝ} (hy : HasEntriesBoundedBy Cy y) {r : ℕ} :
    ∀ w : List (Fin n × Fin n), ∀ f, IsSmoothOnRealGroup f → ∀ B, HasDerivativeGrowthBound r w.length B f → ∀ g (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g →
      ‖wd w (fun x => f (x * y)) g‖ ≤ ((n : ℝ) ^ 2 * Cy ^ 2) ^ w.length * (B * (max 1 (n * Cy) * C) ^ r) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro f hf B hB g C hC hg
    have hb := bn_mul_of_bn_of_bn hg hy
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    have hle : (n : ℝ) * C * Cy ≤ max 1 (n * Cy) * C := by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hC0
    have h1C : 1 ≤ max 1 (n * Cy) * C := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hC
    have := hB [] le_rfl (g * y) _ h1C (bn_real_of_le hb hle)
    rw [List.length_nil, pow_zero, one_mul]; exact this
  | append_singleton w₀ p ih =>
    intro f hf B hB g C hC hg
    have hlen : (w₀ ++ [p]).length = w₀.length + 1 := by simp
    have hB' : HasDerivativeGrowthBound r (1 + w₀.length) B f := by rw [hlen, add_comm] at hB; exact hB
    have hform := ((h1 n f hf).2.2.2.1 p).2.2 y
    set cf : Fin n × Fin n → ℂ := fun q => ((y.inv q.1 p.1 * y.val p.2 q.2 : ℝ) : ℂ)
    have e1 : wd [p] (fun x => f (x * y)) = ∑ q : Fin n × Fin n, cf q • fun x => wd [q] f (x * y) := by
      funext x
      rw [hform x, Finset.sum_apply, ← Finset.univ_product_univ, Finset.sum_product]
      simp only [Pi.smul_apply, smul_eq_mul, cf]
    have hsm : ∀ q : Fin n × Fin n, IsSmoothOnRealGroup (cf q • fun x => wd [q] f (x * y)) :=
      fun q => smooth_smul_function h1 (smooth_rightTranslate₃ h1 (smooth_wordDeriv_forall h1 hf [q]) y) _
    rw [wd_append, e1, (smo_sum_and_wd_sum h1 _ _ hsm).2, Finset.sum_apply]
    have hcf : ∀ q, ‖cf q‖ ≤ Cy ^ 2 := fun q => by
      simp only [cf, Complex.norm_real, norm_mul]
      rw [sq]; exact mul_le_mul (hy _ _).2 (hy _ _).1 (norm_nonneg _) ((norm_nonneg _).trans (hy p.2 q.2).1)
    calc ‖∑ q, wd w₀ (cf q • fun x => wd [q] f (x * y)) g‖
        ≤ ∑ q : Fin n × Fin n, Cy ^ 2 * (((n : ℝ) ^ 2 * Cy ^ 2) ^ w₀.length * (B * (max 1 (n * Cy) * C) ^ r)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [wd_smul h1 (smooth_rightTranslate₃ h1 (smooth_wordDeriv_forall h1 hf [q]) y), Pi.smul_apply, smul_eq_mul, norm_mul]
          exact mul_le_mul (hcf q) (ih _ (smooth_wordDeriv_forall h1 hf [q]) B (UB_wd_of_length_le hB' le_rfl) g C hC hg) (norm_nonneg _) (sq_nonneg _)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, hlen, pow_succ]
          push_cast; ring

theorem UM_right_translate {r : ℕ} {Φ : GL (Fin n) ℝ → ℂ} (hΦ : HasUniformModerateGrowth₂ r Φ) (y : GL (Fin n) ℝ) : HasUniformModerateGrowth₂ r fun g => Φ (g * y) := by
  refine ⟨smooth_rightTranslate₃ h1 hΦ.1 y, fun N => ?_⟩
  obtain ⟨B, hB⟩ := hΦ.2 N
  obtain ⟨Cy, -, hCy⟩ := exists_one_le_entryBound₂ y
  set K : ℝ := (n : ℝ) ^ 2 * Cy ^ 2
  set X : ℝ := max 1 (n * Cy)
  refine ⟨max 1 K ^ N * (max B 0 * X ^ r), fun w hw g C hC hg => ?_⟩
  have h := norm_wd_mul_right_le h1 hCy w Φ hΦ.1 B (UB_of_le hB hw) g C hC hg
  have hX : 0 ≤ X := zero_le_one.trans (le_max_left _ _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hK : 0 ≤ K := by positivity
  refine h.trans ?_
  calc K ^ w.length * (B * (X * C) ^ r) = K ^ w.length * (B * (X ^ r * C ^ r)) := by ring
    _ ≤ K ^ w.length * (max B 0 * (X ^ r * C ^ r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    _ ≤ max 1 K ^ N * (max B 0 * (X ^ r * C ^ r)) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (le_max_right _ _) (by positivity))
        exact (pow_le_pow_left₀ hK (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hw)
    _ = max 1 K ^ N * (max B 0 * X ^ r) * C ^ r := by ring

end r1

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
