import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.TorusConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TranslatesOfBigCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_mul uni_inv diagonalGL_map_mul diagonal_inv_mul_mul_diagonal_apply)
open GeneralLinearForms.Proofs₂.LongWeylElement (conj_apply longWeylElement_mul_self uni_one)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def sz (y : GL (Fin n) (v.adicCompletion k)) : ℝ := ∑ a, ∑ b, ‖y.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖

theorem sz_cont : Continuous (sz (v := v) (n := n)) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ((Units.continuous_val.matrix_elem a b).sub continuous_const).norm

theorem sz_le (y : GL (Fin n) (v.adicCompletion k)) {a b : Fin n} (h : a ≠ b) : ‖y.val a b‖ ≤ sz y := by
  have e : ‖y.val a b‖ = ‖y.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ := by rw [one_apply_ne h, sub_zero]
  rw [e]
  exact (Finset.single_le_sum (f := fun b => ‖y.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖y.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))

theorem sz_one : sz (1 : GL (Fin n) (v.adicCompletion k)) = 0 := by simp [sz]

theorem ex_s (δ : ℝ) (hδ : 0 < δ) : ∃ s : Fin n → (v.adicCompletion k)ˣ, ∀ a b, a < b → ‖(((s⁻¹ a)⁻¹ * s⁻¹ b : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ≤ δ := by
  obtain ⟨τ, h0, hτ⟩ := GeneralLinearForms.Proofs₂.SupportCuttingStep.small v (min δ 1) (lt_min hδ one_pos)
  refine ⟨fun a => (Units.mk0 τ h0 ^ a.val)⁻¹, fun a b hab => ?_⟩
  simp only [Pi.inv_apply, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0, norm_mul, norm_inv, norm_pow]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.1 hab)
  have hp : 0 < ‖τ‖ := norm_pos_iff.2 h0
  rw [hd, add_assoc, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne'), pow_succ]
  calc ‖τ‖ ^ d * ‖τ‖ ≤ 1 * ‖τ‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le (hτ.le.trans (min_le_right _ _))) hp.le
    _ ≤ δ := by rw [one_mul]; exact hτ.le.trans (min_le_left _ _)

theorem ex_B (s : Fin n → (v.adicCompletion k)ˣ) : ∃ B : ℝ, 0 < B ∧ ∀ a b, ‖(((s a)⁻¹ * s b : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ≤ B := by
  refine ⟨(∑ a, ∑ b, ‖(((s a)⁻¹ * s b : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖) + 1, by positivity, fun a b => ?_⟩
  have := (Finset.single_le_sum (f := fun b => ‖(((s a)⁻¹ * s b : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖(((s a)⁻¹ * s b : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
  linarith

theorem act_sum {H ι : Type} [Group H] (s : Finset ι) (y : ι → H) (w : ι → ℂ) (F : H → ℂ) (g : H) :
    act (∑ i ∈ s, Finsupp.single (y i) (w i)) F g = ∑ i ∈ s, w i * F (g * y i) := by
  unfold act
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (zero_mul _)

theorem sandwich {U U₁ : Subgroup (GL (Fin n) (v.adicCompletion k))} {t₁ : v.adicCompletion k} (ht₁ : t₁ ≠ 0) (hU₁ : IsUnipotentCongruenceSubgroup v t₁ U₁) (hu : ∀ y ∈ U, Uni y)
    (hc : IsCompact (U : Set (GL (Fin n) (v.adicCompletion k)))) {t : v.adicCompletion k} (ht : t ≠ 0) (ho : ∀ y, Uni y → (∀ a b, a ≠ b → ‖y.val a b‖ ≤ ‖t‖) → y ∈ U) :
    ∃ (s : Fin n → (v.adicCompletion k)ˣ) (ε : ℝ), 0 < ε ∧ (∀ u, cj s u ∈ U → u ∈ U₁) ∧ ∀ y ∈ U₁, sz y < ε → cj s y ∈ U := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn sz_cont.continuousOn
  have hp : 0 < ‖t₁‖ := norm_pos_iff.2 ht₁
  obtain ⟨s, hs⟩ := ex_s (v := v) (n := n) (‖t₁‖ / (|C| + 1)) (by positivity)
  obtain ⟨B, hB, hsB⟩ := ex_B s
  refine ⟨s, ‖t‖ / B, div_pos (norm_pos_iff.2 ht) hB, fun u hu' => ?_, fun y hy hlt => ?_⟩
  · have hU' := torusConj_unipotent s⁻¹ (hu _ hu')
    rw [torusConj_inv_torusConj] at hU'
    refine (hU₁ u).2 ⟨hU', fun a b hab => ?_⟩
    rcases lt_or_gt_of_ne hab with h | h
    · rw [← torusConj_inv_torusConj s u, torusConj_apply, norm_mul]
      have h1 : ‖(cj s u).val a b‖ ≤ |C| + 1 := by
        have := hC _ hu'
        have h2 := sz_le (cj s u) hab
        have h3 := le_abs_self C
        have h4 := le_abs_self (sz (cj s u))
        rw [Real.norm_eq_abs] at this
        linarith
      calc _ ≤ ‖t₁‖ / (|C| + 1) * (|C| + 1) := mul_le_mul (hs a b h) h1 (norm_nonneg _) (by positivity)
        _ = ‖t₁‖ := div_mul_cancel₀ _ (by positivity)
    · rw [hU' a b h.le, if_neg hab, norm_zero]; exact hp.le
  · have hy1 := ((hU₁ y).1 hy).1
    refine ho _ (torusConj_unipotent s hy1) fun a b hab => ?_
    rw [torusConj_apply, norm_mul]
    calc _ ≤ B * (‖t‖ / B) := mul_le_mul (hsB a b) ((sz_le y hab).trans hlt.le) (norm_nonneg _) hB.le
      _ = ‖t‖ := mul_div_cancel₀ _ hB.ne'
end GeneralLinearForms.Proofs₂.TranslatesOfBigCell
