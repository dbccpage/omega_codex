import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Estimates.SchwarzLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ph (H : ℂ → GL (Fin n) 𝕜 → ℂ) (w : List (Fin n × Fin n × Bool)) (g : GL (Fin n) 𝕜) : ℂ → ℂ := fun s => wordDerivative w (H s) g
def WordDerivativeSlope (H : ℂ → GL (Fin n) 𝕜 → ℂ) (w : List (Fin n × Fin n × Bool)) (s : ℂ) (g : GL (Fin n) 𝕜) : ℂ := dslope (ph H w g) 0 s
def coef (y : GL (Fin n) 𝕜) (p : Fin n × Fin n × Bool) : ℂ :=
  ((if p.2.2 then (RCLike.im ((y.val - 1) p.1 p.2.1) : ℝ) else RCLike.re ((y.val - 1) p.1 p.2.1) : ℝ) : ℂ)
def shiftedTorusCharacter (L : List CharacterEntry) (v : Fin n → ℂ) (t : Fin n → 𝕜ˣ) (σ : ℂ) : ℂ :=
  ∏ i : Fin n, ArchimedeanWhittaker.ch ((auxiliaryItem₄ L (σ • v)).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)

theorem exists_PBk_wdk_of_norm_le (k2 : St_k2) {H : ℂ → GL (Fin n) 𝕜 → ℂ} (hH : Hol H) (w : List (Fin n × Fin n × Bool)) (N : ℕ) (R : ℝ) :
    ∃ B, ∀ σ : ℂ, ‖σ‖ ≤ R → PBk N (wordDerivative w (H σ)) B := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R ×ˢ {x : GL (Fin n) 𝕜 | IsUnitaryGL x}) := (isCompact_closedBall 0 R).prod (k2 𝕜 n).1
  have : ∀ w' : List (Fin n × Fin n × Bool), ∃ C, ∀ p ∈ Metric.closedBall (0 : ℂ) R ×ˢ {x : GL (Fin n) 𝕜 | IsUnitaryGL x}, ‖wordDerivative (w' ++ w) (H p.1) p.2‖ ≤ C :=
    fun w' => hK.exists_bound_of_continuousOn (hH (w' ++ w)).2.continuousOn
  choose C hC using this
  refine ⟨∑ w' ∈ (List.finite_length_le (Fin n × Fin n × Bool) N).toFinset, |C w'|, ?_⟩
  intro σ hσ w' hw' x hx
  rw [← wordDeriv_append]
  calc _ ≤ C w' := hC w' (σ, x) ⟨by simpa using hσ, hx⟩
    _ ≤ |C w'| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun w' => |C w'|) (fun _ _ => abs_nonneg _) (by simpa using hw')

theorem continuous_chs (lst : ExponentListShiftRules) (L : List CharacterEntry) (v : Fin n → ℂ) (t : Fin n → 𝕜ˣ) : Continuous (shiftedTorusCharacter L v t) := by
  unfold shiftedTorusCharacter
  refine continuous_finsetProd _ fun i _ => ?_
  simp only [(lst n L _ 0 0 0).2.1 i]
  unfold ArchimedeanWhittaker.ch
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).mul continuous_const

theorem near_shiftList_smul_sum_norm (lst : ExponentListShiftRules) (L : List CharacterEntry) (v : Fin n → ℂ) (R : ℝ) (σ : ℂ) (hσ : ‖σ‖ ≤ R) : IsNearExponentList n L (R * ∑ i, ‖v i‖) (auxiliaryItem₄ L (σ • v)) := by
  intro i hi
  have := (lst n L (σ • v) 0 0 0).2.1 ⟨i, hi⟩
  simp only at this
  rw [this]
  refine ⟨rfl, ?_⟩
  simp only [add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul hσ (Finset.single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _) ((norm_nonneg _).trans hσ)

theorem taylor (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (k2 : St_k2) (k6 : FirstOrderTaylorSmoothNorm) (lst : ExponentListShiftRules) {H : ℂ → GL (Fin n) 𝕜 → ℂ} {L : List CharacterEntry} {v : Fin n → ℂ}
    (hH : Hol H) (hII : ∀ s, H s ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v))) (w : List (Fin n × Fin n × Bool)) (g : GL (Fin n) 𝕜) (R : ℝ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ y : GL (Fin n) 𝕜, (∀ a b, ‖(y.val - 1) a b‖ ≤ δ) → ∀ σ : ℂ, ‖σ‖ ≤ R →
      ‖ph H w (g * y) σ - ph H w g σ - ∑ p, coef y p * ph H (p :: w) g σ‖ ≤ C * (∑ a, ∑ b, ‖(y.val - 1) a b‖) ^ 2 := by
  obtain ⟨A, δ6, hδ, h6⟩ := k6 𝕜 n L (R * ∑ i, ‖v i‖) 0
  obtain ⟨B, hB⟩ := exists_PBk_wdk_of_norm_le k2 hH w 2 R
  have hBn : HasEntriesBoundedBy (∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) g := by
    intro a b
    have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
      (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
    exact ⟨by linarith [norm_nonneg (g.inv a b)], by linarith [norm_nonneg (g.val a b)]⟩
  obtain ⟨y', t', x', hy', hx', hg, _⟩ := (k2 𝕜 n).2.2 g _ hBn
  obtain ⟨X, hX⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn (continuous_chs lst L v t').continuousOn
  refine ⟨X * (A * B), δ6 / (n * n + 1), by positivity, ?_⟩
  intro y hy σ hσ
  set ε := ∑ a, ∑ b, ‖(y.val - 1) a b‖ with hεd
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ δ6 := by
    have h1 : ε ≤ ∑ a : Fin n, ∑ b : Fin n, δ6 / (n * n + 1) := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hy a b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    refine h1.trans ?_
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hent : ∀ a b, ‖(y.val - 1) a b‖ ≤ ε := fun a b =>
    (Finset.single_le_sum (f := fun b => ‖(y.val - 1) a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖(y.val - 1) a b‖) (fun _ _ => by positivity) (Finset.mem_univ a))
  have hf : wordDerivative w (H σ) ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (σ • v)) := (k1d 𝕜 n _ (H σ) (H σ) (hII σ) (hII σ)).2.2.2.1 w
  have hlf : li (y.val - 1) (wordDerivative w (H σ)) ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (σ • v)) := (k1d 𝕜 n _ _ _ hf hf).2.1 _
  have t6 : ‖wordDerivative w (H σ) (x' * y) - wordDerivative w (H σ) x' - li (y.val - 1) (wordDerivative w (H σ)) x'‖ ≤ A * ε ^ 2 * B :=
    h6 _ (near_shiftList_smul_sum_norm lst L v R σ hσ) _ hf B y ε hε0 hε hent (hB σ hσ) [] (by simp) x' hx'
  have l1 : wordDerivative w (H σ) (g * y) = shiftedTorusCharacter L v t' σ * wordDerivative w (H σ) (x' * y) := by
    rw [hg, mul_assoc]; exact hf.2 y' t' _ hy'
  have l2 : wordDerivative w (H σ) g = shiftedTorusCharacter L v t' σ * wordDerivative w (H σ) x' := by
    rw [hg]; exact hf.2 y' t' _ hy'
  have l3 : li (y.val - 1) (wordDerivative w (H σ)) g = shiftedTorusCharacter L v t' σ * li (y.val - 1) (wordDerivative w (H σ)) x' := by
    rw [hg]; exact hlf.2 y' t' _ hy'
  have l4 : ∑ p, coef y p * ph H (p :: w) g σ = li (y.val - 1) (wordDerivative w (H σ)) g := (lieDeriv_eq_sum_basisField k1b hf.1 _ g).symm
  rw [l4, l3]
  unfold ph
  rw [l1, l2, ← mul_sub, ← mul_sub, norm_mul]
  have hX' := hX σ (by simpa using hσ)
  calc _ ≤ X * (A * ε ^ 2 * B) := mul_le_mul hX' t6 (norm_nonneg _) ((norm_nonneg _).trans hX')
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference
