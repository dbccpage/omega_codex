import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.SuperdiagonalContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

def vv (n : ℕ) : Fin n → ℂ := fun i => -(i.val : ℂ)
def vt (m : ℕ) : Fin m → ℂ := fun i => -((i.val : ℂ) + 1)

theorem shl_cons_eq (x₁ : CharacterEntry) (X : List CharacterEntry) (s : ℂ) : auxiliaryItem₄ (n := m + 1) (x₁ :: X) (s • vv (m + 1)) = x₁ :: auxiliaryItem₄ (n := m) X (s • vt m) := by
  unfold auxiliaryItem₄; rw [List.ofFn_succ]
  congr 1
  · simp [vv]
  · congr 1; funext i; simp [vv, vt]

theorem pw (L : List CharacterEntry) : ∃ D : ℝ, ∀ s : ℂ, D < s.re → (auxiliaryItem₄ (n := n) L (s • vv n)).Pairwise (fun x y => y.2.re < x.2.re) := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n, |(L.getD j 0).2.re - (L.getD i 0).2.re|, fun s hs => ?_⟩
  unfold auxiliaryItem₄; rw [List.pairwise_ofFn]
  intro i j hij
  have h1 : |(L.getD j 0).2.re - (L.getD i 0).2.re| ≤ ∑ i : Fin n, ∑ j : Fin n, |(L.getD j 0).2.re - (L.getD i 0).2.re| :=
    le_trans (Finset.single_le_sum (f := fun j : Fin n => |(L.getD j 0).2.re - (L.getD i 0).2.re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun i : Fin n => ∑ j : Fin n, |(L.getD j 0).2.re - (L.getD i 0).2.re|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have h2 := le_abs_self ((L.getD j 0).2.re - (L.getD i 0).2.re)
  have h3 : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Fin.lt_def.1 hij
  have h4 : 0 ≤ |(L.getD j 0).2.re - (L.getD i 0).2.re| := abs_nonneg _
  simp only [vv, Pi.smul_apply, smul_eq_mul, add_re, mul_re, neg_re, natCast_re, neg_im, natCast_im, neg_zero, mul_zero, sub_zero]
  nlinarith

theorem exists_entry_bound_matrix (g : GL (Fin n) 𝕜) : ∃ C, HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), fun a b => ?_⟩
  have : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    le_trans (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b))
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a))
  exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) this, le_trans (le_add_of_nonneg_left (norm_nonneg _)) this⟩

theorem Car_of_eq_mul_torus_factor (k2 : St_k2) (S : Set (Fin m → 𝕜)) (F G : GL (Fin (m + 1)) 𝕜 → ℂ) (hF : IsSupportedInCellOver S F) (u : (Fin (m + 1) → 𝕜ˣ) → ℂ)
    (h : ∀ (y : GL (Fin (m + 1)) 𝕜) t o, Uni y → IsUnitaryGL o → G (y * dg t * o) = F (y * dg t * o) * u t) : IsSupportedInCellOver S G := by
  intro g hg
  obtain ⟨C, hC⟩ := exists_entry_bound_matrix g
  obtain ⟨y, t, o, hy, ho, e, _⟩ := (k2 𝕜 (m + 1)).2.2 g C hC
  refine hF g fun h0 => hg ?_
  rw [e, h y t o hy ho, ← e, h0, zero_mul]

theorem exists_PBk_on_ball (k2 : St_k2) (F : ℂ → GL (Fin n) 𝕜 → ℂ) (hF : Hol F) (N : ℕ) (s₀ : ℂ) : ∃ B, ∀ s ∈ Metric.ball s₀ 1, PBk N (F s) B := by
  have hK : IsCompact (Metric.closedBall s₀ 1 ×ˢ {x : GL (Fin n) 𝕜 | IsUnitaryGL x}) := (isCompact_closedBall s₀ 1).prod (k2 𝕜 n).1
  have : ∀ w : List (Fin n × Fin n × Bool), ∃ C, ∀ p ∈ Metric.closedBall s₀ 1 ×ˢ {x : GL (Fin n) 𝕜 | IsUnitaryGL x}, ‖wordDerivative w (F p.1) p.2‖ ≤ C :=
    fun w => hK.exists_bound_of_continuousOn (hF w).2.continuousOn
  choose C hC using this
  have fin : {w : List (Fin n × Fin n × Bool) | w.length ≤ N}.Finite := List.finite_length_le _ _
  refine ⟨∑ w ∈ fin.toFinset, |C w|, fun s hs w hw x hx => ?_⟩
  refine le_trans (hC w (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩) (le_trans (le_abs_self _) ?_)
  exact Finset.single_le_sum (f := fun w => |C w|) (fun _ _ => abs_nonneg _) (fin.mem_toFinset.2 hw)

theorem near_shiftExponents_of_norm_le (lst : ExponentListShiftRules) (L : List CharacterEntry) (z : Fin n → ℂ) (R : ℝ) (hz : ‖z‖ ≤ R) : IsNearExponentList n L R (auxiliaryItem₄ L z) := by
  intro i hi
  have := (lst n L z z 0 0).2.1 ⟨i, hi⟩
  simp only at this
  rw [this]
  exact ⟨rfl, by simpa using le_trans (norm_le_pi_norm z ⟨i, hi⟩) hz⟩

end GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
