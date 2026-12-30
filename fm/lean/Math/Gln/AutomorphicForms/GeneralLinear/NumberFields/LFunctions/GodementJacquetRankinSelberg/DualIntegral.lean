import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.DualTransform

open Matrix MeasureTheory Filter
open scoped Classical Topology

namespace WeightedShifting
open DualTransformRankin

theorem s_dual (h1 : St_basic) (h2 : TestFunctionProperties) (h5 : St_transform) (h6 : St_box) (h8 : St_rows) : St_dual := by
  intro F _ _ _ _ _ μ ψ δ n H hn h2n t ht Φ hΦ
  have B : Basic n μ ψ δ := h1 F μ ψ δ n H hn
  have B' : Basic n μ ψ⁻¹ δ := h1 F μ ψ⁻¹ δ n B.inv hn
  have := H.haarMat n
  obtain ⟨ν, L, hν, hL⟩ := h8 F μ ψ δ n H hn h2n t ht Φ hΦ
  obtain ⟨t', ⟨m, m'⟩, ht'⟩ := (((B.moves ν.support id (fun h hh => by simp [hν h hh]) ht.1).and
    (B'.moves ν.support sharp (fun h hh => by simp [det_sharp, hν h hh]) ht.1)).and eventually_Ioo).exists
  obtain ⟨ε, hε, b⟩ := h6 F μ ψ δ n H hn 0 h2n t' ht'
  obtain ⟨ε', hε', b'⟩ := h6 F μ ψ⁻¹ δ n B.inv hn (n - 2) (by omega) t' ht'
  obtain ⟨e, he⟩ := H.exists_small (lt_min hε hε')
  obtain ⟨L₁, b⟩ := b e (he.le.trans (min_le_left _ _))
  obtain ⟨_, b'⟩ := b' e (he.le.trans (min_le_right _ _))
  obtain ⟨t0, tr⟩ := h5 F μ ψ δ n H hn e 0 (n - 2) (by omega)
  obtain ⟨R, -, hR⟩ := ((h2 F μ ψ δ n H hn).inversion Φ hΦ).1.bounded
  obtain ⟨R', R1, hR'⟩ := (h5 F μ ψ⁻¹ δ n B.inv hn e (n - 2) 0 (by omega)).1.bounded
  refine ⟨ν, hν, fun W hW => ?_, fun W hW => ?_⟩
  · have := rankin_act 0 ν id W fun k hk => (b _ (.inl fun L => m L W (hW L) k hk)).1
    rw [Finsupp.mapDomain_id] at this
    rw [this, hL W (hW L)]; rfl
  obtain ⟨f, fi, fe, fp⟩ := exists_cut H B (max L L₁) (max R (∑ h ∈ ν.support, R' * ‖sharp h‖)) ht.2 (hW _)
  have w k hk := b' _ (.inl fun L => m' L W (hW L) k hk)
  have e1 : zeta μ (transform μ ψ Φ ∘ turn) W = zeta μ (transform μ ψ Φ ∘ turn) f := integral_congr_ae (.of_forall fun x => by
    by_cases h : transform μ ψ Φ (turn x) = 0
    · simp [h]
    · simp only [fe x (((norm_le_turn x).trans (hR _ h)).trans (le_max_left _ _))])
  rw [e1, zeta_transform H (hΦ.continuous.integrable_of_hasCompactSupport hΦ.2) fi, hL _ (fp.mono (le_max_left _ _) le_rfl),
    rankin_act _ ν sharp W fun k hk => (w k hk).1]
  refine Finset.sum_congr rfl fun k hk => congrArg _ ?_
  have i : Integrable (right (sharp k) f) (mat μ n) := (B.right (by simp [det_sharp, hν k hk])).integrable_comp_of_integrable fi
  rw [← (w k hk).2, ← (b (right k _) (.inr ⟨rfl, m L₁ _ (fp.mono (le_max_right _ _) le_rfl) k hk⟩)).2, right_transform B f (hν k hk),
    ← zeta_transform H (t0.continuous.integrable_of_hasCompactSupport t0.2) i, tr]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h : box ψ⁻¹ δ e n (n - 2) x = 0
  · simp [h]
  · simp only [right]
    rw [fe]
    refine (B.norm _ _).trans (le_max_of_le_right ((mul_le_mul_of_nonneg_right (hR' x h) (norm_nonneg _)).trans ?_))
    exact Finset.single_le_sum (f := fun h => R' * ‖sharp h‖) (fun _ _ => by positivity) hk

end WeightedShifting
