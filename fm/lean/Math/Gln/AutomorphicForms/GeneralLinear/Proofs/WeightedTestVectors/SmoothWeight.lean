import Gln.AutomorphicForms.GeneralLinear.WeightedTestVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.KirillovArchimedean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorSmoothWeight
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.KirillovArchimedeanPlaces

theorem main : St_bas → St_cmp → St_psi → St_mat → St_co1 → St_co2 → WeightedTestVectors.WeightedArchimedeanTestVectors := by
  intro hb hc hp hm h1 h2 k _ _ _ m n X h₀ V φ ε m0 e0 cl iv hφ s
  have h := h₀.le
  have W : ∀ l (h : l < n) ε, 0 < ε → ∃ w ∈ V, IsSmoothVector₃ w ∧ Loc X φ ε fun g y => co X.c 0 w (jE (J X h.le g) * y) := by
    intro l
    induction l with
    | zero => exact fun h ε e0 => ⟨φ, hφ, s, by simp, fun g => .inr ⟨1, 1, 1, fun a => a.elim0, by simpa using e0.le,
        Subsingleton.elim _ _, zero_le_one, by simp⟩⟩
    | succ l ih =>
      intro h ε e0
      obtain ⟨δ, b, τ, -, d0, B, -, -, a⟩ := stepA X hc hm h1 h2 h.le φ e0
      obtain ⟨w, w1, w2, w3⟩ := ih (by omega) δ d0
      obtain ⟨w', c1, c2, c3⟩ := stepB X hb hc hp hm h1 h2 h V cl iv w1 w2 B
      obtain ⟨a1, a2⟩ := a w (iv w w1).1 w3
      have c3 := c3 0 l.succ_pos
      exact ⟨w', c1, c2, fun y hy => (c3 _ y hy).trans (a1 y hy), fun g => (a2 g).imp (fun d y hy => (c3 _ y hy).trans (d y hy))
        fun ⟨u, t, r, d1, d2, d3, d4, d5⟩ => ⟨u, t, r, d1, d2, d3, d4, fun y hy => (c3 _ y hy).trans (d5 y hy)⟩⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  obtain ⟨δ, b, τ, K, d0, B, b0, b1, a⟩ := stepA X hc hm h1 h2 h φ e0
  obtain ⟨w, w1, w2, w3⟩ := W l h δ d0
  obtain ⟨a1, a2⟩ := a w (iv w w1).1 w3
  obtain ⟨v, hv⟩ := SmoothVectorOrbitMap.fam B (smooth_iff_orbit_smooth.1 w2)
  have sm := fun (c : ℂ) w => (rtA k n).sm (c • 1) w fun y => by simp
  refine ⟨fun x => b x • orb w (τ x), ⟨funext hv ▸ v.smooth', B.2.1.smul_right, by simp [b0], fun x => ?_,
    fun N => ⟨pN N w * |K| ^ N, fun x => pN_le_of_norm_translate_difference_le (mul_nonneg (pN_nonneg₂ _ _) (by positivity)) fun y => ?_⟩,
    fun y hy => by simpa using a1 y hy, by simpa only [jJ X hc hm] using a2, fun h' => by
      simpa only [jJ X hc hm] using stepB X hb hc hp hm h1 h2 h' V cl iv w1 w2 B⟩, fun ρ hρ => ?_⟩
  · rcases b1 x with c | ⟨-, c, c1, -⟩
    · rw [c, zero_smul, ← zero_smul ℂ w]; exact ⟨V.smul_mem _ w1, (sm 0 w w2).1⟩
    · rw [c1, show orb w _ = _ from SmoothVectorOrbitMap.orb_unit (pE k n) w _]
      exact ⟨V.smul_mem _ ((iv w w1).2 c), (sm _ _ (smooth_iff_orbit_smooth.2 ((smooth_iff_orbit_smooth.1 w2).tr c))).1⟩
  · have := pN_nonneg₂ N w
    rcases b1 x with c | ⟨c0, c, c1, c2⟩
    · rw [c, zero_smul, map_zero, norm_zero]; positivity
    · rw [c1, show orb w _ = _ from SmoothVectorOrbitMap.orb_unit (pE k n) w _, map_smul, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) c0).trans ((norm_difference_pow_translate_le_of_smooth w2 N c y).trans ?_)
      gcongr
      exact c2.trans (le_abs_self K)
  · obtain ⟨w', c1, c2, c3⟩ := stepB X hb hc hp hm h1 h2 h₀ V cl iv w1 w2 (b := fun x => ρ x * b x)
      ⟨hρ.mul B.1, B.2.1.mul_left, fun x hx => B.2.2 x (tsupport_mul_subset_right hx)⟩
    refine ⟨w', c1, c2, fun p hp' g y hy => ?_⟩
    obtain ⟨T, -, hT⟩ := (h1 k n X.c).clm p
    rw [jJ X hc hm, c3 p hp' g y hy, ← hT, ← hT, mul_smul, map_smul]; rfl

end GeneralLinearForms.Proofs₂.TestVectorSmoothWeight
