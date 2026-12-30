import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.DifferentiationUnderIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MatrixBlockEmbedding (up_entry up_up up_col col_entry)
open GeneralLinearForms.Proofs₂.MatrixMapContinuity (cont_col cont_up)

variable {n l : ℕ}

variable {F : (Fin l → ℝ) → ℂ} {Ψ : GL (Fin n) ℝ → ℂ}

def innerDiagonalDerivative (hln : l < n) (F : (Fin l → ℝ) → ℂ) (Ψ : GL (Fin n) ℝ → ℂ) (b : Fin l) (x y : Fin l → ℝ) : ℂ :=
  inn l (F1 F b) Ψ x y 1 + ∑ c : Fin l, inn l (RowEntryMultiple F c b) (wd [(Fin.castLE hln.le c, ⟨l, hln⟩)] Ψ) x y 1

def P0 (n : ℕ) (hl : 0 < l) (hn : l ≤ n) (F : (Fin l → ℝ) → ℂ) (Ψ : GL (Fin n) ℝ → ℂ) (x y : Fin l → ℝ) (b : Fin l)
    (u : ℝ) (ξ : Fin l → ℝ) : ℂ := tg n hl hn F Ψ (x + u • Pi.single b 1) (y + u • Pi.single b 1) ξ
def P1 (n : ℕ) (hl : 0 < l) (hn : l ≤ n) (hln : l < n) (F : (Fin l → ℝ) → ℂ) (Ψ : GL (Fin n) ℝ → ℂ) (x y : Fin l → ℝ) (b : Fin l)
    (u : ℝ) (ξ : Fin l → ℝ) : ℂ := tg' n hl hn hln F Ψ b (x + u • Pi.single b 1) (y + u • Pi.single b 1) ξ

theorem p_int (hl : 0 < l) (hn : l ≤ n) (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hF : Bump l F) (x y : Fin l → ℝ) (b : Fin l) (u : ℝ) :
    Integrable (P0 n hl hn F Ψ x y b u) := by
  unfold P0
  exact integrable_tg hF (hr n Ψ hΨ).1 _ _

theorem p_off (hl : 0 < l) (hn : l ≤ n) (hln : l < n) (hF : Bump l F) (x y : Fin l → ℝ) (b : Fin l) (u : ℝ) (ξ : Fin l → ℝ)
    (hξ : ξ ∉ Metric.closedBall (ce l) (1 / 2)) : P1 n hl hn hln F Ψ x y b u ξ = 0 := by
  unfold P1
  exact tg'_off hln hF b hξ _ _

theorem p_cont (hl : 0 < l) (hn : l ≤ n) (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hln : l < n) (hF : Bump l F) (x y : Fin l → ℝ) (b : Fin l) :
    Continuous fun p : ℝ × (Fin l → ℝ) => P1 n hl hn hln F Ψ x y b p.1 p.2 := by
  unfold P1
  exact continuous_integrand_deriv_diagonal hl hn hr hΨ hln hF x y b

theorem p_der (hl : 0 < l) (hn : l ≤ n) (hm : St_mat) (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hln : l < n) (hF : Bump l F) (x y : Fin l → ℝ)
    (b : Fin l) (ξ : Fin l → ℝ) (u : ℝ) : HasDerivAt (fun u => P0 n hl hn F Ψ x y b u ξ) (P1 n hl hn hln F Ψ x y b u ξ) u := by
  unfold P0 P1
  exact hasDerivAt_integrand_diagonal hl hn hm hr hΨ hln hF x y b ξ u

theorem p_e (hl : 0 < l) (hn : l ≤ n) (hF : Bump l F) (x y : Fin l → ℝ) (b : Fin l) :
    (fun u : ℝ => inn l F Ψ (x + u • Pi.single b 1) (y + u • Pi.single b 1) 1) = fun u => ∫ ξ, P0 n hl hn F Ψ x y b u ξ := by
  unfold P0
  exact innerIntegral_diagonal_eq_integral hl hn hF x y b

theorem p_z (hl : 0 < l) (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hln : l < n) (hF : Bump l F) (x y : Fin l → ℝ) (b : Fin l) :
    ∫ ξ, P1 n hl hln.le hln F Ψ x y b 0 ξ = innerDiagonalDerivative hln F Ψ b x y := by
  unfold P1 innerDiagonalDerivative
  rw [zero_smul, add_zero, add_zero]
  exact tg'_integral hr hΨ hln hF b x y

theorem hasDerivAt_innerIntegral_diagonal (hl : 0 < l) (hm : St_mat) (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hln : l < n) (hF : Bump l F) (x y : Fin l → ℝ) (b : Fin l) :
    HasDerivAt (fun u : ℝ => inn l F Ψ (x + u • Pi.single b 1) (y + u • Pi.single b 1) 1) (innerDiagonalDerivative hln F Ψ b x y) 0 := by
  rw [p_e hl hln.le hF x y b, ← p_z hl hr hΨ hln hF x y b]
  exact hasDerivAt_integral_of_compact_support (P0 n hl hln.le F Ψ x y b) (P1 n hl hln.le hln F Ψ x y b) (Metric.closedBall (ce l) (1 / 2))
    (isCompact_closedBall _ _) (p_int hl hln.le hr hΨ hF x y b) (p_cont hl hln.le hr hΨ hln hF x y b)
    (p_off hl hln.le hln hF x y b) (p_der hl hln.le hm hr hΨ hln hF x y b)

theorem um_wd_singleton (hr : St_r1) {r : ℕ} (h : HasUniformModerateGrowth₂ r Ψ) (p) : HasUniformModerateGrowth₂ r (wd [p] Ψ) := by
  refine ⟨smo_wd_singleton hr h.1 p, fun N => ?_⟩
  obtain ⟨B, hB⟩ := h.2 (N + 1)
  refine ⟨B, fun w hw g C hC hg => ?_⟩
  have e : wd w (wd [p] Ψ) = wd (w ++ [p]) Ψ := by unfold wd; rw [List.foldr_append]
  rw [e]
  exact hB _ (by simp; omega) g C hC hg

theorem key (hl : 0 < l) (hm : St_mat) (hr : St_r1) (ho : OscillatoryIntegralModerateGrowth) {r : ℕ} (hΨ : HasUniformModerateGrowth₂ r Ψ) (hln : l < n) (hF : Bump l F) (b : Fin l) :
    osc l (F1 F b) Ψ 1 + ∑ c : Fin l, osc l (RowEntryMultiple F c b) (wd [(Fin.castLE hln.le c, ⟨l, hln⟩)] Ψ) 1 = 0 := by
  have hi : ∀ (F' : (Fin l → ℝ) → ℂ) (Ψ' : GL (Fin n) ℝ → ℂ), Bump l F' → HasUniformModerateGrowth₂ r Ψ' → Integrable fun x => inn l F' Ψ' x x 1 :=
    fun F' Ψ' h1 h2 => by
      obtain ⟨r', M, A, h⟩ := ho n l r F' hl hln h1
      exact (h Ψ' h2).1 1
  have i1 := hi _ _ (bump_F1 hF b) hΨ
  have i2 : ∀ c ∈ (Finset.univ : Finset (Fin l)),
      Integrable fun x => inn l (RowEntryMultiple F c b) (wd [(Fin.castLE hln.le c, ⟨l, hln⟩)] Ψ) x x 1 :=
    fun c _ => hi _ _ (bump_rowEntryMultiple hF c b) (um_wd_singleton hr hΨ _)
  have i3 : Integrable fun x => innerDiagonalDerivative hln F Ψ b x x := i1.add (integrable_finsetSum _ i2)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (Fin l → ℝ)))
    (f := fun _ => (1 : ℂ)) (f' := fun _ => (0 : ℂ)) (g := fun x => inn l F Ψ x x 1) (g' := fun x => innerDiagonalDerivative hln F Ψ b x x)
    (v := Pi.single b 1) (B := ContinuousLinearMap.mul ℝ ℂ)
    (by simp) (by simpa using i3) (by simpa using hi _ _ hF hΨ)
    (fun x _ => hasDerivAt_const _ _) (fun x _ => hasDerivAt_innerIntegral_diagonal hl hm hr hΨ.1 hln hF x x b)
  simp only [ContinuousLinearMap.mul_apply', one_mul, zero_mul, integral_zero, neg_zero] at h
  unfold innerDiagonalDerivative at h
  rw [integral_add i1 (integrable_finsetSum _ i2), integral_finsetSum _ i2] at h
  exact h

theorem osc_const_mul (c : ℂ) (F : (Fin l → ℝ) → ℂ) (Ψ : GL (Fin n) ℝ → ℂ) (g) :
    osc l (fun ξ => c * F ξ) Ψ g = c * osc l F Ψ g := by
  unfold osc inn
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show _ = c * _
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by show _ = c * _; ring)

theorem osc_zero_left (Ψ : GL (Fin n) ℝ → ℂ) (g) : osc l (fun _ => 0) Ψ g = 0 := by
  have := osc_const_mul 0 (fun _ : Fin l → ℝ => 0) Ψ g
  simpa using this

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
