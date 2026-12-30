import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.LocalCommutation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def tt (X : Dat k m) : G k m := finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)

def HeckeTermTranslateProperty (X : Dat k m) (C0 : ℝ) : Prop := ∀ j : ℕ, ∃ μ : GL (Fin m) (X.v.adicCompletion k) →₀ ℂ,
  (∀ x ∈ μ.support, ‖x.val.det‖ = (q X.v ^ j)⁻¹) ∧ (μ.sum fun _ c => ‖c‖) ≤ C0 ^ j ∧ IsSmallerCompactInvariant X.v (hp (ep' X.v X.ϖ) m j X.Φ) ∧
  ∀ g, hp (ep' X.v X.ϖ) m j X.Φ g = μ.sum fun x c => c * X.Φ (g * uh (finitePlaceEmbedding X.v x))

theorem hpOf (hR : St_hpR) (X : Dat k m) (hB : X.Bas) : ∃ C0, HeckeTermTranslateProperty X C0 := by
  obtain ⟨C, h⟩ := hR k m X.v X.ϖ hB.unif
  refine ⟨C, fun j => ?_⟩
  obtain ⟨_, μ, _, h2, _, h4, h5⟩ := h j
  exact ⟨μ, fun x hx => (h2 x hx).2, h4, (h5 X.Φ hB.kH).2.1, fun g => ((h5 X.Φ hB.kH).2.2 g).2⟩

theorem mv (K : AdelicBasicFacts) (X : Dat k m) (a : G k (m + 1)) (ha : gv X.v a = 1) (h : G k m) (x : GL (Fin m) (X.v.adicCompletion k)) :
    uh h * a * uh (tt X) * uh (finitePlaceEmbedding X.v x) = uh (h * tt X * finitePlaceEmbedding X.v x) * a := by
  have e : uh (tt X) * uh (finitePlaceEmbedding X.v x) = uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ * x)) := by
    rw [tt, ← map_mul, ← map_mul]
  rw [mul_assoc, e, mul_assoc, commute_blockEmbed_finEmbed_of_localComponent_eq_one K.cmp K.mat X.v _ a ha, ← mul_assoc, ← map_mul, map_mul (finitePlaceEmbedding X.v), ← mul_assoc]
  rfl

theorem localComponent_archimedean_mul_eq_one (K : AdelicBasicFacts) (X : Dat k m) (hB : X.Bas) (g₀ : G k (m + 1)) (hg : Ofs X.S g₀) (y : GL (Fin (m + 1)) (EE k)) :
    gv X.v (jE y * g₀) = 1 := by
  rw [map_mul, ((K.cmp k _).jE y).2, hg X.v hB.mem, one_mul]

theorem nm0 {n : ℕ} (y : GL (Fin n) (EE k)) : 0 ≤ nm y := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem term (K : AdelicBasicFacts) (X : Dat k m) (hB : X.Bas) (hD : X.Dec) (C0 : ℝ) (hP : HeckeTermTranslateProperty X C0) (g₀ : G k (m + 1)) (hg : Ofs X.S g₀)
    (ν : ℕ) (b : ℝ) : ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ (j : ℕ) (y : GL (Fin (m + 1)) (EE k)) (h : G k m), lnd h ≤ b →
      ‖hp (ep' X.v X.ϖ) m j X.Φ (uh h * (jE y * g₀) * uh (tt X))‖ ≤
        C0 ^ j * (C * nm y ^ r * Real.exp (ν * (lnd h + lnd (tt X) - j * Real.log (q X.v)))) := by
  obtain ⟨C, r, hC⟩ := hD g₀ hg ν (b + lnd (tt X))
  refine ⟨|C|, r, abs_nonneg _, fun j y h hh => ?_⟩
  obtain ⟨μ, h1, h2, -, h4⟩ := hP j
  have hL : 0 ≤ Real.log (q X.v) := Real.log_nonneg (by linarith [(K.q1 k).1 X.v])
  set Kk := |C| * nm y ^ r * Real.exp (ν * (lnd h + lnd (tt X) - j * Real.log (q X.v))) with hK
  have hK0 : 0 ≤ Kk := by
    have := nm0 y
    positivity
  rw [h4, Finsupp.sum]
  calc ‖∑ x ∈ μ.support, μ x * X.Φ (uh h * (jE y * g₀) * uh (tt X) * uh (finitePlaceEmbedding X.v x))‖
      ≤ ∑ x ∈ μ.support, ‖μ x‖ * Kk := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [mv K X _ (localComponent_archimedean_mul_eq_one K X hB g₀ hg y)]
        have el : lnd (h * tt X * finitePlaceEmbedding X.v x) = lnd h + lnd (tt X) - j * Real.log (q X.v) := by
          rw [logDet_mul_eq_add K.ln, logDet_mul_eq_add K.ln, logDet_finiteEmbedding K.cmp K.ln, h1 x hx, Real.log_inv, Real.log_pow]
          ring
        have hb : lnd (h * tt X * finitePlaceEmbedding X.v x) ≤ b + lnd (tt X) := by
          rw [el]
          have : 0 ≤ j * Real.log (q X.v) := by positivity
          linarith
        refine (hC y _ hb).trans ?_
        rw [el, hK]
        have := nm0 y
        gcongr
        exact le_abs_self C
    _ = (μ.sum fun _ c => ‖c‖) * Kk := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ C0 ^ j * Kk := mul_le_mul_of_nonneg_right h2 hK0

end GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence
