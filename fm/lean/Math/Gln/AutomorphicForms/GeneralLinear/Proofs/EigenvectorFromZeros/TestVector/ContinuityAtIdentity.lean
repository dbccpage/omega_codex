import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.ArchimedeanConvolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.WeightedIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.TorusUnits
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.PairDiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem smoothGrowthCondition_convolution (hc : St_cmp) (ht : St_ht) (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure] {F : G k (m + 1) → ℂ} {C : ℝ}
    {r : ℕ} (hF : Continuous F) (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) {κ : GL (Fin (m + 1)) (EE k) → ℂ}
    (hκ : Measurable κ) (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤)
    (hD : ∀ N : ℕ, ∃ C : ℝ, ∀ y : GL (Fin (m + 1)) (EE k), ‖y.val - 1‖ ≤ 1 / 2 →
      ∫⁻ x, ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x)‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν
        ≤ ENNReal.ofReal (C * ‖y.val - 1‖ ^ N)) : SmW r (cvE ν κ F) := by
  intro N
  obtain ⟨CN, hCN⟩ := hD N
  refine ⟨|C| * 2 ^ r * |CN|, fun y g hy => ?_⟩
  have e1 : ∀ j : ℕ, cvE ν κ F (g * jE (y ^ j)) = ∫ x, F (g * jE x) * κ ((y ^ j)⁻¹ * x) ∂ν := fun j => by
    unfold cvE
    rw [← integral_mul_left_eq_self (fun x => F (g * jE x) * κ ((y ^ j)⁻¹ * x)) (y ^ j)]
    congr 1; funext x; rw [inv_mul_cancel_left, map_mul, mul_assoc]
  have i1 : ∀ j : ℕ, Integrable (fun x => F (g * jE x) * κ ((y ^ j)⁻¹ * x)) ν := fun j => by
    have := (intg hc ht ν hF hb (g * jE (y ^ j)) hκ hfin).comp_mul_left (y ^ j)⁻¹
    refine this.congr (ae_of_all _ fun x => ?_)
    show F (g * jE (y ^ j) * jE ((y ^ j)⁻¹ * x)) * κ ((y ^ j)⁻¹ * x) = _
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
  have e : ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * cvE ν κ F (g * jE (y ^ j)) =
      ∫ x, F (g * jE x) * ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x) ∂ν := by
    have e2 : (fun x => F (g * jE x) * ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x)) =
        fun x => ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * (F (g * jE x) * κ ((y ^ j)⁻¹ * x)) := by
      funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, integral_finset_sum _ fun j _ => (i1 j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, e1]
  rw [e]
  have h0 := ((ht k (m + 1)).one g).1
  have hA : 0 ≤ |C| * (2 * hh g) ^ r := mul_nonneg (abs_nonneg C) (pow_nonneg (by linarith) r)
  have hT : 0 ≤ |CN| * ‖y.val - 1‖ ^ N := mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) N)
  have b1 := (enorm_integral_le_lintegral_enorm _).trans ((lint ht ν hb g _).trans
    (mul_le_mul_right ((hCN y hy).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self CN) (pow_nonneg (norm_nonneg _) N)))) _))
  rw [← ENNReal.ofReal_mul hA, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hT)] at b1
  refine b1.trans (le_of_eq ?_)
  rw [mul_pow]; ring

theorem testVector_coefficient_aux (hc : St_cmp) (ht : St_ht) (ν : Measure (GL (Fin (m + 1)) (EE k))) (c : k) {W : G k (m + 1) → ℂ} {C : ℝ} {r : ℕ}
    (hW : Continuous W) (hb : ∀ g, ‖W g‖ ≤ C * hh g ^ r)
    (he : ∀ y g, IsUnipotentTrivialColumns₂ 1 y → W (y * g) = psi (algebraMap k _ c * sup 0 y) * W g)
    {β : GL (Fin (m + 1)) (EE k) → ℝ} {κ : GL (Fin (m + 1)) (EE k) → ℂ} {a : GL (Fin m) (EE k) → ℂ}
    (key : ∀ (W : GL (Fin (m + 1)) (EE k) → ℂ) (C : ℝ), Continuous W → (∀ x, ‖W x‖ ≤ C * nm x ^ r) →
      (∀ u x, Uni u → W (u * x) = psi (algebraMap k _ c * infiniteInclusion (sup 0 u)) * W x) →
      ∀ h, ∫ x, W (up m.le_succ h * x) * κ x ∂ν = a h * ∫ x, W x * β x ∂ν)
    (x : GL (Fin m) (EE k)) (y : G k (m + 1)) (hy : glInfiniteComponent y = 1) :
    ∫ t, W (uh (jE x) * y * jE t) * κ t ∂ν = a x * ∫ t, W (y * jE t) * (β t : ℂ) ∂ν := by
  have cm : ∀ t : GL (Fin (m + 1)) (EE k), y * jE t = jE t * y := fun t =>
    GeneralLinearForms.Proofs₂.ClosurePreservation.comm hc (Or.inl hy) fun v => Or.inr (((hc k (m + 1)).jE t).2 v)
  have := key (fun t => W (jE t * y)) (|C| * (2 * hh y) ^ r)
    (hW.comp ((hc k (m + 1)).cont.2.1.mul continuous_const))
    (fun t => by rw [← cm]; exact norm_apply_mul_archimedean_le ht hb y t)
    (fun u t hu => by
      show W (jE (u * t) * y) = _
      have hz : IsUnipotentTrivialColumns₂ 1 (jE u : G k (m + 1)) := ⟨GeneralLinearForms.Proofs₂.MirabolicFactorization.emb_uni infiniteInclusion u hu, fun a b hb hab => by
        have := GeneralLinearForms.Proofs₂.MirabolicFactorization.emb_uni infiniteInclusion u hu a b (Fin.le_def.2 (by omega))
        rw [if_neg hab] at this
        exact this⟩
      rw [map_mul, mul_assoc, he (jE u) _ hz]
      congr 3
      exact GeneralLinearForms.Proofs₂.MirabolicFactorization.emb_sup infiniteInclusion 0 u) x
  simp only [cm]
  rw [← this]
  congr 1; funext t
  have e : (uh (jE x) : G k (m + 1)) = jE (up m.le_succ x) := GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors.up_emb m.le_succ infiniteInclusion x
  rw [e, map_mul, mul_assoc, mul_assoc, cm]

theorem ne0 {X : Type} [MeasurableSpace X] (ν : Measure X) {f : X → ℂ} {w : ℂ} (hw : w ≠ 0) {β : X → ℝ}
    (hβ : Measurable β) (hp : ∀ x, 0 ≤ β x) (h1 : ∫ x, β x ∂ν = 1) (hf : Measurable f)
    (hs : ∀ x, β x ≠ 0 → ‖f x - w‖ ≤ ‖w‖ / 2) : ∫ x, f x * (β x : ℂ) ∂ν ≠ 0 := by
  have hi : Integrable β ν := by
    by_contra h; rw [integral_undef h] at h1; exact zero_ne_one h1
  have bd : ∀ x, ‖(f x - w) * (β x : ℂ)‖ ≤ ‖w‖ / 2 * β x := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp x)]
    by_cases h0 : β x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hs x h0) (hp x)
  have ih : Integrable (fun x => (f x - w) * (β x : ℂ)) ν :=
    (hi.const_mul (‖w‖ / 2)).mono' ((hf.sub_const w).mul (Complex.measurable_ofReal.comp hβ)).aestronglyMeasurable
      (ae_of_all _ bd)
  have e : (fun x => f x * (β x : ℂ)) = fun x => (f x - w) * (β x : ℂ) + w * (β x : ℂ) := by funext x; ring
  have e2 : ∫ x, (β x : ℂ) ∂ν = 1 := by rw [integral_complex_ofReal, h1]; simp
  have hiC : Integrable (fun x => (β x : ℂ)) ν := hi.ofReal
  intro h
  rw [e, integral_add ih (hiC.const_mul w), integral_const_mul, e2, mul_one] at h
  have b := norm_integral_le_of_norm_le (hi.const_mul (‖w‖ / 2)) (ae_of_all _ bd)
  rw [integral_const_mul, h1, mul_one, eq_neg_of_add_eq_zero_left h, norm_neg] at b
  have := norm_pos_iff.2 hw
  linarith

theorem exists_norm_sub_apply_one_le_of_continuous₂ {f : GL (Fin (m + 1)) (EE k) → ℂ} (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : GL (Fin (m + 1)) (EE k), ‖x.val - 1‖ ≤ δ → ‖f x - f 1‖ ≤ η := by
  have h1 : f ⁻¹' Metric.ball (f 1) η ∈ 𝓝 (1 : GL (Fin (m + 1)) (EE k)) :=
    hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hη)
  have hE : Topology.IsOpenEmbedding (Units.val : GL (Fin (m + 1)) (EE k) → Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k)) :=
    Units.isOpenEmbedding_val
  rw [hE.isInducing.nhds_eq_comap, mem_comap] at h1
  obtain ⟨t, ht, hsub⟩ := h1
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨δ / 2, by linarith, fun x hx => ?_⟩
  have : x ∈ f ⁻¹' Metric.ball (f 1) η := hsub (hb (by
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hx (by linarith)))
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
  exact this.le

end GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces
