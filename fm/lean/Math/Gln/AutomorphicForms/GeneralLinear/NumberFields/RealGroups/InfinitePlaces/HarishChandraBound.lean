import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Main.Top
open GeneralLinearForms.ArchimedeanWhittaker (IsUnitaryGL dd)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (E sqrt_le_modulusHalf_comp_perm E_pos)
open FormsAsCovers.Infinity FormsAsCovers.Infinity.True.ResonantSeries RamanujanBound.Cusp.Spectrum
namespace Alw

theorem sum_sum (l : ℕ → ℝ) (m : ℕ) : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (i + 1), l j = ∑ j ∈ Finset.range (m + 1), ((m : ℝ) - j) * l j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1), ← Finset.sum_add_distrib, sub_self, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem E_le {m : ℕ} {a : ℕ → ℝ} (h0 : ∀ i, 0 < a i) (h1 : ∏ i ∈ Finset.range (m + 1), a i = 1) {t : Fin (m + 1) → ℂˣ} (ht : ∀ i, ‖(t i).val‖ = (a i)⁻¹)
    {θ : ℝ} (hθ : 0 ≤ θ) : E t ^ θ ≤ ∏ i ∈ Finset.range m, (∏ j ∈ Finset.range (i + 1), a j) ^ (-2 * θ) := by
  obtain ⟨l, rfl⟩ : ∃ l : ℕ → ℝ, a = fun i => Real.exp (l i) := ⟨fun i => Real.log (a i), funext fun i => (Real.exp_log (h0 i)).symm⟩
  rw [← Real.exp_sum, Real.exp_eq_one_iff] at h1
  have h2 : dh t = Real.exp (-∑ j ∈ Finset.range (m + 1), ((m : ℝ) - j) * l j) := by
    simp only [dh, ht, ← Real.exp_neg, ← Real.exp_mul, ← Real.exp_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => -l i * ((((m + 1 : ℕ) : ℝ) - 1) / 2 - i)), ← add_zero (-∑ _ ∈ _, _), ← mul_zero ((m : ℝ) / 2), ← h1, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have h3 : E t ≤ dh t ^ 2 := by
    have : √(E t) ≤ dh t := sqrt_le_modulusHalf_comp_perm t 1
    exact (Real.sqrt_le_left (by rw [h2]; positivity)).1 this
  refine (Real.rpow_le_rpow (E_pos t).le h3 hθ).trans (le_of_eq ?_)
  simp only [h2, ← Real.exp_sum, ← Real.exp_mul, ← Real.exp_nat_mul, ← Finset.sum_mul, sum_sum]
  congr 1
  push_cast; ring

theorem scalarMatrix_comm₂ {R : Type} [CommRing R] {n : ℕ} (z : Rˣ) (y : GL (Fin n) R) : y * blockScalarDiagonal n z = blockScalarDiagonal n z * y := by
  ext a b
  simp [blockScalarDiagonal, mul_comm]

theorem sing {n : ℕ} {g : Capelli.Mat n} {a : ℕ → ℝ} (h : IsSingular g a) :
    ∃ z g₁ t, (toGL g)⁻¹ = blockScalarDiagonal n z * g₁ ∧ IsUnitaryCartanDecomposition g₁ t ∧ ∀ i, ‖(t i).val‖ = (a i)⁻¹ := by
  obtain ⟨z, hz, U, hU, W, hW, e⟩ := h.eq
  let t : Fin n → ℂˣ := fun i => Units.mk0 (a i : ℂ) (by simpa using (h.pos i).ne')
  let x : GL (Fin n) ℂ := ⟨U, star U, hU.2, hU.1⟩
  let x' : GL (Fin n) ℂ := ⟨W, star W, hW.2, hW.1⟩
  have e1 : g = Capelli.mat (blockScalarDiagonal n (Units.mk0 z hz) * (x * dg t * x')) := by
    refine of.injective (e.trans ?_)
    ext a b
    simp [Capelli.mat, blockScalarDiagonal, x, x', dg, t]
  have ht : ∀ i, ‖(t⁻¹ i).val‖ = (a i)⁻¹ := fun i => by simp [t, abs_of_pos (h.pos i)]
  refine ⟨(Units.mk0 z hz)⁻¹, x'⁻¹ * dg t⁻¹ * x⁻¹, t⁻¹, ?_, ⟨?_, x'⁻¹, x⁻¹, ?_, ?_, rfl⟩, ht⟩
  · rw [e1, toGL_mat, ← scalarMatrix_comm₂, _root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc x'⁻¹]
    rfl
  · simp only [ht]
    rw [Finset.prod_inv_distrib, Fin.prod_univ_eq_prod_range a, h.prod, inv_one]
  · show star W * star (star W) = 1
    rw [star_star]; exact hW.1
  · show star U * star (star U) = 1
    rw [star_star]; exact hU.1

end Alw

theorem s_allowed : St_allowed := by
  intro chh smooth place cls ker pair k _ _ _ h2 hT n hn f
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := s_Ra_adelesLocallyCompact k
  obtain ⟨ι, P, τ, co, hP, hτ, ej⟩ := place k (m + 1) h2
  obtain ⟨ν, hν, hk⟩ := ker (m + 1)
  obtain ⟨N, hN, μ, φ, φ₁, a0, a1, a2, a3, b0, b1, b2, hD⟩ := smooth k _ ι ν _ _ _ hν.1 (Grand.Cusp.isForm_of_eigenform f) (Grand.Cusp.isCuspForm_iff.1 f.cusp).1
  obtain ⟨hφ, cl⟩ := cls k m N _ _ φ₁ hN b0 b1 b2
  have eg : Eigen ⟨m + 1, m.succ_pos, φ₁, hφ⟩ := cl.2.1.mono fun v ⟨a, h, _⟩ => ⟨a, h⟩
  obtain ⟨C₀, c0, hC₀⟩ := pair k m ι
  have A := poincare_parseval_aux_one k ℂ P (m + 1)
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  set ε : ℝ := 1 / (8 * (m + 1)) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨ι, co, N, hN, μ, φ, a0, a1, a2, .inr (HasBound.isTempered co hn hN ⟨fun _ => 4 * ε, 0, fun _ => ⟨by positivity, by linarith⟩, ?_, fun D d ψ hψ b hb => ?_⟩ a3 a2.derivatives)⟩
  · simp only [Nat.add_sub_cancel, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hε]
    field_simp
    linarith
  obtain ⟨a, ha, e⟩ := hD D d ψ hψ
  obtain rfl : ψ = AdaptedFunctions.cj ν P.j a φ₁ := funext fun x => by simp only [e, ej]; rfl
  obtain ⟨b', hb', eb⟩ := hk b hb
  obtain ⟨C, c1, hC⟩ := chh k P τ m φ₁ hφ ν a b' ε hP hτ hT eg hν ha hb' ε0 (by linarith)
  have n0 : 0 ≤ nm φ₁ := Real.sqrt_nonneg _
  refine ⟨C₀ * (C * nm φ₁), fun w hw g s hs => ?_⟩
  obtain ⟨z, g₁, t, e1, e2, e3⟩ := Alw.sing hs
  have e4 := Alw.E_le hs.pos hs.prod e3 (θ := 1 - 2 * ε) (by linarith)
  rw [show -2 * (1 - 2 * ε) = 4 * ε - 2 by ring] at e4
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e4 (by positivity))
  have E0 := Real.rpow_nonneg (E_pos t).le (1 - 2 * ε)
  set ψ := AdaptedFunctions.cj ν P.j a φ₁ with hψ'
  by_cases z0 : ψ = 0
  · simp only [z0, Pi.zero_apply, zero_mul, integral_zero, norm_zero]; positivity
  have cψ := ((s_GlobalArchimedeanVectors_St_cjC k ℂ P _ ν a hP hν ha).2 _ φ₁ hφ φ₁ cl).1 z0
  have cu : RamanujanSelberg.IsCuspForm fun y => ψ (y * (True.ResonantSeries.lift ι g)⁻¹) := (s_ClassAdmissibility_St_clX k _ _ _ cψ).1
  refine (hC₀ _ w b cu hb hw).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ ((hC φ₁ g₁ t (.inr cl) e2).trans_eq (by ring))) c0
  obtain ⟨c, hc⟩ := RamanujanSelberg.IsCuspForm.cen cψ.1 (P.ι z)
  have c1 := Proofs₂.GlobalArchimedeanVectors_endI.norm_eq_one_of_cuspForm_eigen cψ.1 _ c hc
  refine congrArg Real.sqrt (integral_congr_ae (.of_forall fun y => congrArg (· ^ 2) ?_))
  have := eb (fun x => ψ (y * P.j x * (True.ResonantSeries.lift ι g)⁻¹)) (cu.cont.comp (continuous_const.mul A.cont.1))
  simp only [True.ResonantSeries.smear, True.ResonantSeries.lift, ej, ← map_inv] at this ⊢
  rw [this]
  have e5 : ∀ x, ψ (x * P.j (toGL g)⁻¹) = c * ψ (x * P.j g₁) := fun x => by
    rw [e1, map_mul, A.dg.2.1, ← mul_assoc, Alw.scalarMatrix_comm₂, mul_assoc]; exact hc _
  simp only [e5, mul_left_comm _ c, integral_const_mul, norm_mul, c1, one_mul]
  rfl

end GeneralLinearForms.Link.A
