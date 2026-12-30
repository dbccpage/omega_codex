import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitAbsoluteBound.PointwiseBound
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitAbsoluteBound
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem ring_id (q γ' dk B qc C₁ C₂ T : ℝ) (n κ β cA cB cZ a1 a2 : ℕ) :
    dk * dk * (q ^ (n * (a1 + a2)) * (B * ((qc * γ' ^ (κ * (a1 + a2) + β + 1)) ^ cA *
      ((γ' ^ (κ * (a1 + a2) + β + 1)) ^ cB * (γ' ^ (κ * (a1 + a2) + β + 1)) ^ cZ *
        ((γ' ^ (κ * (a1 + a2) + β + 1)) ^ cB * (γ' ^ (κ * (a1 + a2) + β + 1)) ^ cZ)))) *
      (C₁ * (q ^ (2 * n)) ^ a1) * (C₂ * (q ^ (2 * n)) ^ a2) * T) *
      ((γ' ^ (κ * (a1 + a2) + β + 1)) ^ n * (γ' ^ (κ * (a1 + a2) + β + 1)) ^ n) =
    (dk * dk * B * qc ^ cA * C₁ * C₂ * γ' ^ ((β + 1) * (cA + 2 * cB + 2 * cZ + 2 * n))) *
      ((q ^ (3 * n) * γ' ^ ((cA + 2 * cB + 2 * cZ + 2 * n) * κ)) ^ (a1 + a2) * T) := by
  ring

theorem cast_cone (r' a : ℕ) (S Kc : ℤ) (K : ℝ)
    (hKd : K = ((1 + 4 * ((r' : ℤ) + 1) * (2 * ((r' : ℤ) + 1) + 1) : ℤ) : ℝ))
    (h : (a : ℤ) ≤ (1 + 4 * ((r' : ℤ) + 1) * (2 * ((r' : ℤ) + 1) + 1)) * S + Kc) :
    (a : ℝ) ≤ K * (S : ℝ) + (Kc : ℝ) := by
  rw [hKd]; exact_mod_cast h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem main (hWG : WGaugeUSt) (hHB : HaarBallSt) (hSupp : SplitOrbitalIntegrandSupport (F := F) (k := k)) :
    SplitWeightedAbsConvergent (F := F) (k := k) := by
  intro G m r' hmr Q hD hDy
  obtain ⟨κ, hκ⟩ := hSupp G m r' hmr Q
  obtain ⟨γ, hγ⟩ := hHB Q.x Q.D
  have hq : 1 < (Q.x.q : ℝ) := q_gt Q.x
  have hq0 : 0 < (Q.x.q : ℝ) := by linarith
  obtain ⟨γ', hγ'd⟩ : ∃ t : ℝ, t = |γ| + 1 := ⟨_, rfl⟩
  have hγ'1 : 1 ≤ γ' := by have := abs_nonneg γ; linarith
  have hball : ∀ j : ℕ, Q.D.dx {a : Q.x.K | ‖a‖ ≤ (Q.x.q : ℝ) ^ j} ≤ ENNReal.ofReal (γ' ^ (j + 1)) := by
    intro j
    refine (hγ j).trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_))
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by rw [hγ'd]; linarith) _
  obtain ⟨D0, hD0⟩ : ∃ d : ℕ, d = Fintype.card (QL.TA (m + 1) (r' + 1)) + 2 * Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)) +
      2 * Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)) + 2 * (r' + 1) := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ e : ℝ, e = (Q.x.q : ℝ) ^ (3 * (r' + 1)) * γ' ^ (D0 * κ) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    rw [hEd]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq.le) (one_le_pow₀ hγ'1)
  obtain ⟨K, hKd⟩ : ∃ t : ℝ, t = ((1 + 4 * ((r' : ℤ) + 1) * (2 * ((r' : ℤ) + 1) + 1) : ℤ) : ℝ) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKd]; push_cast; positivity
  refine ⟨((m + 1 : ℝ) - (r' + 1) - 1) / 2 + K * Real.logb (Q.x.q : ℝ) (2 * E), ?_⟩
  intro ω Φ hT hU σ₁ σ₂ g₁ g₂ e₁ e₂ W₁ hW₁ W₂ hW₂ s hs
  obtain ⟨σ, hσd⟩ : ∃ t : ℝ, t = s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2 := ⟨_, rfl⟩
  have hσ : K * Real.logb (Q.x.q : ℝ) (2 * E) ≤ σ := by rw [hσd]; linarith
  have hlog : 0 ≤ Real.logb (Q.x.q : ℝ) (2 * E) := Real.logb_nonneg hq (by linarith)
  have hσ0 : 0 ≤ σ := le_trans (mul_nonneg hK.le hlog) hσ
  obtain ⟨β, B, hB, hS⟩ := hκ ω Φ hT hU
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hψc : Continuous (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) := by rw [← Q.hDm.1]; exact Q.Dm.cont
  obtain ⟨c₁, C₁, hg₁⟩ := hWG Q.x Q.D (r' + 1) σ₁ Q.D.ψ⁻¹ hψc (inv_ne_one.2 Q.D.ne) g₁ e₁ W₁ hW₁
  obtain ⟨c₂, C₂, hg₂⟩ := hWG Q.x Q.D (r' + 1) σ₂ Q.D.ψ Q.D.cont Q.D.ne g₂ e₂ W₂ hW₂
  have hC₁ : 0 ≤ C₁ := by
    have h := (hg₁ 0 1).2
    rw [show ∑ i, ((0 : Fin (r' + 1) → ℤ) i).natAbs = 0 by simp, pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hC₂ : 0 ≤ C₂ := by
    have h := (hg₂ 0 1).2
    rw [show ∑ i, ((0 : Fin (r' + 1) → ℤ) i).natAbs = 0 by simp, pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨dk0, hdk0⟩ : ∃ d : ℝ, Q.D.dk (r' + 1) Set.univ = ENNReal.ofReal d := ⟨_, hD (r' + 1)⟩
  have hdk : Q.D.dk (r' + 1) Set.univ ≤ ENNReal.ofReal |dk0| := by
    rw [hdk0]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have P := pt Q m r' κ β c₁ c₂ Φ W₁ W₂ s B C₁ C₂ γ' σ hσd hσ0 hB hball hg₁ hg₂ hS
  have := Q.D.haar
  have : SigmaFinite Q.D.dx := inferInstance
  have hZm : ∀ μ₁ μ₂ : Fin (r' + 1) → ℤ,
      MeasurableSet (supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β)) ×ˢ supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β))) :=
    fun μ₁ μ₂ => (measurableSet_supNormBox Q _ _).prod (measurableSet_supNormBox Q _ _)
  refine lt_of_le_of_lt (lintegral_mono fun z => ENNReal.tsum_le_tsum fun μ₁ => ENNReal.tsum_le_tsum fun μ₂ => P z μ₁ μ₂) ?_
  rw [lintegral_tsum (fun μ₁ => (Measurable.ennreal_tsum fun μ₂ =>
    measurable_const.indicator (hZm μ₁ μ₂)).aemeasurable)]
  have hin : ∀ μ₁ : Fin (r' + 1) → ℤ, (∫⁻ z, ∑' μ₂ : Fin (r' + 1) → ℤ,
      (supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β)) ×ˢ supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β))).indicator
        (fun _ => if Gd m r' c₁ c₂ β μ₁ μ₂ then Q.D.dk (r' + 1) Set.univ * Q.D.dk (r' + 1) Set.univ *
          PointwiseMajorant Q m r' κ β B C₁ C₂ γ' σ μ₁ μ₂ else 0) z ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) =
      ∑' μ₂ : Fin (r' + 1) → ℤ, (if Gd m r' c₁ c₂ β μ₁ μ₂ then Q.D.dk (r' + 1) Set.univ * Q.D.dk (r' + 1) Set.univ *
          PointwiseMajorant Q m r' κ β B C₁ C₂ γ' σ μ₁ μ₂ else 0) *
        ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))
          (supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β)) ×ˢ supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β))) := by
    intro μ₁
    rw [lintegral_tsum (fun μ₂ => (measurable_const.indicator (hZm μ₁ μ₂)).aemeasurable)]
    exact tsum_congr fun μ₂ => lintegral_indicator_const (hZm μ₁ μ₂) _
  rw [tsum_congr hin]
  have hqc0 : 0 ≤ (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) := by positivity
  refine series_fin r' _ ((|dk0| * |dk0| * B * (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ Fintype.card (QL.TA (m + 1) (r' + 1)) * C₁ * C₂ * γ' ^ ((β + 1) * (Fintype.card (QL.TA (m + 1) (r' + 1)) + 2 * Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)) + 2 * Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)) + 2 * (r' + 1)))) * (Q.x.q : ℝ) ^ ((ConeInequalityConstant r' (m + 1) c₁ c₂ β : ℝ) * σ / K)) ?_
  intro μ₁ μ₂
  split_ifs with hG
  · have hb := hball (κ * aa μ₁ μ₂ + β)
    have h1 := pi_box (ι := Fin (r' + 1)) Q.D.dx _ _ hb
    rw [Fintype.card_fin] at h1
    have hZv : ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))
        (supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β)) ×ˢ supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β))) ≤
        gg γ' κ β (aa μ₁ μ₂) ^ (r' + 1) * gg γ' κ β (aa μ₁ μ₂) ^ (r' + 1) := by
      rw [Measure.prod_prod]; exact mul_le_mul' h1 h1
    have hcone := cone r' (m + 1) c₁ c₂ β hmr μ₁ μ₂ hG.1 hG.2.1 (by push_cast; exact hG.2.2.1) (by push_cast; exact hG.2.2.2)
    have hcR : (((∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) : ℕ) : ℝ) ≤ K * (((∑ i, μ₁ i + ∑ i, μ₂ i : ℤ)) : ℝ) + (ConeInequalityConstant r' (m + 1) c₁ c₂ β : ℝ) := by
      have h2 : (((∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) : ℕ) : ℤ) ≤ (1 + 4 * ((r' : ℤ) + 1) * (2 * ((r' : ℤ) + 1) + 1)) * (∑ i, μ₁ i + ∑ i, μ₂ i) +
          ConeInequalityConstant r' (m + 1) c₁ c₂ β := by
        have := hcone; push_cast at this ⊢; linarith
      exact cast_cone r' _ _ _ K hKd h2
    have hrb := real_bound (Q.x.q : ℝ) E K (ConeInequalityConstant r' (m + 1) c₁ c₂ β : ℝ) σ (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) (∑ i, μ₁ i + ∑ i, μ₂ i)
      hq (by linarith) hK hσ hσ0 hcR
    have hreal : |dk0| * |dk0| * ((Q.x.q : ℝ) ^ ((r' + 1) * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs)) * (B * (((‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) * (γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1))) ^ Fintype.card (QL.TA (m + 1) (r' + 1)) *
            ((γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)) * (γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)) * ((γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)) * (γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)))))) *
            (C₁ * ((Q.x.q : ℝ) ^ (2 * (r' + 1))) ^ ∑ i, (μ₁ i).natAbs) * (C₂ * ((Q.x.q : ℝ) ^ (2 * (r' + 1))) ^ ∑ i, (μ₂ i).natAbs) *
            (Q.x.q : ℝ) ^ (-(((∑ i, μ₁ i + ∑ i, μ₂ i : ℤ)) : ℝ) * σ)) * ((γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ (r' + 1) * (γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ (r' + 1)) ≤ (|dk0| * |dk0| * B * (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ Fintype.card (QL.TA (m + 1) (r' + 1)) * C₁ * C₂ * γ' ^ ((β + 1) * (Fintype.card (QL.TA (m + 1) (r' + 1)) + 2 * Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)) + 2 * Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)) + 2 * (r' + 1)))) * (Q.x.q : ℝ) ^ ((ConeInequalityConstant r' (m + 1) c₁ c₂ β : ℝ) * σ / K) * (2⁻¹ : ℝ) ^ (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) := by
      rw [ring_id, show (Q.x.q : ℝ) ^ (3 * (r' + 1)) * γ' ^ ((Fintype.card (QL.TA (m + 1) (r' + 1)) + 2 * Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)) + 2 * Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)) + 2 * (r' + 1)) * κ) = E by rw [hEd, hD0]]
      calc _ ≤ (|dk0| * |dk0| * B * (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ Fintype.card (QL.TA (m + 1) (r' + 1)) * C₁ * C₂ * γ' ^ ((β + 1) * (Fintype.card (QL.TA (m + 1) (r' + 1)) + 2 * Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)) + 2 * Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)) + 2 * (r' + 1)))) * ((Q.x.q : ℝ) ^ ((ConeInequalityConstant r' (m + 1) c₁ c₂ β : ℝ) * σ / K) * (2⁻¹ : ℝ) ^ (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs)) :=
            mul_le_mul_of_nonneg_left hrb (by positivity)
        _ = _ := by ring
    calc Q.D.dk (r' + 1) Set.univ * Q.D.dk (r' + 1) Set.univ * PointwiseMajorant Q m r' κ β B C₁ C₂ γ' σ μ₁ μ₂ *
          ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))
            (supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β)) ×ˢ supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β)))
        ≤ ENNReal.ofReal |dk0| * ENNReal.ofReal |dk0| * PointwiseMajorant Q m r' κ β B C₁ C₂ γ' σ μ₁ μ₂ *
          (gg γ' κ β (aa μ₁ μ₂) ^ (r' + 1) * gg γ' κ β (aa μ₁ μ₂) ^ (r' + 1)) := by gcongr
      _ = ENNReal.ofReal (|dk0| * |dk0| * ((Q.x.q : ℝ) ^ ((r' + 1) * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs)) * (B * (((‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) * (γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1))) ^ Fintype.card (QL.TA (m + 1) (r' + 1)) *
            ((γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)) * (γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)) * ((γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)) * (γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)))))) *
            (C₁ * ((Q.x.q : ℝ) ^ (2 * (r' + 1))) ^ ∑ i, (μ₁ i).natAbs) * (C₂ * ((Q.x.q : ℝ) ^ (2 * (r' + 1))) ^ ∑ i, (μ₂ i).natAbs) *
            (Q.x.q : ℝ) ^ (-(((∑ i, μ₁ i + ∑ i, μ₂ i : ℤ)) : ℝ) * σ)) * ((γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ (r' + 1) * (γ' ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β + 1)) ^ (r' + 1))) := by
          simp (disch := positivity) only [PointwiseMajorant, PowerVolumeProduct, gg, aa, ENNReal.ofReal_mul, ENNReal.ofReal_pow]
      _ ≤ ENNReal.ofReal ((|dk0| * |dk0| * B * (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ Fintype.card (QL.TA (m + 1) (r' + 1)) * C₁ * C₂ * γ' ^ ((β + 1) * (Fintype.card (QL.TA (m + 1) (r' + 1)) + 2 * Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)) + 2 * Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)) + 2 * (r' + 1)))) * (Q.x.q : ℝ) ^ ((ConeInequalityConstant r' (m + 1) c₁ c₂ β : ℝ) * σ / K) * (2⁻¹ : ℝ) ^ (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  · rw [zero_mul]; exact bot_le


end ArtinGaloisProofs.SplitAbsoluteBound
