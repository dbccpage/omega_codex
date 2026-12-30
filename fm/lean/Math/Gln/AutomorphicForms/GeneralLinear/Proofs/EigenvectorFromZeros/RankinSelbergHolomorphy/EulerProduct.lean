import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.PairCauchy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → ReductionTheory.St_eu1 → ReductionTheory.St_eu → SymmetricFunctions.St_cauchy → ConverseTheoremPreliminaries.St_L1 → ShintaniWhittakerFormula → WhittakerSummandGaugeDominated → RankinSelbergEulerProduct₂ := by
  intro K hC h1 _ hCa hL1 hF hG k _ _ _ _ J c S a l F Θ aw φ b Sg L ws hφ hSS g hg hoff hEul
  have hgY : g ∈ CentreMirabolicLocus S := mem_centreMirabolicSet_of_mem_trivialOnSet hg
  obtain ⟨hGg, hNE, -⟩ := hG k J c S a l F Θ aw ws g hgY
  obtain ⟨σ₀, hσ⟩ := hL1 k (J + 1) (RestrictedWhittakerTranslate c F g) hGg
  refine ⟨max (σ₀ + 1 / 2) 2, fun s hs => ?_⟩
  have hs1 : s.re - 1 / 2 ≥ σ₀ := by
    have := (le_max_left (σ₀ + 1 / 2) 2).trans_lt hs
    linarith
  have hs2 : 2 < s.re := (le_max_right _ _).trans_lt hs
  obtain ⟨hc, hI⟩ := integrable_mul_whittakerCoeff_mul_exp_logDet K hC c (RestrictedWhittakerTranslate c F g) hGg.1 φ hφ s (hσ _ hs1 _)
  have hB := unipotent_invariant_mul_whittakerCoeff K hC c (RestrictedWhittakerTranslate c F g) hNE φ φ.continuous hφ
  have hZ : IsInvariantUnipotentTrivialColumns 0 (fun h => RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h)) := by
    intro y h hy
    have e : RestrictedWhittakerTranslate c F g (y * h) * co (-c) 0 φ (y * h) = RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h := hB y h hy
    show RestrictedWhittakerTranslate c F g (y * h) * co (-c) 0 φ (y * h) * exp ((s - 1 / 2) * lnd (y * h)) = _
    rw [logDet_mul₄ K.ln, logDet_eq_zero_of_unipotent K y hy.1, zero_add, e]
  have key := euP K.cmp K.mat h1 Sg _ (fun v => eulerFactorPolynomial (ten (a v) (b v)) (qs v s)) (L s) hc.measurable hZ hI ?_ (hEul s hs2)
  · unfold zt PartialRankinSelbergIntegral
    exact key
  intro v hv
  have hvS : v ∉ S := fun h => hv (hSS h)
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨w1, s', hs1', hs0, w2⟩ := wF K hC hF ws v hvS ϖ hϖ
  have hun : IsUnramifiedCharacterOff (-c) ({v}ᶜ : Set (Pl k)) := ⟨neg_ne_zero.2 ws.un.1, fun D hD u hu => by
    have : u = v := by simpa using hu
    subst this
    rw [map_neg, map_neg, norm_neg]
    exact ws.un.2 D hD u (by simpa using hvS)⟩
  obtain ⟨t, ht1, ht0, w3⟩ := hF k _ (-c) v ϖ (b v) φ hun hϖ φ.continuous hφ (hoff v hv).2.1 (hoff v hv).2.2
  have hq := q_pos K v
  have hsq : (√(q v) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have hd : (((J + 1 + 1 : ℕ) : ℝ) - ((J + 1 : ℕ) : ℝ)) / 2 = 1 / 2 := by push_cast; ring
  refine ⟨ϖ, fun μ => s' (padWithZeros (J + 1 + 1) μ) / (√(q v) : ℂ) ^ twoRhoPairing (padWithZeros (J + 1 + 1) μ) * (t μ / (√(q v) : ℂ) ^ twoRhoPairing μ) *
    (((q v ^ ((((J + 1 + 1 : ℕ) : ℝ) - ((J + 1 : ℕ) : ℝ)) / 2) : ℝ) : ℂ) * qs v s) ^ ∑ j, μ j, hϖ, fun h μ hh => ?_, fun L' hL' => ?_⟩
  · have r : RestrictedWhittakerTranslate c F g (finitePlaceEmbedding v (dg fun j => ϖ ^ μ j) * h) * co (-c) 0 φ (finitePlaceEmbedding v (dg fun j => ϖ ^ μ j) * h) =
        s' (padWithZeros (J + 1 + 1) μ) / (√(q v) : ℂ) ^ twoRhoPairing (padWithZeros (J + 1 + 1) μ) * (t μ / (√(q v) : ℂ) ^ twoRhoPairing μ) *
          (RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h) := by
      refine apply_localEmbed_diagonal_mul_of_unipotent_compact K v _ hB (fun j => ϖ ^ μ j) _ (fun h0 e0 κ hκ => ?_) h hh
      obtain ⟨a1, a2⟩ := whittakerRestriction_unramified_torus_value K v hvS ϖ s' w1 w2 g hg (hoff v hv).1 h0 e0 κ hκ μ
      obtain ⟨b1, b2⟩ := whittakerCoeff_unramified_torus_value K (-c) v ϖ φ (b v) (hoff v hv).2.1 t w3 h0 e0 κ hκ μ
      refine ⟨?_, ?_⟩
      · show RestrictedWhittakerTranslate c F g _ * co (-c) 0 φ _ = _ * (RestrictedWhittakerTranslate c F g h0 * co (-c) 0 φ h0)
        rw [eq_div_of_mul_eq (zpow_ne_zero _ hsq) a1, eq_div_of_mul_eq (zpow_ne_zero _ hsq) b1]
        ring
      · show RestrictedWhittakerTranslate c F g _ * co (-c) 0 φ _ = RestrictedWhittakerTranslate c F g h0 * co (-c) 0 φ h0
        rw [a2, b2]
    have hY := exp_mul_log_eq_zpow_mul_exp (q v) hq _ hd s (∑ j, μ j) (lnd h)
    show RestrictedWhittakerTranslate c F g _ * co (-c) 0 φ _ * exp ((s - 1 / 2) * lnd (finitePlaceEmbedding v (dg fun j => ϖ ^ μ j) * h)) = _
    rw [r, logDet_mul₄ K.ln, logDet_diagonal_uniformiser K v ϖ hϖ, hY]
    unfold qs
    ring
  · have := GeneralLinearForms.Proofs₂.PairCauchyLocalFactor.main hCa (J + 1) (J + 1 + 1) (a v) (b v) s' t (q v) 1 (qs v s) L' (Nat.succ_pos _) (Nat.le_succ _) hq
      hs1' ht1 hs0 ht0 ?_
    · rwa [one_mul] at this
    · have e : ∀ μ : Fin (J + 1) → ℤ, (if 0 ≤ lastEntry μ ∨ J + 1 < J + 1 + 1 then s' (padWithZeros (J + 1 + 1) μ) / (√(q v) : ℂ) ^ twoRhoPairing (padWithZeros (J + 1 + 1) μ) *
          (t μ / (√(q v) : ℂ) ^ twoRhoPairing μ) * (1 : ℂ) ^ ∑ j, μ j else 0) * (q v : ℂ) ^ twoRhoPairing μ *
          (((q v ^ ((((J + 1 + 1 : ℕ) : ℝ) - ((J + 1 : ℕ) : ℝ)) / 2) : ℝ) : ℂ) * qs v s) ^ ∑ j, μ j =
          s' (padWithZeros (J + 1 + 1) μ) / (√(q v) : ℂ) ^ twoRhoPairing (padWithZeros (J + 1 + 1) μ) * (t μ / (√(q v) : ℂ) ^ twoRhoPairing μ) *
          (((q v ^ ((((J + 1 + 1 : ℕ) : ℝ) - ((J + 1 : ℕ) : ℝ)) / 2) : ℝ) : ℂ) * qs v s) ^ (∑ j, μ j) * (q v : ℂ) ^ twoRhoPairing μ := by
        intro μ
        rw [if_pos (Or.inr (Nat.lt_succ_self _)), _root_.one_zpow]
        ring
      simp only [e]
      exact hL'

end GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃
