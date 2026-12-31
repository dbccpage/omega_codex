import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.DirichletPolynomial

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.OpenFinitePart (fin gv_fin_eq ginf_fin_eq_one FinitePartPreimage isOpen_Ct D)
open GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity (log_norm_det_eq_zero_of_near)

theorem main : ConverseTheoremPreliminaries.St_base → IntegralOverOneUnipotentClass → SupportInFinitelyManyUnipotentClasses → RestrictedIntegralExponentialSum := by
  intro hb hC hS k _ _ _ _ A m ν c S M a κ' sh a₁ _ _ hA hν _ hsh ha
  have hc := hb.cmp k m
  obtain ⟨M₁, -, hl1⟩ := ha.lev
  obtain ⟨M₂, hMd2, hM2⟩ := exM hc S M M₁
  obtain ⟨c₀, -, hCC⟩ := hC k ℝ (k →+* ℂ) A volume inferInstance m ν M₂ hν ⟨hMd2.1, hMd2.2.1, fun v hv => absurd trivial hv⟩
  obtain ⟨N, t, κ, ht, hκ, hcov⟩ := hS k m S (c : k) a₁ M₂ ha hMd2
  have hz : ∀ j, glInfiniteComponent (dg (t j) * κ j) = 1 := fun j => by rw [map_mul, infComponent_diagonalGL_eq_one hb.mat _ (ht j), nr0 (hκ j), one_mul]
  let χ : G k m → ℂ := (UnipotentCompactSetOff S).indicator fun _ => 1
  let b : Fin N → ℂ := fun j => ee M₂ (fun j => dg (t j) * κ j) j * (χ (dg (t j) * κ j) * (sh (up m.le_succ (dg (t j) * κ j)) * a₁ (dg (t j) * κ j) * κ' (dg (t j) * κ j))) *
      (c₀ * Real.exp (-∑ i : Fin m, ((m : ℝ) - 1 - 2 * i.val) * ln (t j i)))
  refine ⟨_, dfin_sum_mul_exp b fun j => lnd (dg (t j) * κ j), ?_⟩
  intro v W' w s hv ⟨C0, hC0⟩ hq hlv hK hF hW' hw hG hN hI
  obtain ⟨cco, nco⟩ := GeneralLinearForms.Proofs₂.GlobalZetaIntegrand.co_facts hb ((-c : ℤ) : k) v hv C0 hC0 hq
  set H : G k m → ℂ := fun h => rs (WhittakerProduct₂ w sh) a₁ h * co ((-c : ℤ) : k) 0 v h * exp ((s - 1 / 2) * lnd h) with hH
  have hHm : Measurable H := ((hG.1.mul cco).mul (GeneralLinearForms.Proofs₂.GlobalZetaIntegrand.continuous_exp_mul_logNormDet hb _)).measurable
  have hHZ : IsInvariantUnipotentTrivialColumns 0 H := GeneralLinearForms.Proofs₂.GlobalZetaIntegrand.H_inv hb (c : k) _ _ _ hN (by rw [← Int.cast_neg]; exact nco)
  have hXm := measurableSet_XS hc S
  have l1 := level_univ_restrictedWhittaker hb A hA S c a sh a₁ (c : k) hsh ha w M M₁ M₂ hM2 hl1 hG.1
  have l2 := GeneralLinearForms.Proofs₂.WhittakerSupportGauge.co_lev (hb.co1 k m ((-c : ℤ) : k)) (level_univ_of_level_of_invariant hc S M M₁ M₂ hM2 v hv hlv hK)
  have key := integral_eq_sum_over_classes (hb.bas k) hc hb.mat A volume ν M₂ c₀ hCC t κ ht hκ hz ((UnipotentCompactSetOff S).indicator H)
    (fun z => χ z * (sh (up m.le_succ z) * a₁ z * κ' z * exp ((s - 1 / 2) * lnd z))) (fun τ => archZetaIntegrand m.le_succ (w τ) (W' τ) s)
    (hHm.indicator hXm)
    (fun y g hy => ind_congr _ _ _ _ (uni_mul_mem_XS_iff hb.mat S y g (((hb.mat _ m).z0 y).2.1.2 hy)) (hHZ y g hy))
    (fun x z hz1 => by
      have e : jE x * z ∈ UnipotentCompactSetOff S ↔ z ∈ UnipotentCompactSetOff S := mem_XS_iff_of_gv_eq S _ _ fun u => by rw [map_mul, (hc.jE x).2 u, one_mul]
      by_cases h : z ∈ UnipotentCompactSetOff S
      · rw [Set.indicator_of_mem (e.2 h)]
        show _ = (UnipotentCompactSetOff S).indicator (fun _ => (1 : ℂ)) z * _ * _
        rw [Set.indicator_of_mem h, one_mul]
        exact zetaIntegrand_arch_mul_finite hb A hA S c a sh a₁ (c : k) hsh ha w v κ' W' hF s x z hz1
      · rw [Set.indicator_of_notMem fun h' => h (e.1 h')]
        show _ = (UnipotentCompactSetOff S).indicator (fun _ => (1 : ℂ)) z * _ * _
        rw [Set.indicator_of_notMem h, zero_mul, zero_mul])
    (fun g σ hσ => ind_congr _ _ _ _ (mul_mem_XS_iff_of_near S M₂ g σ hσ) (by
      show rs (WhittakerProduct₂ w sh) a₁ (g * σ) * co ((-c : ℤ) : k) 0 v (g * σ) * exp ((s - 1 / 2) * lnd (g * σ)) = _
      rw [l1 σ g hσ, l2 σ g hσ, GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_mul₄ hb.ln, log_norm_det_eq_zero_of_near (hb.bas k) (hb.ln k) M₂ σ hσ, add_zero]))
    (fun g hg => by
      have hgX : g ∈ UnipotentCompactSetOff S := Set.mem_of_indicator_ne_zero hg
      rw [Set.indicator_of_mem hgX] at hg
      have ha1 : a₁ g ≠ 0 := fun h0 => hg (by show WhittakerProduct₂ w sh (up m.le_succ g) * a₁ g * _ * _ = 0; rw [h0]; simp)
      obtain ⟨j, y, σ, hy, hy1, hσ, e⟩ := hcov (fin g) (ginf_fin_eq_one hc g)
        (by rw [ha.dep (fin g) g fun u _ => gv_fin_eq hc u g]; exact ha1)
        ((mem_XS_iff_of_gv_eq S _ _ fun u => gv_fin_eq hc u g).2 hgX)
      exact ⟨j, y, σ, hy, hy1, hσ, e⟩)
    (fun τ => ⟨measurable_archZetaIntegrand₂ _ _ _ (hw τ).1.1 (hW' τ).1, hI τ⟩)
  have e0 : ∫ h in {h | ∀ u ∉ S, NK u h}, H h ∂qm k m 0 = ∫ h, (UnipotentCompactSetOff S).indicator H h ∂qm k m 0 := (integral_indicator hXm).symm
  rw [e0, key]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = b j * _
  simp only [b]
  ring

end GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition
