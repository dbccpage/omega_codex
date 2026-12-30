import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelCuts.ZetaIwasawaPart

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelZetaEulerProduct
open GeneralLinearForms.Proofs₂.GlobalZetaIntegrand (co_facts continuous_exp_mul_logNormDet H_int H_inv tensor_card norm_le_of_mem_multisetTensor rel)
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem continuous_of_zetaIntegral {k : Type} [Field k] [NumberField k] {m : ℕ} {S : Finset (Pl k)} {a κ : G k m → ℂ} {z : ℂ → ℂ} (h : LevelCuts.IsNonnegativeFiniteZetaSum S a κ z) : Continuous z := by
  obtain ⟨N, c, y, -, h, -⟩ := h
  rw [funext h]
  fun_prop

theorem main : ConverseTheoremPreliminaries.St_base → GammaMultiplicativity.GaugeIntegrableFarRight → GammaMultiplicativity.WhittakerProductIntegrable → ArchimedeanConverse.RankinSelbergEulerFactorisation → ArchimedeanConverse.EulerProductConvergesRightHalfPlane → ArchimedeanConverse.RankinSelbergUnramifiedComputation → ArchimedeanConverse.IntegralOverOneUnipotentClass → ArchimedeanConverse.RealLocalIntegralConverges → LevelCuts.St_znS → LevelCuts.ZetaIntegralLargeRealPart := by
  intro hb hL1 hwh heZ heC hloc hkC hcv hnS k _ _ _ _ A m ν c S M a b κ' sh a₁ h0 hc hA hν hU hsh ha1 hbb ⟨Cb, hCb⟩
  obtain ⟨z, dz, hz⟩ := zeta_iwasawa_part hb hkC hnS k A m ν c S M a κ' sh a₁ h0 hc hA hν hU hsh ha1
  obtain ⟨σE, mE, cE⟩ := heC k S (fun u => ten (a u) (b u)) ((m + 1) * m) (2 + Cb) (fun u hu =>
    ⟨by rw [tensor_card, (hsh.sat u hu).1.1, (hbb u hu).1],
      norm_le_of_mem_multisetTensor _ _ _ _ (lt_trans one_pos (GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality.one_lt_q u)) (fun z hz => ((hsh.sat u hu).2 z hz).2) (hCb u hu)⟩)
  refine ⟨fun s => z s * ∏' u : {u // u ∉ S}, (eulerFactorPolynomial (ten (a u) (b u)) (qs u.1 s))⁻¹, z, ⟨σE, (continuous_of_zetaIntegral dz).continuousOn.mul cE⟩, dz,
    fun Λ hΛ => ⟨2, fun s hs => congrArg (z s * ·) (hΛ s hs).tprod_eq⟩, ?_⟩
  intro v W' w hvc ⟨C0, hC0⟩ hq hlev hsat hF hW' hw hG hN
  obtain ⟨σ0, hσ0⟩ := hL1 k m _ 0 hG
  choose σf hσf using fun τ => hcv m ν hν (c : ℝ) (w τ) (W' τ) (hw τ).1 (by simpa using hW' τ) (by rcases hc with rfl | rfl <;> simp)
  obtain ⟨σ1, hσ1⟩ := (Finset.univ.image σf).exists_le
  refine ⟨max (max σE (σ0 + 1 / 2)) σ1, fun s hs => ?_⟩
  have s1 : σ1 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have s2 : σE < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
  have s3 : σ0 + 1 / 2 < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
  have i1 : ∀ τ, INi volume ν (archZetaIntegrand m.le_succ (w τ) (W' τ) s) := fun τ =>
    hσf τ s (lt_of_le_of_lt (hσ1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ τ))) s1)
  refine ⟨i1, ?_⟩
  have nk := hz v W' w s hvc ⟨C0, hC0⟩ hq hlev (fun u hu => (hsat u hu).2.1) hF hW' hw hG hN i1
  unfold zt
  by_cases hne : ∃ g, co ((-c : ℤ) : k) 0 v g ≠ 0
  · have cf := co_facts hb ((-c : ℤ) : k) v hvc C0 hC0 hq
    have ec : ((-c : ℤ) : k) = -(c : k) := Int.cast_neg c
    have hint : Integrable (fun h => rs (ArchimedeanConverse.WhittakerProduct₂ w sh) a₁ h * co ((-c : ℤ) : k) 0 v h * exp ((s - 1 / 2) * lnd h)) (qm k m 0) := by
      rw [ec]
      refine H_int hb hwh (c : k) _ v (s - 1 / 2) hG.1 hN hvc C0 hC0 hq ?_
      have := hσ0 (s.re - 1 / 2) (by linarith)
      simpa using this
    have := heZ k m S (fun h => rs (ArchimedeanConverse.WhittakerProduct₂ w sh) a₁ h * co ((-c : ℤ) : k) 0 v h * exp ((s - 1 / 2) * lnd h)) (fun u => eulerFactorPolynomial (ten (a u) (b u)) (qs u s)) _
      ((hG.1.mul cf.1).mul (continuous_exp_mul_logNormDet hb _)).measurable (H_inv hb (c : k) _ _ _ hN (ec ▸ cf.2)) hint (fun u hu => ?_) (mE s s2).hasProd
    · rw [this, nk]; ring
    · obtain ⟨ϖ, c0, hϖ, r1, r2⟩ := hloc k m c S a sh v h0 hc hU hsh hvc hq hne u hu (b u) (hsat u hu) (hbb u hu).2
      exact ⟨ϖ, fun l => c0 l * exp ((s - 1 / 2) * lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ l j) : G k m)), hϖ,
        fun g l hg => rel hb A hA S (c : k) a₁ ha1 w sh _ _ u hu _ g (c0 l) (r1 g l hg), fun L hL => r2 s L hL⟩
  · push Not at hne
    simp only [hne, mul_zero, zero_mul, integral_zero] at nk ⊢
    rw [mul_right_comm, ← nk, zero_mul]

end GeneralLinearForms.Proofs₂.LevelZetaEulerProduct
