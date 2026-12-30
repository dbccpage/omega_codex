import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.CongruenceAwayFromPlace
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.TestFunctionConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (uni_inv upperLeftEmbedding_mem_maximalCompact)
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (unipotent_archEmbed superdiagonal_archEmbed)

theorem main : ReductionTheory.ReductionTheoryDef3 → RecurrencesAndSeparation.CoefficientTranslationLinearity → EisensteinSums.FourierCoefficientSlowlyIncreasing → MirabolicExpansion.St_co1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → SymmetricFunctions.St_cos → LocalWhittakerFactorHasLevel → AdditiveCharacterTrivialNearZero → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → GodementJacquet.St_ht → EisensteinSums.ArchimedeanHaarUnimodular → EisensteinSums.St_kern → EisensteinSums.ArchimedeanKernelConvolution → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.FourierCoefficientKeepsSatake → WhittakerRays.St_cut →
  SmoothedTranslateProperties → KernelActionOnWhittakerAtInfinity → UnipotentFactorisationUpperBlock → ComplementaryFactorProperties → OperatorsPassToComplementaryFactor → ExistsCutoffOperatorAndModulus → AdelicIwasawaSplitting → ExistsSmallModulus → ExistsRadiusNearIdentityValue → BallOfRadiusHalfInclusion → ExistsPreparedPair := by
  intro _ hcoL hcoM _ _ _ _ hpsk hb hc hp _ hm hht hhaar hkern hcvE hcoC _ _ hprpE hprK _ hKap hFk1 hCutH hDom hMd hEps hOm k _ _ _ v m c S a b Φ Ξ w w' κ κ' hm0 hvS hUn hA hB hFk hFk'
  have c0 : c ≠ 0 := hUn.1
  obtain ⟨r₁, hr₁⟩ := hA.mg
  obtain ⟨r₂, hr₂⟩ := hB.mg
  obtain ⟨r, hr1, hr2⟩ : ∃ r, r₁ ≤ r ∧ r₂ ≤ r := ⟨max r₁ r₂, le_max_left _ _, le_max_right _ _⟩
  have hΦr : HasModerateGrowthOfOrder r Φ := moderateGrowth_mono₃ hht hr1 hr₁
  have hΞr : HasModerateGrowthOfOrder r Ξ := moderateGrowth_mono₃ hht hr2 hr₂
  have hone := hA.one
  rw [hFk.1 1, map_one] at hone
  obtain ⟨w1, κ1⟩ := mul_ne_zero_iff.1 hone
  have hone' := hB.one
  rw [hFk'.1 1, map_one] at hone'
  obtain ⟨w1', κ1'⟩ := mul_ne_zero_iff.1 hone'
  obtain ⟨MΦ, hMdΦ, hLΦ⟩ := hA.lev
  obtain ⟨MΞ, hMdΞ, hLΞ⟩ := hB.lev
  obtain ⟨cκ, _, _, levκ⟩ := hKap k v (m + 1) r c Φ w κ hΦr hA.inv hFk w1
  obtain ⟨cκ', _, tyκ', levκ'⟩ := hKap k v m r (-c) Ξ w' κ' hΞr hB.inv hFk' w1'
  obtain ⟨ε, ε0, εh, hK', hz⟩ := hEps k (m + 1) m (fun x => κ (jE x)) (fun σ => κ' (jE σ)) (cκ.comp (hc k (m + 1)).cont.2.1) (cκ'.comp (hc k m).cont.2.1)
    (by simpa using κ1) (by simpa using κ1')
  simp only [map_one] at hK' hz
  obtain ⟨⟨ν, hν⟩, _⟩ := hhaar k (m + 1)
  obtain ⟨β, κi, aa, hβm, hβ0, hβs, hβ1, hκim, hκiD, haC, ha1, hau, haS, hker⟩ := hkern k m c r ε ν c0 ε0
  have hKD : KDf r ν κi := ⟨hκim, hκiD⟩
  obtain ⟨ε₂, ε₂0, _, haε, _⟩ := hEps k (m + 1) m (fun _ => 1) aa continuous_const haC one_ne_zero (by rw [ha1]; exact one_ne_zero)
  simp only [ha1, div_one] at haε
  choose tp htp using fun u => hpsk k u c
  have uz : ∀ (M : (Ad k)ˣ) (u : Pl k), pv u M.val ≠ 0 := fun M u => (Units.map (pv u : Ad k →* u.adicCompletion k) M).ne_zero
  obtain ⟨M₀, hMd₀, hM₀⟩ := hMd k (S.erase v) (fun u => pv u MΦ.val * pv u MΞ.val * tp u) fun u => mul_ne_zero (mul_ne_zero (uz _ u) (uz _ u)) (htp u).1
  have l0 : ∀ u ∈ S.erase v, ‖pv u M₀.val‖ ≤ ‖pv u MΦ.val‖ * ‖pv u MΞ.val‖ * ‖tp u‖ := fun u hu => by
    have := hM₀ u hu; rwa [norm_mul, norm_mul] at this
  have l1 : ∀ u ∈ S.erase v, ‖pv u M₀.val‖ ≤ ‖pv u MΦ.val‖ := fun u hu => (l0 u hu).trans (by
    have h1 := hMdΞ.2.1 u; have h2 := (htp u).2.1
    calc _ ≤ ‖pv u MΦ.val‖ * 1 * 1 := by gcongr
      _ = _ := by ring)
  have l2 : ∀ u ∈ S.erase v, ‖pv u M₀.val‖ ≤ ‖pv u MΞ.val‖ := fun u hu => (l0 u hu).trans (by
    have h1 := hMdΦ.2.1 u; have h2 := (htp u).2.1
    calc _ ≤ 1 * ‖pv u MΞ.val‖ * 1 := by gcongr
      _ = _ := by ring)
  have l3 : ∀ u ∈ S.erase v, ‖pv u M₀.val‖ ≤ ‖tp u‖ := fun u hu => (l0 u hu).trans (by
    have h1 := hMdΦ.2.1 u; have h2 := hMdΞ.2.1 u
    calc _ ≤ 1 * 1 * ‖tp u‖ := by gcongr
      _ = _ := by ring)
  obtain ⟨μ, M, hMdM, hμ, hcH⟩ := hCutH k m c (S.erase v) M₀ hm0 c0 hMd₀ fun u hu x hx => (htp u).2.2 x (hx.trans (l3 u hu))
  have hv' : v ∉ S.erase v := Finset.notMem_erase v S
  obtain ⟨hFk₁, hz1⟩ := hFk1 k v (m + 1) r c (S.erase v) ν κi μ Φ w κ (Nat.succ_pos m) hv' hΦr hKD hμ hFk
  have hPrp : IsPreparedAutomorphicVector c S a r (act μ (cvE ν κi Φ)) := hprpE k m r c S a ν κi Φ μ c0 hA hΦr hKD fun y hy =>
    ⟨(hμ y hy).1, fun u hu => (hμ y hy).2 u fun h => hu (Finset.mem_of_mem_erase h)⟩
  obtain ⟨cκ₁, _, tyκ₁, _⟩ := hKap k v (m + 1) r c _ w _ hPrp.mg hPrp.inv hFk₁ w1
  obtain ⟨K₀, K₁, hcv⟩ := hcvE k (m + 1) r ν κi (Nat.succ_pos m) hKD
  obtain ⟨CΦ, hCΦ⟩ := hΦr.2
  have cv := hcv Φ CΦ hΦr.1 hCΦ
  have hW : co c 0 (act μ (cvE ν κi Φ)) = act μ (co c 0 (cvE ν κi Φ)) := hcoL k (m + 1) c 0 μ _ cv.1
  have LevΛ : Lev Set.univ MΦ (co c 0 (cvE ν κi Φ)) := (hcoM k (m + 1) r c (cvE ν κi Φ) 0 ⟨cv.1, K₀ * CΦ, cv.2.1⟩).2 MΦ (cv.2.2.2.2.1 MΦ hLΦ)
  have coC := hcoC k (m + 1) c (cvE ν κi Φ) (m + 1) cv.1 (cv.2.2.2.1 (m + 1) hA.inv) 0 (Nat.zero_le _)
  have hΛ : ∀ σ, co c 0 (cvE ν κi Φ) (jE (up m.le_succ σ)) = aa σ * (w 1 * ∫ x, κ (jE x) * β x ∂ν) := by
    intro σ
    have h1 := hprK k m r c ν β κi aa hKD hker Φ hΦr hA.inv 1 (map_one _) σ
    simp only [one_mul] at h1
    rw [h1]
    congr 1
    rw [← integral_const_mul]
    congr 1; funext x
    rw [hFk.1, ((hc k (m + 1)).jE x).2 v]; ring
  have st := star hc hp hm hDom c M₀ M (act μ (cvE ν κi κ)) κ' aa (∫ x, κ (jE x) * β x ∂ν) (inv_of hp hm v c _ κ' tyκ₁ tyκ')
    (fun g k₀ h1 h2 h3 => by
      rw [map_mul]
      exact hz1 (up m.le_succ k₀) (by rw [archComponent_upperBlock_eq hm, h1, map_one]) (fun u hu => by rw [localComponent_upperBlock hm, h2 u hu, map_one])
        (fun g => levκ MΦ hLΦ (up m.le_succ k₀) g (by rw [archComponent_upperBlock_eq hm, h1, map_one])
          (k0_lev hb hc hMdΦ (fun u hu => by rw [localComponent_upperBlock hm, h2 u hu, map_one]) fun u => by rw [localComponent_upperBlock hm]; exact upperLeftEmbedding_mem_maximalCompact hc hm u (h3 u))) _)
    (fun g k₀ h1 h2 h3 => levκ' MΞ hLΞ k₀ g h1 (k0_lev hb hc hMdΞ h2 h3))
    (cut_of hc hm v c hv' M₀ M μ _ _ _ w w1 aa _ hFk₁.1 hW hΛ
      (hcH _ (fun y g hy => LevΛ y g (near_mono hy l1)) fun y g hy _ => coC.2.2.1 y g (((hm _ _).z0 y).2.2.1.1 (((hm _ _).z0 y).2.1.2 hy))))
    (fun b g hb' hO => unipotent_equivariant_of_localComponent_eq_one hm v (-c) κ' tyκ' b g hb' (hO.2 v (by simpa using hv')))
    (fun η g hη => levκ' MΞ hLΞ η g (archComponent_eq_one_of_near hη) fun u _ => near_lev hη l2 u)
  have f := fin3 hc hp hm hOm c M (fun h => act μ (cvE ν κi κ) (up m.le_succ h) * κ' h) κ' aa (∫ x, κ (jE x) * β x ∂ν) (κ 1) (κ' 1) ε (min ε ε₂) st.1 (st.2 _) haS hau
    (fun u σ hu => by rw [map_mul, unipotent_equivariant_of_localComponent_eq_one hm v (-c) κ' tyκ' _ _ (unipotent_archEmbed hu) (((hc k m).jE u).2 v), superdiagonal_archEmbed hb hc hm])
    εh (min_le_left _ _) κ1 κ1' (hz ν β hβm hβ0 hβs hβ1) hK' fun σ hσ => haε σ (hσ.trans (min_le_right _ _))
  exact ⟨r, _, _, κ 1 * κ' 1, min ε ε₂, M, hPrp, hΞr, hFk₁, mul_ne_zero κ1 κ1', lt_min ε0 ε₂0, (min_le_left _ _).trans εh,
    ⟨hMdM.1, hMdM.2.1, fun u hu => absurd (Set.mem_univ u) hu⟩, (cκ₁.comp cont_up).mul cκ',
    fun y g hy => inv_of hp hm v c _ κ' tyκ₁ tyκ' y g (((hm _ _).z0 y).2.1.2 hy), f.1, f.2.1, f.2.2⟩

end GeneralLinearForms.Proofs₂.TestFunctionConstruction
