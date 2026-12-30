import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.RamifiedRelations

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LimitFunctionRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.Proofs₂.L_k37 GeneralLinearForms.Proofs₂.GammaLimitFunction
open GeneralLinearForms.Proofs₂.VanishingCaseRamified (localCharacter_inv_ne_zero cx_eq_one_of_near_one cx_inv_varpi_eq_one exists_level_localTwist localTwist_mid det_singleEntryDiagonal unitMean_twl_eq_akX_mul_cx)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}

theorem shf_unitMean_twl_eq_mul_cx (hm : St_mat) (μ : Measure (v.adicCompletion k)) (ξ : CharactersOfLevelTrivialAt v ϖ t) {i : ℕ} (hi : i < n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (P : ℂ[X]) (g : GL (Fin n) (v.adicCompletion k)) (j : ℕ) :
    auxiliaryTransform P (ak v μ ϖ i (auxiliaryLocalDatum₂ v ξ F) g) j = auxiliaryTransform P (torusCharacterCoeff v μ ξ i F g) j * cx v ξ.1⁻¹ (GeneralLinearGroup.det g) := by
  rw [shf_eq_sum_support, shf_eq_sum_support, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by rw [unitMean_twl_eq_akX_mul_cx hm μ ξ hi]; ring

theorem main : LocalZetaFunction.St_ball → TranslatesPreserveLocalWhittaker → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.St_chr → IwahoriForms.LocalCharactersFiniteUnitary → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → ReductionTheory.St_mat → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.TruncatedOperatorFiniteSum → EventualRecurrenceRootRemoval := by
  intro hball _ hlc hchr _ hb hc _ _ hm _ hfs
  intro k _ _ _ _ v μ _ ϖ t f φ c₀ i l h L F c ξ P ρ hLab _ hPe hρ hE hnE
  obtain ⟨hϖ, ht0, -⟩ := hLab
  obtain ⟨ρ₀, hch⟩ := hchr k v
  have hi : i < f.n := by omega
  obtain ⟨t', t'0, hF⟩ := hPe.ty.lev
  have hMid : Mid (auxiliaryLocalDatum₂ v ξ F) := by
    obtain ⟨s, s0, hs⟩ := exists_level_localTwist (hb k) (hc k f.n) ξ ht0 t'0 hF
    exact localTwist_mid (hb k) hϖ s0 hs
  obtain ⟨Ft', hL⟩ := exF (fun g => auxiliaryTransform P (ak v μ ϖ i (auxiliaryLocalDatum₂ v ξ F) g)) ρ hρ fun g => by
    obtain ⟨k₀, h0⟩ := hE g
    exact ⟨k₀, fun j hj => by rw [← shf_mul_X_sub_C, shf_unitMean_twl_eq_mul_cx hm μ ξ hi, h0 j hj, zero_mul]⟩
  have hL' : IsEventualValue P ρ (ak v μ ϖ i (auxiliaryLocalDatum₂ v ξ F)) Ft' := hL
  have hq : 0 < q v := lt_trans zero_lt_one (GeneralLinearForms.Proofs₂.GammaMultiplicativityPair.q_gt v)
  refine ⟨UntwistedByDeterminant ξ Ft', ⟨by rw [List.length_append, hPe.ty.len]; rfl, fun x hx => ?_, fun y g hy => tp2 hlc hc hm μ ξ hi hMid hρ hL' g (y * g) _ (pB hb F hϖ i hch hPe.ty.ty y g hy),
    fun τ g ht => untwisted_torus_equivariance hb hlc hc hm μ ξ hϖ hi hMid hρ hL' L hPe.ty.len hPe.ty.tor τ g ht, t', t'0, pLev hlc hc hm μ ξ hi hMid hρ hL' hF⟩, fun h0 => hnE fun g => ?_,
    fun m hmφ => pRel hlc hc hm μ ξ hi hMid hρ hL' m (hPe.rel m hmφ),
    fun η => ⟨(hPe.ser η).1, pE hball hfs hlc hb hc hm μ ξ η hϖ ht0 i l h hMid hρ hL' t'0 hF hch (c η) (hPe.ser η).2⟩⟩
  · rcases List.mem_append.1 hx with h1 | h1
    · exact hPe.ty.nz x h1
    · rw [List.mem_singleton.1 h1]
      exact mul_ne_zero hρ (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hq _).ne')
  · obtain ⟨k₀, h1⟩ := hL g
    refine ⟨k₀, fun j hj => ?_⟩
    have h2 : Ft' g = 0 := by
      have := congrFun h0 g
      exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero (localCharacter_inv_ne_zero ξ _))
    have h3 := h1 j hj
    rw [shf_unitMean_twl_eq_mul_cx hm μ ξ hi, h2, mul_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right (localCharacter_inv_ne_zero ξ _)

end GeneralLinearForms.Proofs₂.LimitFunctionRamified
