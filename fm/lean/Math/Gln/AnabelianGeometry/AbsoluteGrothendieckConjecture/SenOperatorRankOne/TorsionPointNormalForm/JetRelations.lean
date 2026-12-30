import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.Statement

namespace AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Filter Topology Matrix

noncomputable section

section Alg

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

def jetRelationFactorProduct (D D' : Matrix n n K) (α : K) : Matrix (n ⊕ n) (n ⊕ n) K :=
  fromBlocks D 0 D' (1 + α • D) * fromBlocks (D - 1) 0 D' (α • D) *
    fromBlocks (D - (1 + α) • 1) 0 D' (α • (D - 1))

theorem one_eq_fromBlocks_one_zero_zero_one : (1 : Matrix (n ⊕ n) (n ⊕ n) K) = fromBlocks 1 0 0 1 := fromBlocks_one.symm

theorem smul_one_blocks (c : K) :
    c • (1 : Matrix (n ⊕ n) (n ⊕ n) K) = fromBlocks (c • 1) 0 0 (c • 1) := by
  rw [one_eq_fromBlocks_one_zero_zero_one, fromBlocks_smul, smul_zero]

theorem fromBlocks_cubic_eq_smul_jetRelationFactors (D D' : Matrix n n K) (c : K) :
    (fromBlocks (1 + c • D) 0 (c • D') ((1 + c) • (1 + c • D)) - 1) *
        (fromBlocks (1 + c • D) 0 (c • D') ((1 + c) • (1 + c • D)) - (1 + c) • 1) *
        (fromBlocks (1 + c • D) 0 (c • D') ((1 + c) • (1 + c • D)) - (1 + c) ^ 2 • 1) =
      c ^ 3 • jetRelationFactorProduct D D' (1 + c) := by
  have e1 : fromBlocks (1 + c • D) 0 (c • D') ((1 + c) • (1 + c • D)) - 1 =
      c • fromBlocks D 0 D' (1 + (1 + c) • D) := by
    rw [one_eq_fromBlocks_one_zero_zero_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1 <;> module
  have e2 : fromBlocks (1 + c • D) 0 (c • D') ((1 + c) • (1 + c • D)) - (1 + c) • 1 =
      c • fromBlocks (D - 1) 0 D' ((1 + c) • D) := by
    rw [smul_one_blocks, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1 <;> module
  have e3 : fromBlocks (1 + c • D) 0 (c • D') ((1 + c) • (1 + c • D)) - (1 + c) ^ 2 • 1 =
      c • fromBlocks (D - (1 + (1 + c)) • 1) 0 D' ((1 + c) • (D - 1)) := by
    rw [smul_one_blocks, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1 <;> module
  rw [e1, e2, e3, jetRelationFactorProduct, smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  ring

theorem jetRelationFactorProduct_one (e B : Matrix n n K) (he : e * e = e) (h0 : jetRelationFactorProduct e B 1 = 0) :
    (1 - e) * B * e = 0 := by
  unfold jetRelationFactorProduct at h0
  simp only [one_smul, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at h0
  rw [← fromBlocks_zero] at h0
  have h21 := (fromBlocks_inj.1 h0).2.2.1
  rw [add_smul, one_smul] at h21
  have key : (1 - e) * B * e =
      -((B * (e - 1) + (1 + e) * B) * (e - (1 + 1)) + (1 + e) * e * B) +
        B * (e * e - e) + (e * e - e) * B := by noncomm_ring
  rw [key, h21, he, sub_self, Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, add_zero]

end Alg

section Lim

variable (p : ℕ) [Fact p.Prime]

instance neBot_nhdsNE_one_padicInt : (𝓝[≠] (1 : ℤ_[p])).NeBot := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨1 + (p : ℤ_[p]) ^ k, ?_, ?_⟩
  · rw [Set.mem_compl_singleton_iff, Ne, add_eq_left]
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, PadicInt.norm_p_pow, _root_.zpow_neg, zpow_natCast,
      ← inv_pow]
    exact hk

theorem eventually_nhdsNE_one_isOneModPow (N : ℕ) : ∀ᶠ a in 𝓝[≠] (1 : ℤ_[p]), isOneModPow p N a ∧ a ≠ 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (eventually_nhdsWithin_of_eventually_nhds ?_).and self_mem_nhdsWithin
  rw [Metric.eventually_nhds_iff]
  refine ⟨(p : ℝ) ^ (-(N : ℤ)), zpow_pos hp0 _, fun a ha => ?_⟩
  rw [dist_eq_norm] at ha
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (a - 1) N).1 ha.le
  exact Ideal.mem_span_singleton.1 this

theorem injective_rankOneBaseCp_iota : Function.Injective (rankOneBaseCp p).ι := by
  intro x y h
  have h' : (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq (x : ℚ_[p]) = (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq (y : ℚ_[p]) := h
  exact Subtype.val_injective ((AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq.injective h')

end Lim

attribute [local irreducible] jetRelationFactorProduct in
theorem rel_of_lim (hlim : diffQuotLimitAtPoint) : torsionPointRelations := by
  intro hS2n p _ hp3 R m0 U hG T hT hST n m ζ hζ hζr
  obtain ⟨hD, hD'⟩ := hlim hS2n p hp3 R m0 U hG T hT hST n (ζ - 1) hζr
  obtain ⟨N, -, -, hN⟩ := hG.2.2.2.2 m ζ hζ
  set e := T.map (seriesEvalCp (ζ - 1)) with he_def
  set B := T.map (fun f => seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 f)) with hB_def
  obtain ⟨Df, hDf⟩ : ∃ Df : ℤ_[p] → Matrix (Fin R) (Fin R) ℂ_[p],
      Df = fun a => ((rankOneBaseCp p).ι (a - 1))⁻¹ • ((U a).map (padicSeriesEval p (ζ - 1)) - 1) := ⟨_, rfl⟩
  obtain ⟨Df', hDf'⟩ : ∃ Df' : ℤ_[p] → Matrix (Fin R) (Fin R) ℂ_[p],
      Df' = fun a => ((rankOneBaseCp p).ι (a - 1))⁻¹ •
        (U a).map (fun f => padicSeriesEval p (ζ - 1) (MvPowerSeries.pderiv (R := ℤ_[p]) (0 : Fin 1) f)) :=
    ⟨_, rfl⟩
  rw [← hDf] at hD
  rw [← hDf'] at hD'
  have hι : Tendsto (fun a : ℤ_[p] => (rankOneBaseCp p).ι a) (𝓝[≠] 1) (𝓝 1) := by
    have := ((rankOneBaseCp p).ι_cont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {(1 : ℤ_[p])}ᶜ))
    rwa [map_one] at this
  have key : ∀ᶠ a in 𝓝[≠] (1 : ℤ_[p]), Df a * (Df a - 1) = 0 ∧
      jetRelationFactorProduct (Df a) (Df' a) ((rankOneBaseCp p).ι a) = 0 := by
    filter_upwards [eventually_nhdsNE_one_isOneModPow p N] with a ⟨hga, ha1⟩
    obtain ⟨c, hc⟩ : ∃ c, c = (rankOneBaseCp p).ι (a - 1) := ⟨_, rfl⟩
    have hc0 : c ≠ 0 := by
      intro h0
      apply ha1
      have : a - 1 = 0 := injective_rankOneBaseCp_iota p (by rw [← hc, h0, map_zero])
      exact sub_eq_zero.1 this
    have hα : (rankOneBaseCp p).ι a = 1 + c := by
      rw [hc, map_sub, map_one]; ring
    have hV : cocycleFibre p U ζ a = 1 + c • Df a := by
      rw [hDf]
      show _ = 1 + c • (((rankOneBaseCp p).ι (a - 1))⁻¹ • ((U a).map (padicSeriesEval p (ζ - 1)) - 1))
      rw [← hc, smul_smul, mul_inv_cancel₀ hc0, one_smul, cocycleFibre]
      abel
    have hV' : cocycleDerivFibre p U ζ a = c • Df' a := by
      rw [hDf']
      show _ = c • (((rankOneBaseCp p).ι (a - 1))⁻¹ •
        (U a).map (fun f => padicSeriesEval p (ζ - 1) (MvPowerSeries.pderiv (R := ℤ_[p]) (0 : Fin 1) f)))
      rw [← hc, smul_smul, mul_inv_cancel₀ hc0, one_smul]
      rfl
    obtain ⟨h1, h2⟩ := hN a hga
    constructor
    · rw [hV, hα] at h1
      have e1 : (1 + c • Df a - 1) * (1 + c • Df a - (1 + c) • 1) = (c * c) • (Df a * (Df a - 1)) := by
        rw [← smul_mul_smul_comm]
        congr 1
        · abel
        · module
      rw [e1] at h1
      exact (smul_eq_zero.1 h1).resolve_left (mul_ne_zero hc0 hc0)
    · have hW : cocycleFirstJetAction p U ζ a = fromBlocks (1 + c • Df a) 0 (c • Df' a) ((1 + c) • (1 + c • Df a)) := by
        rw [cocycleFirstJetAction, hV, hV', hα]
      rw [hW, hα, fromBlocks_cubic_eq_smul_jetRelationFactors] at h2
      rw [hα]
      exact (smul_eq_zero.1 h2).resolve_left (pow_ne_zero 3 hc0)
  have hlim1 : Tendsto (fun a => Df a * (Df a - 1)) (𝓝[≠] 1) (𝓝 (e * (e - 1))) :=
    hD.mul (hD.sub_const 1)
  have hcont : Continuous (fun q : Matrix (Fin R) (Fin R) ℂ_[p] × Matrix (Fin R) (Fin R) ℂ_[p] × ℂ_[p] =>
      jetRelationFactorProduct q.1 q.2.1 q.2.2) := by
    unfold jetRelationFactorProduct
    fun_prop
  have hpair : Tendsto (fun a => (Df a, Df' a, (rankOneBaseCp p).ι a)) (𝓝[≠] 1) (𝓝 (e, B, 1)) :=
    hD.prodMk_nhds (hD'.prodMk_nhds hι)
  have hlim2 : Tendsto (fun a => jetRelationFactorProduct (Df a) (Df' a) ((rankOneBaseCp p).ι a)) (𝓝[≠] 1)
      (𝓝 (jetRelationFactorProduct e B 1)) :=
    (hcont.tendsto (e, B, 1)).comp hpair
  have z1 : e * (e - 1) = 0 :=
    tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr' (key.mono fun a h => h.1.symm))
  have z2 : jetRelationFactorProduct e B 1 = 0 :=
    tendsto_nhds_unique hlim2 (tendsto_const_nhds.congr' (key.mono fun a h => h.2.symm))
  have hee : e * e = e := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at z1
    exact z1
  exact ⟨hee, jetRelationFactorProduct_one e B hee z2⟩

end

end AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm
