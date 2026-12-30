import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerType
open NumberField Matrix MeasureTheory Filter Topology
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open SymplecticTransfer SymplecticTransfer.E2
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext
variable {K : Type} [Field K] [NumberField K] {k j : ℕ} {v : AdelicSymplecticBasics.Pl K}

variable (k v) in
abbrev IwasawaCoordinates := (Fin k → ℤ) × IntegralGLSubgroup v (Fin k)

variable (k v) in
abbrev iwasawaCoordinateMeasure : Measure (IwasawaCoordinates k v) := Measure.count.prod (normalizedHaar _ Set.univ)

def iwasawaCoordFunction (f : GG k v → ℂ) (p : IwasawaCoordinates k v) : ℂ := ((δnh v p.1 ^ 2)⁻¹ : ℝ) * f (tμ k v p.1 * p.2.1)

def term (f : GG k v → ℂ) (μ : Fin k → ℤ) : ℂ := ((δnh v μ ^ 2)⁻¹ : ℝ) * ∫ κ : IntegralGLSubgroup v (Fin k), f (tμ k v μ * κ.1) ∂normalizedHaar _ Set.univ

theorem unipotentQuotientIntegral_eq_tsum (f : GG k v → ℂ) : AutomorphicRepresentationsGL.intN f = ∑' μ, term f μ := rfl

theorem integral_iwasawa_eq {f : GG k v → ℂ} (h : Integrable (iwasawaCoordFunction f) (iwasawaCoordinateMeasure k v)) : ∫ p, iwasawaCoordFunction f p ∂iwasawaCoordinateMeasure k v = AutomorphicRepresentationsGL.intN f := by
  rw [integral_prod _ h, integral_countable h.integral_prod_left, unipotentQuotientIntegral_eq_tsum]
  simp only [count_real_singleton, one_smul, iwasawaCoordFunction, term, integral_const_mul]

theorem summable_term {f : GG k v → ℂ} (c : Continuous f) (h : Integrable f (mN k v)) : Summable (term f) :=
  (hasSum_integral_measure h).summable.congr fun μ => by
    rw [integral_smul_nnreal_measure, integral_map (LocalHarmonicAnalysis.MirabolicRankinSelberg.mt μ).aemeasurable c.aestronglyMeasurable, NNReal.smul_def,
      Real.coe_toNNReal _ (by positivity), Complex.real_smul, term]

theorem integrable_iwasawa_of_summable {f : GG k v → ℂ} (c : Continuous f) (h : Summable (term fun g => (‖f g‖ : ℂ))) : Integrable (iwasawaCoordFunction f) (iwasawaCoordinateMeasure k v) := by
  have cc (μ) : Continuous fun κ => iwasawaCoordFunction f (μ, κ) := by unfold iwasawaCoordFunction; dsimp only; fun_prop
  refine (integrable_prod_iff (measurable_from_prod_countable_right fun μ => (cc μ).measurable).aestronglyMeasurable).2
    ⟨.of_forall fun μ => (cc μ).integrable_of_hasCompactSupport (.of_compactSpace _), integrable_count_iff.2 (h.norm.congr fun μ => ?_)⟩
  simp only [term, iwasawaCoordFunction, norm_mul, integral_const_mul, integral_complex_ofReal, Complex.norm_real, norm_norm]

variable (k v j) in
def ball : (Fin (k + 1) → Fv K v) → ℂ := (bl (eA _ _) (-j)).1

variable (k v j) in
def ballMass : ℂ := ∫ κ : IntegralGLSubgroup v (Fin (k + 1)), ball k j v (eA _ _ ᵥ* κ.1.val) ∂normalizedHaar _ Set.univ

theorem ball_cont : Continuous (ball k j v) := (bl _ _).2.1.continuous

variable {G : GG (k + 1) v → ℂ}

theorem term_ext (hj : 0 < j) (hc : Continuous G) (hN : ∀ u, UniT u → ∀ g, G (u * g) = G g) (hK : ∀ κ ∈ PrincipalCongruenceSubgroupGL v _ j, ∀ g, G (g * κ) = G g) (μ : Fin k → ℤ) :
    term (fun g => G g * ball k j v (eA _ _ ᵥ* g.val) * nd 1 g) (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (k + 1) μ) = ballMass k j v * term (fun g => G (emb k.le_succ g)) μ := by
  have sm (w : Fin (k + 1) → ℤ) : ∑ i, w i * LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (k + 1) μ i = ∑ i : Fin k, w i.castSucc * μ i := by simp [Fin.sum_univ_castSucc, LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
  have := LocalHarmonicAnalysis.WhittakerTypeLFactors.inner_step (fun g => G (emb k.le_succ (tμ k v μ) * g)) (by fun_prop) (fun u g => by
    rw [← mul_assoc, embed_mul_columnUnipotent, mul_assoc, hN _ (uniT_xk _ _)]) hj fun κ h g => by rw [← mul_assoc, hK κ h]
  have n1 (κ : IntegralGLSubgroup v (Fin (k + 1))) : nd 1 (emb k.le_succ (tμ k v μ) * κ.1) = nd 1 (tμ k v μ) := by
    rw [normDetPow_mul, normDetPow_of_mem_integralGL _ κ.2, mul_one, nd, emb_det]; rfl
  simp only [term, ball, ballMass, ← emb_t k.le_succ, n1, integral_mul_const, Units.val_mul, ← vecMul_vecMul, eA_vecMul_emb, this, map_mul]
  have : (((δnh v (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (k + 1) μ) ^ 2)⁻¹ : ℝ) : ℂ) = ((δnh v μ ^ 2)⁻¹ : ℝ) * (nd 1 (tμ k v μ))⁻¹ := by
    rw [nd, Complex.cpow_one, norm_det_tμ, auxiliarySquare, auxiliarySquare, sm, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      ← zpow_add₀ (residueCard_ne_zero₄ v), ← neg_add, ← Finset.sum_add_distrib]
    congr 5; funext i; simp; ring
  rw [this]
  have := normDetPow_ne_zero 1 (tμ k v μ)
  field_simp

theorem ext_injective : Function.Injective (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (k + 1) : (Fin k → ℤ) → _) := fun a b e => funext fun i => by
  simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext] using congrFun e i.castSucc

theorem unipotentQuotientIntegral_ball (hj : 0 < j) (hc : Continuous G) (hN : ∀ u, UniT u → ∀ g, G (u * g) = G g) (hK : ∀ κ ∈ PrincipalCongruenceSubgroupGL v _ j, ∀ g, G (g * κ) = G g) :
    AutomorphicRepresentationsGL.intN (fun g => G g * ball k j v (eA _ _ ᵥ* g.val) * nd 1 g) = ballMass k j v * AutomorphicRepresentationsGL.intN fun g => G (emb k.le_succ g) := by
  rw [unipotentQuotientIntegral_eq_tsum, unipotentQuotientIntegral_eq_tsum, ← tsum_mul_left, ← ext_injective.tsum_eq fun μ h => ?_]
  · exact tsum_congr (term_ext hj hc hN hK)
  by_cases z : μ (Fin.last k) = 0
  · exact ⟨fun i => μ i.castSucc, funext fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext, z]⟩
  refine absurd (mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun κ => ?_))) h
  refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (by_contra fun b => z ?_)) _
  obtain ⟨κ1, k1, k2⟩ := trK hj (norm_sub_le_of_bl_ne_zero b)
  have := congrArg norm k2
  rw [Units.val_mul, ← vecMul_vecMul, norm_vecMul_K κ.2, norm_vecMul_K (principalCongruenceSubgroupGL_le₄ _ k1),
    show eA (k + 1) _ ᵥ* (tμ (k + 1) v μ).val = (unif v ^ μ (Fin.last k)).val • eA (k + 1) (Fv K v) from funext fun i => by
      rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂]; simp [tμ, diagonalGL_val, diagonal_apply, eA, Fin.ext_iff, eq_comm], norm_smul, norm_unif_zpow] at this
  have e0 : ‖eA (k + 1) (Fv K v)‖ ≠ 0 := norm_ne_zero_iff.2 fun e => by simpa [eA] using congrFun e (Fin.last k)
  simpa [zpow_eq_one_iff_right₀ (residueCard_pos₃ v).le (one_lt_residueCard₇ v).ne'] using (mul_left_eq_self₀.1 this.symm).resolve_right e0

theorem integrable_of_ball (hj : 0 < j) (hc : Continuous G) (hN : ∀ u, UniT u → ∀ g, G (u * g) = G g) (hK : ∀ κ ∈ PrincipalCongruenceSubgroupGL v _ j, ∀ g, G (g * κ) = G g)
    (h : Integrable (fun g => G g * ball k j v (eA _ _ ᵥ* g.val) * nd 1 g) (mN (k + 1) v)) :
    Integrable (iwasawaCoordFunction fun g => G (emb k.le_succ g)) (iwasawaCoordinateMeasure k v) := by
  have c : Continuous fun g => (‖G g‖ : ℂ) := by fun_prop
  have s := summable_term (f := fun g => (‖G g‖ : ℂ) * ball k j v (eA _ _ ᵥ* g.val) * nd 1 g)
    ((c.mul (ball_cont.comp (continuous_const.matrix_vecMul Units.continuous_val))).mul (continuous_normDetPow 1))
    ((h.norm.ofReal (𝕜 := ℂ)).congr (.of_forall fun g => by simp only [ball, ballIndicator_apply, nd]; split_ifs <;> simp))
  exact integrable_iwasawa_of_summable (hc.comp (emb_cont _)) ((summable_mul_left_iff (LocalHarmonicAnalysis.WhittakerTypeLFactors.integral_ballIndicator_ne_zero (v := v) (k := k) hj)).1
    ((s.comp_injective ext_injective).congr (term_ext hj c (fun u hu g => by rw [hN u hu]) fun u hu g => by rw [hK u hu])))

theorem integral_vecMul {κ : GG k v} (h : κ ∈ IntegralGLSubgroup v (Fin k)) (Φ : (Fin k → Fv K v) → ℂ) : ∫ x, Φ (x ᵥ* κ.val) ∂integralVectorHaar k v = ∫ x, Φ x ∂integralVectorHaar k v := by
  let f : (Fin k → Fv K v) ≃ₜ+ (Fin k → Fv K v) :=
    { toFun := (· ᵥ* κ.val), invFun := (· ᵥ* κ⁻¹.val)
      left_inv := fun x => by simp only [vecMul_vecMul, Units.mul_inv, vecMul_one]
      right_inv := fun x => by simp only [vecMul_vecMul, Units.inv_mul, vecMul_one]
      map_add' := add_vecMul _
      continuous_toFun := continuous_id.matrix_vecMul continuous_const, continuous_invFun := continuous_id.matrix_vecMul continuous_const }
  have me : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
  have e := Measure.isAddLeftInvariant_eq_smul ((integralVectorHaar k v).map f) (integralVectorHaar k v)
  generalize Measure.addHaarScalarFactor ((integralVectorHaar k v).map f) (integralVectorHaar k v) = c at e
  have := congrArg (· {x | ‖x‖ ≤ 1}) e
  have nf (x) : ‖f x‖ = ‖x‖ := norm_vecMul_K h x
  simp only [me.map_apply, Set.preimage_setOf_eq, nf, Measure.smul_apply, vectorVolume_unitBall] at this
  obtain rfl : c = 1 := by simpa [ENNReal.smul_def] using this.symm
  rw [one_smul] at e
  exact MeasurePreserving.integral_comp ⟨me.measurable, e⟩ me Φ

variable (k v) in
theorem exists_ballMass : ∃ c : ℂ, c ≠ 0 ∧ ∀ j, 0 < j → ∫ x, ball k j v x ∂integralVectorHaar (k + 1) v = c * ballMass k j v := by
  let O := Set.range fun κ : IntegralGLSubgroup v (Fin (k + 1)) => eA _ _ ᵥ* κ.1.val
  have cO : IsCompact O := isCompact_range (continuous_const.matrix_vecMul (Units.continuous_val.comp continuous_subtype_val))
  refine ⟨(integralVectorHaar (k + 1) v).real O, Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨?_, cO.measure_ne_top⟩), fun j hj => ?_⟩
  · refine (Measure.measure_pos_of_mem_nhds _ (mem_of_superset (Metric.closedBall_mem_nhds (eA _ _) (zpow_pos (residueCard_pos₃ v) (-(1 : ℕ)))) fun x hx => ?_)).ne'
    obtain ⟨κ, a, b⟩ := trK one_pos (mem_closedBall_iff_norm.1 hx)
    exact ⟨⟨κ, principalCongruenceSubgroupGL_le₄ _ a⟩, b⟩
  have out (κ : IntegralGLSubgroup v (Fin (k + 1))) (x) (hx : x ∉ O) : ball k j v (x ᵥ* κ.1.val) = 0 := by_contra fun ne => by
    obtain ⟨κ', a, b⟩ := trK hj (norm_sub_le_of_bl_ne_zero ne)
    refine hx ⟨⟨κ', principalCongruenceSubgroupGL_le₄ _ a⟩ * κ⁻¹, ?_⟩
    show _ ᵥ* (κ'.val * κ.1⁻¹.val) = x
    rw [← vecMul_vecMul, b, vecMul_vecMul, Units.mul_inv, vecMul_one]
  have sw := integral_integral_swap (μ := normalizedHaar (IntegralGLSubgroup v (Fin (k + 1))) Set.univ) (ν := integralVectorHaar (k + 1) v) (f := fun κ x => ball k j v (x ᵥ* κ.1.val))
    (Continuous.integrable_of_hasCompactSupport
      (ball_cont.comp (continuous_snd.matrix_vecMul (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst))))
      (.intro (isCompact_univ.prod cO) fun p hp => out p.1 p.2 fun m => hp ⟨trivial, m⟩))
  simp only [fun κ : IntegralGLSubgroup v (Fin (k + 1)) => integral_vecMul κ.2 (ball k j v), integral_const, probReal_univ, one_smul] at sw
  rw [sw, ← Complex.real_smul, ← integral_indicator_const _ cO.measurableSet]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases m : x ∈ O
  · rw [Set.indicator_of_mem m]
    obtain ⟨κ, rfl⟩ := m
    rw [ballMass, ← integral_mul_left_eq_self _ κ]
    simp only [vecMul_vecMul, Subgroup.coe_mul, Units.val_mul]
  · simp only [Set.indicator_of_notMem m, out _ x m, integral_zero]

end ArtinSoluble.X.A12.Norm
