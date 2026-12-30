import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalLines.CoefficientCongruence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinOnVerticalLine
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

attribute [-instance] RamanujanSelberg.instMeasurableSpaceForallBlkAd
variable {k : Type} [Field k] [NumberField k] {i l n j : ℕ}

theorem sup_cont : Continuous fun X : Blk n j → Ad k => sup 0 (uni X : G k n) := by
  unfold sup
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ => ?_
  split_ifs
  · show Continuous fun X : Blk n j → Ad k => (1 + blk X : Matrix _ _ (Ad k)) a c
    simp only [Matrix.add_apply, blk, of_apply]
    split_ifs <;> fun_prop
  · exact continuous_const

theorem isClosed_congruenceBlockSet (hb : St_bas) (S : Finset (Pl k)) (M : (Ad k)ˣ) : IsClosed (AdelicBlockBox S M : Set (Blk (i + l) l → Ad k)) := by
  have : (AdelicBlockBox S M : Set (Blk (i + l) l → Ad k)) = ⋂ p, ⋂ v, {X | ‖pv v (X p)‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1} := by
    ext X; simp [AdelicBlockBox]
  rw [this]
  refine isClosed_iInter fun p => isClosed_iInter fun v => isClosed_le ?_ continuous_const
  exact (((hb k).cont.2.2 v).1.comp (continuous_apply p)).norm

theorem integrable_whittakerIntegrand [AdeleTopologyProperties k] (hps : St_psi) (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ) (g : G k (i + l))
    (h : Integrable (fun X : Blk (i + l) l → Ad k => sec S M b W W' z (wb i l * uni X * g)) (muP k _)) : Integrable (UnfoldedWhittakerIntegrand c S M b W W' z g) (muP k _) := by
  have hc : Continuous fun X : Blk (i + l) l → Ad k => conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l)))) :=
    continuous_conj.comp ((hps k).2.2.1.comp (continuous_const.mul sup_cont))
  refine h.mono (h.aestronglyMeasurable.mul hc.aestronglyMeasurable) (ae_of_all _ fun X => ?_)
  show ‖sec S M b W W' z (wb i l * uni X * g) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))))‖ ≤ _
  rw [norm_mul, RCLike.norm_conj, (hps k).2.1, mul_one]

theorem shiftV [AdeleTopologyProperties k] (hb : St_bas) (havg : St_avg) (S : Finset (Pl k)) (M : (Ad k)ˣ) (F : (Blk (i + l) l → Ad k) → ℂ) (Y : Blk (i + l) l → Ad k) (hY : ∀ p v, pv v (Y p) = 0) :
    ∫ X in AdelicBlockBox S M, F (Y + X) ∂muP k (Blk (i + l) l) = ∫ X in AdelicBlockBox S M, F X ∂muP k (Blk (i + l) l) := by
  have := (havg k (Blk (i + l) l)).haar
  have := (measurePreserving_add_left (muP k (Blk (i + l) l)) Y).setIntegral_preimage_emb (measurableEmbedding_addLeft Y) F (AdelicBlockBox S M)
  rw [← this]
  congr 2
  ext X
  show X ∈ AdelicBlockBox S M ↔ Y + X ∈ AdelicBlockBox S M
  simp only [AdelicBlockBox, Set.mem_setOf_eq, Pi.add_apply, map_add, hY, zero_add]

theorem integral_bigCell_eq_mul [AdeleTopologyProperties k] (hb : St_bas) (havg : St_avg) (hfac : WhittakerIntegrandFactorisation) (hsplit : St_split) (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ)
    (E : EisensteinWhittakerCoefficientData c S M b W W') (w1 : W 1 ≠ 0) (w1' : W' 1 ≠ 0)
    (m1 : ∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → W (y * x) * W 1 = W y * W x) (m2 : ∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → W' (y * x) * W' 1 = W' y * W' x)
    (t : GL (Fin (i + l)) (EE k)) (hint : Integrable (UnfoldedWhittakerIntegrand c S M b W W' z (jE t)) (muP k _)) :
    ∫ X, UnfoldedWhittakerIntegrand c S M b W W' z (jE t) X ∂muP k (Blk (i + l) l) = cF c S M b W W' z * wF c S M b W W' z t := by
  have hs := hsplit k i l S M _ E.md hint
  have hw : W 1 * W' 1 ≠ 0 := mul_ne_zero w1 w1'
  have term : ∀ y : (Blk (i + l) l → k) ⧸ mV i l S M, ∫ X in AdelicBlockBox S M, UnfoldedWhittakerIntegrand c S M b W W' z (jE t) ((fun p => algebraMap k _ (y.out p)) + X) ∂muP k _ =
      UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin y.out) / (W 1 * W' 1) * wF c S M b W W' z t := by
    intro y
    have e1 : Set.EqOn (fun X => UnfoldedWhittakerIntegrand c S M b W W' z (jE t) ((fun p => algebraMap k _ (y.out p)) + X))
        (fun X => UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin y.out) / (W 1 * W' 1) * UnfoldedWhittakerIntegrand c S M b W W' z (jE t) ((fun p => infiniteInclusion (pinf (algebraMap k (Ad k) (y.out p)))) + X)) (AdelicBlockBox S M) := by
      intro X hX
      have := hfac k i l c S M b W W' z E m1 m2 y.out X t hX
      beta_reduce
      rw [div_mul_eq_mul_div, ← this, mul_div_assoc, div_self hw, mul_one]
    rw [setIntegral_congr_fun (isClosed_congruenceBlockSet hb S M).measurableSet e1, integral_const_mul,
      shiftV hb havg S M (UnfoldedWhittakerIntegrand c S M b W W' z (jE t)) _ fun p v => ((hb k).infiniteEmbeddingComponents _).2 v]
    rfl
  rw [← hs.tsum_eq]
  simp only [term]
  rw [tsum_mul_right]
  rfl

end GeneralLinearForms.Proofs₂.EisensteinOnVerticalLine
