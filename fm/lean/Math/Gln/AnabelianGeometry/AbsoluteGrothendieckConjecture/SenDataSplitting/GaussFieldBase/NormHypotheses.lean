import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Construction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.NormHypotheses

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

attribute [local instance] isometricAutKrullTopology isTopologicalGroup_isometricAutFixing

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g) {d e m : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  (ι : Fin (d + 1) ↪ Fin g) (hg : d + 1 ≤ g) (hHT : openActionHodgeTateData p d e act c up)
  (Q : AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.finiteExtOpenFixer act m)
  (res : isometricAutFixing (gaussFixedSubfield G Q.K Q.fix_open) →* (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open).U)
  (hR : GaussFieldAbelConverse.IsRes (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open) res) (t N : ℕ) (hm : 0 < m)
  (hHc : IsClosed (gaussFixedSubfield G Q.K Q.fix_open : Set G.CC))
  (hD : closure {s : G.CC | isAlgebraicOverSubfield (gaussFixedSubfield G Q.K Q.fix_open) s} = Set.univ)

theorem gaussFieldBase_norm_be_eq_iSup (a : padicRationalSpace p (d + 1 + e)) :
    ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).be a‖ = ⨆ j, ‖c j a‖ := by
  have := norm_sum_mul_gaussRatio_eq_iSup G ι (fun j => G.io (c j a)) fun j => (G.memIffMemRangeEmbedding _).2 ⟨c j a, rfl⟩
  simp only [G.io_norm] at this
  exact this

theorem gaussFieldBase_norm_vr_eq_pow : ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).vr‖ = ‖rootOfPPadicComplex p m‖ ^ t := by
  show ‖G.io (rootOfPPadicComplex p m) ^ t‖ = _
  rw [norm_pow, G.io_norm]

theorem exists_gaussFieldLeafBase_dominated (hB : coordinateNormBounds c up) :
    ∃ N : ℕ, (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).sDom := by
  obtain ⟨m0, hm0, M, -, hb⟩ := hB
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hs : 0 < ‖rootOfPPadicComplex p m‖ ^ t := pow_pos (rootOfPPadicComplex_norm_pos hm) t
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / (‖rootOfPPadicComplex p m‖ ^ t * m0)) hp1
  refine ⟨N, fun a l => ?_⟩
  have hpos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (by linarith) N
  have hnp : ‖(p : G.CC)‖ = (p : ℝ)⁻¹ := (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).norm_p
  have e1 : ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).vr' l‖ = ((p : ℝ) ^ N)⁻¹ := by
    change ‖(p : G.CC) ^ N‖ = _
    rw [norm_pow, hnp, inv_pow]
  have e2 : ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).up l a‖ = ‖up l a‖ := G.io_norm _
  rw [e1, e2, gaussFieldBase_norm_vr_eq_pow, gaussFieldBase_norm_be_eq_iSup G ι hg hHT Q res hR t N hm hHc hD a, inv_mul_le_iff₀ hpos]
  have h2 : M ≤ (p : ℝ) ^ N * (‖rootOfPPadicComplex p m‖ ^ t * m0) := by
    rw [div_lt_iff₀ (mul_pos hs hm0)] at hN
    linarith
  calc ‖up l a‖ ≤ M * ‖a‖ := (hb a).2 l
    _ ≤ ((p : ℝ) ^ N * (‖rootOfPPadicComplex p m‖ ^ t * m0)) * ‖a‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
    _ = (p : ℝ) ^ N * (‖rootOfPPadicComplex p m‖ ^ t * (m0 * ‖a‖)) := by ring
    _ ≤ (p : ℝ) ^ N * (‖rootOfPPadicComplex p m‖ ^ t * (⨆ j, ‖c j a‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hb a).1) hs.le) hpos.le

theorem gaussFieldLeafBase_gnorm_eq (hN : (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).sDom)
    (a : padicRationalSpace p (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).h) :
    (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).gnorm a =
      ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).vr‖ * ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).be a‖ := by
  have h0 : (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).rad 0 *
      ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).lin a 0‖ =
      ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).vr‖ * ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).be a‖ := by
    simp only [W4Base.rad, W4Base.lin, Fin.cons_zero]
  have key : ∀ i, (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).rad i *
      ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).lin a i‖ ≤
      ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).vr‖ * ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).be a‖ := by
    intro i
    refine Fin.cases h0.le (fun l => ?_) i
    simp only [W4Base.rad, W4Base.lin, Fin.cons_succ]
    exact hN a l
  unfold W4Base.gnorm
  refine le_antisymm (ciSup_le key) ?_
  rw [← h0]
  exact le_ciSup (Set.finite_range fun i => (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).rad i *
    ‖(gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).lin a i‖).bddAbove 0

theorem gaussFieldLeafBase_norm_hypotheses (hB : coordinateNormBounds c up) (hN : (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).sDom)
    (hav : ∀ a : padicRationalSpace p (d + 1 + e), ‖rootOfPPadicComplex p m‖ ^ t * (⨆ j, ‖c j a‖) ≠ expConvergenceRadius p) :
    W4Norm (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD) where
  pos := by
    intro a ha h0
    rw [gaussFieldLeafBase_gnorm_eq G ι hg hHT Q res hR t N hm hHc hD hN, gaussFieldBase_norm_vr_eq_pow, gaussFieldBase_norm_be_eq_iSup G ι hg hHT Q res hR t N hm hHc hD a] at h0
    have hs : 0 < ‖rootOfPPadicComplex p m‖ ^ t := pow_pos (rootOfPPadicComplex_norm_pos hm) t
    have h1 : (⨆ j, ‖c j a‖) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hs.ne'
      · exact h
    refine ha (hHT.2.2.2.2.1 a fun j => norm_le_zero_iff.1 ?_)
    have h3 : ‖c j a‖ ≤ ⨆ j, ‖c j a‖ := le_ciSup (Set.finite_range fun j => ‖c j a‖).bddAbove j
    rw [h1] at h3
    exact h3
  ne_expConvergenceRadius := by
    intro a h
    rw [gaussFieldLeafBase_gnorm_eq G ι hg hHT Q res hR t N hm hHc hD hN, gaussFieldBase_norm_vr_eq_pow, gaussFieldBase_norm_be_eq_iSup G ι hg hHT Q res hR t N hm hHc hD a] at h
    exact hav a h
  T_sub := by
    obtain ⟨m0, hm0, M, -, hb⟩ := hB
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hs : 0 < ‖rootOfPPadicComplex p m‖ ^ t := pow_pos (rootOfPPadicComplex_norm_pos hm) t
    obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (1 / (‖rootOfPPadicComplex p m‖ ^ t * m0)) hp1
    refine ⟨n0, fun a ha => ?_⟩
    have ha' : ‖rootOfPPadicComplex p m‖ ^ t * (⨆ j, ‖c j a‖) < expConvergenceRadius p := by
      have h1 : (gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD).gnorm a < expConvergenceRadius p := ha
      rwa [gaussFieldLeafBase_gnorm_eq G ι hg hHT Q res hR t N hm hHc hD hN, gaussFieldBase_norm_vr_eq_pow, gaussFieldBase_norm_be_eq_iSup G ι hg hHT Q res hR t N hm hHc hD a] at h1
    have h1 : (‖rootOfPPadicComplex p m‖ ^ t * m0) * ‖a‖ < 1 := by
      calc (‖rootOfPPadicComplex p m‖ ^ t * m0) * ‖a‖ = ‖rootOfPPadicComplex p m‖ ^ t * (m0 * ‖a‖) := by ring
        _ ≤ ‖rootOfPPadicComplex p m‖ ^ t * (⨆ j, ‖c j a‖) := mul_le_mul_of_nonneg_left (hb a).1 hs.le
        _ < expConvergenceRadius p := ha'
        _ ≤ 1 := AbsoluteGrothendieck.LeafBundles.LeafBundleExample.expConvergenceRadius_le_one₂
    have h2 : ‖a‖ < 1 / (‖rootOfPPadicComplex p m‖ ^ t * m0) := by
      rw [lt_div_iff₀ (mul_pos hs hm0)]
      linarith
    show ∀ i, ‖a i‖ ≤ (p : ℝ) ^ n0
    intro i
    exact (norm_le_pi_norm a i).trans (h2.trans hn0).le

end

end AbsoluteGrothendieck.W71.GaussFieldBase
