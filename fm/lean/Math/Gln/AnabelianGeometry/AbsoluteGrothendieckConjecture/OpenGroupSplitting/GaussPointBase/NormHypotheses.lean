import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.Construction

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable {d e m : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  (P : gaussFieldModel p d) (hHT : openActionHodgeTateData p d e act c up) (Q : finiteExtOpenFixer act m) (t N : ℕ) (hm : 0 < m)

theorem gaussPointBase_norm_ta_eq_one (j : Fin (d + 1)) : ‖(imageFieldGaussBase P hHT Q t N hm).ta j‖ = 1 :=
  gaussPointHomogeneousCoords_norm P j

theorem imageFieldGaussBase_monomialVariables : (imageFieldGaussBase P hHT Q t N hm).taAreMonomialVariables := fun i => by
  show gaussAffineCoord P (Fin.castAdd 0 i) = gaussPointHomogeneousCoords P i.succ
  simp only [gaussPointHomogeneousCoords, gaussAffineCoord]
  rfl

theorem gaussPointBase_norm_be_eq_iSup (a : padicRationalSpace p (d + 1 + e)) :
    ‖(imageFieldGaussBase P hHT Q t N hm).be a‖ = ⨆ j, ‖c j a‖ := by
  have := norm_sum_mul_gaussPoint_eq_iSup P (fun j => P.PadicComplexEmbeddingPart.io (c j a)) fun j => ⟨c j a, rfl⟩
  simp only [P.PadicComplexEmbeddingPart.io_norm] at this
  exact this

theorem gaussPointBase_norm_vr_eq_pow : ‖(imageFieldGaussBase P hHT Q t N hm).vr‖ = ‖rootOfPPadicComplex p m‖ ^ t := by
  show ‖P.PadicComplexEmbeddingPart.io (rootOfPPadicComplex p m) ^ t‖ = _
  rw [norm_pow, P.PadicComplexEmbeddingPart.io_norm]

theorem exists_imageFieldGaussBase_dominated (hB : coordinateNormBounds c up) :
    ∃ N : ℕ, (imageFieldGaussBase P hHT Q t N hm).sDom := by
  obtain ⟨m0, hm0, M, -, hb⟩ := hB
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hs : 0 < ‖rootOfPPadicComplex p m‖ ^ t := pow_pos (rootOfPPadicComplex_norm_pos hm) t
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / (‖rootOfPPadicComplex p m‖ ^ t * m0)) hp1
  refine ⟨N, fun a l => ?_⟩
  have hpos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (by linarith) N
  have hnp : ‖(p : P.Cl.F.Cp)‖ = (p : ℝ)⁻¹ := (imageFieldGaussBase P hHT Q t N hm).norm_p
  have e1 : ‖(imageFieldGaussBase P hHT Q t N hm).vr' l‖ = ((p : ℝ) ^ N)⁻¹ := by
    change ‖(p : P.Cl.F.Cp) ^ N‖ = _
    rw [norm_pow, hnp, inv_pow]
  have e2 : ‖(imageFieldGaussBase P hHT Q t N hm).up l a‖ = ‖up l a‖ := P.PadicComplexEmbeddingPart.io_norm _
  rw [e1, e2, gaussPointBase_norm_vr_eq_pow, gaussPointBase_norm_be_eq_iSup P hHT Q t N hm a, inv_mul_le_iff₀ hpos]
  have h2 : M ≤ (p : ℝ) ^ N * (‖rootOfPPadicComplex p m‖ ^ t * m0) := by
    rw [div_lt_iff₀ (mul_pos hs hm0)] at hN
    linarith
  calc ‖up l a‖ ≤ M * ‖a‖ := (hb a).2 l
    _ ≤ ((p : ℝ) ^ N * (‖rootOfPPadicComplex p m‖ ^ t * m0)) * ‖a‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
    _ = (p : ℝ) ^ N * (‖rootOfPPadicComplex p m‖ ^ t * (m0 * ‖a‖)) := by ring
    _ ≤ (p : ℝ) ^ N * (‖rootOfPPadicComplex p m‖ ^ t * (⨆ j, ‖c j a‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hb a).1) hs.le) hpos.le

theorem imageFieldGaussBase_gnorm_eq (hN : (imageFieldGaussBase P hHT Q t N hm).sDom)
    (a : padicRationalSpace p (imageFieldGaussBase P hHT Q t N hm).h) :
    (imageFieldGaussBase P hHT Q t N hm).gnorm a =
      ‖(imageFieldGaussBase P hHT Q t N hm).vr‖ * ‖(imageFieldGaussBase P hHT Q t N hm).be a‖ := by
  have h0 : (imageFieldGaussBase P hHT Q t N hm).rad 0 *
      ‖(imageFieldGaussBase P hHT Q t N hm).lin a 0‖ =
      ‖(imageFieldGaussBase P hHT Q t N hm).vr‖ * ‖(imageFieldGaussBase P hHT Q t N hm).be a‖ := by
    simp only [W4Base.rad, W4Base.lin, Fin.cons_zero]
  have key : ∀ i, (imageFieldGaussBase P hHT Q t N hm).rad i *
      ‖(imageFieldGaussBase P hHT Q t N hm).lin a i‖ ≤
      ‖(imageFieldGaussBase P hHT Q t N hm).vr‖ * ‖(imageFieldGaussBase P hHT Q t N hm).be a‖ := by
    intro i
    refine Fin.cases h0.le (fun l => ?_) i
    simp only [W4Base.rad, W4Base.lin, Fin.cons_succ]
    exact hN a l
  unfold W4Base.gnorm
  refine le_antisymm (ciSup_le key) ?_
  rw [← h0]
  exact le_ciSup (Set.finite_range fun i => (imageFieldGaussBase P hHT Q t N hm).rad i *
    ‖(imageFieldGaussBase P hHT Q t N hm).lin a i‖).bddAbove 0

theorem imageFieldGaussBase_norm_hypotheses (hB : coordinateNormBounds c up) (hN : (imageFieldGaussBase P hHT Q t N hm).sDom)
    (hav : ∀ a : padicRationalSpace p (d + 1 + e), ‖rootOfPPadicComplex p m‖ ^ t * (⨆ j, ‖c j a‖) ≠ expConvergenceRadius p) :
    W4Norm (imageFieldGaussBase P hHT Q t N hm) where
  pos := by
    intro a ha h0
    rw [imageFieldGaussBase_gnorm_eq P hHT Q t N hm hN, gaussPointBase_norm_vr_eq_pow, gaussPointBase_norm_be_eq_iSup P hHT Q t N hm a] at h0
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
    rw [imageFieldGaussBase_gnorm_eq P hHT Q t N hm hN, gaussPointBase_norm_vr_eq_pow, gaussPointBase_norm_be_eq_iSup P hHT Q t N hm a] at h
    exact hav a h
  T_sub := by
    obtain ⟨m0, hm0, M, -, hb⟩ := hB
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hs : 0 < ‖rootOfPPadicComplex p m‖ ^ t := pow_pos (rootOfPPadicComplex_norm_pos hm) t
    obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (1 / (‖rootOfPPadicComplex p m‖ ^ t * m0)) hp1
    refine ⟨n0, fun a ha => ?_⟩
    have ha' : ‖rootOfPPadicComplex p m‖ ^ t * (⨆ j, ‖c j a‖) < expConvergenceRadius p := by
      have h1 : (imageFieldGaussBase P hHT Q t N hm).gnorm a < expConvergenceRadius p := ha
      rwa [imageFieldGaussBase_gnorm_eq P hHT Q t N hm hN, gaussPointBase_norm_vr_eq_pow, gaussPointBase_norm_be_eq_iSup P hHT Q t N hm a] at h1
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

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
