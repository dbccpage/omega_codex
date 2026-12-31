import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.DeterminantCore
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.DeterminantFixedField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.DeterminantFirstCoefficient

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem PowerSeries Filter Topology AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 (CtxAtEveryPrime ModAtEveryPrime PtAtEveryPrime)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.PointsSpecialisationsForms (InCAtEveryPrime)
open AbsoluteGrothendieck.PointsSpecialisationsForms (GaussFieldCocycleHypothesesAtEveryPrime IsEulerPrimitiveFamily DerivationAgreementNormBound)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem detLeadingCoeffEquations_of_twistRingHom_atEveryPrime (hT : characterTwistRingHom p) : InCAtEveryPrime p → GaussFieldCocycleHypothesesAtEveryPrime p → detLeadingCoeffEquationsAtEveryPrime p := by
  intro hC hG Xc M z gg hGF hgg x w i0 hE h0 ψ hψ hψC
  classical
  obtain ⟨r, k, k', F, F', hr, hrt, hrom, hU, hMu, hVal, hFhol, hsol, hk, hk1, hlow, hGal, hTF, hc0,
    hlow', hσc⟩ := exists_first_coeff_galois_twist_atEveryPrime hT hC z gg hGF hgg x w i0 hE h0 ψ hψ hψC
  refine ⟨coeff k' F', hc0, hσc, ?_⟩
  have hβ := (hC.cl1 Xc M z).2.2.1
  have hb0 : z.β 0 = 0 := beta_zero_of_sum_formula_atEveryPrime hβ
  have hFn := hC.fn z.G.CC z.G.io M.h z.β z.G.io_norm hβ
  have hIn := hC.ind z.G.CC z.G.io M.h z.β z.G.io_norm hβ
  have hom : 0 < expConvergenceRadius p :=
    lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)) AbsoluteGrothendieck.PointsSpecialisationsForms.Hv.inv_prime_le_expConvergenceRadius₂
  set Xs := ∑ i, x i with hXs
  obtain ⟨xh, hxh, hdist⟩ : ∃ xh, isAlgebraicOverSubfield z.G.FF xh ∧ r * ‖xh - Xs‖ < expConvergenceRadius p := by
    have hmem : Xs ∈ closure {s : z.G.CC | isAlgebraicOverSubfield z.G.FF s} := by rw [z.G.dense]; exact Set.mem_univ _
    obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.1 hmem (expConvergenceRadius p / r) (div_pos hom hr)
    refine ⟨b, hb, ?_⟩
    rw [dist_eq_norm, norm_sub_rev] at hdb
    rw [lt_div_iff₀ hr] at hdb
    linarith
  obtain ⟨L, x0, FL, hL, D, hD, ⟨K, hK⟩, hWL, hfixL⟩ := exists_fixedField_classPointStabiliser_atEveryPrime hC hG hE h0 hβ hxh
  have hxhL : xh ∈ L := hfixL xh fun σ hσ => hσ.2
  have hFFL : ∀ a ∈ z.G.FF, a ∈ L := fun a ha => coe_FF0_subset_FF (z.G.ext hL) ha
  have hConvE : Conv r (es (xh - Xs)) := hFn.2.2.2.1 r (xh - Xs) hr hdist
  set m := es (xh - Xs) * F with hm
  have hmHol : IsHolomorphicOverRadius z.β r m :=
    (hFn.1 r hr _ _ (AbsoluteGrothendieck.PointsSpecialisationsForms.Hv.holR_conv hb0 hConvE) (hFhol r hr)).2.1
  obtain ⟨Ξ, _, _, hΞrep, hΞ0, _⟩ := hIn.2 r hr hrt hrom
  obtain ⟨g, hRg⟩ := hΞrep m hmHol
  have hmfix : ∀ σ ∈ classPointStabiliserAtEveryPrime hβ x xh, PowerSeries.map (gaussAutRingHom z.G σ) m = m := by
    intro σ hσ
    rw [hm, map_mul, hGal σ hσ.1, map_es_eq_es_map, map_sub, gaussAutRingHom_apply, gaussAutRingHom_apply, hσ.2,
      apply_sum_eq_sum_add_classCocycleSum_atEveryPrime hβ h0 hσ.1, ← mul_assoc, ← expSeries_add₅]
    congr 2
    ring
  have hgfix : ∀ σ ∈ classPointStabiliserAtEveryPrime hβ x xh, ∀ a ∈ Ξ, PowerSeries.map (gaussAutRingHom z.G σ) (g a) = g a :=
    fun σ hσ => map_rep_part_eq_self_of_map_eq_self (gaussAutRingHom z.G σ) (gaussAutRingHom_norm _ σ) hr.le hΞ0
      (fun a => gaussAutRingHom_apply_of_mem_FF _ σ (block_beta_mem_FF_atEveryPrime z a)) hRg (hmfix σ hσ)
  have hgL : ∀ a ∈ Ξ, coeffsInSubfield₂ L (g a) := fun a ha n => hfixL _ fun σ hσ => by
    have e := congrArg (coeff n) (hgfix σ hσ a ha)
    rwa [coeff_map, gaussAutRingHom_apply] at e
  have hmL : coeffsInSubfield₂ L m := fun n => hfixL _ fun σ hσ => by
    have e := congrArg (coeff n) (hmfix σ hσ)
    rwa [coeff_map, gaussAutRingHom_apply] at e
  set mt := ∑ a ∈ Ξ, C (ψ a) * (es (z.β a) * g a) with hmt0
  have hTm : isCharacterTwist z.β r ψ m mt := ⟨Ξ, g, hRg, rfl⟩
  have hmt : mt = es (xh - Xs) * F' :=
    hU _ _ _ hTm (hMu _ _ _ _ (tau_conv hb0 hConvE) hTF).2
  have hlowt := (coeff_mul_of_coeff_lt_eq_zero (g := es (xh - Xs)) hlow').1
  have hct : coeff k' mt = coeff k' F' := by
    rw [hmt, (coeff_mul_of_coeff_lt_eq_zero hlow').2, constantCoeff_es, one_mul]
  have hψL : ∀ a, ψ a ∈ L := fun a => hFFL _ (mem_FF_of_mem_constants₂ _ (hψC a))
  have hβL : ∀ a, z.β a ∈ L := fun a => hFFL _ (block_beta_mem_FF_atEveryPrime z a)
  have hmtL : coeffsInSubfield₂ L mt := fun n => by
    rw [hmt0, map_sum]
    exact L.sum_mem fun a ha => (coeffsInSubfield₂_mul (coeffsInSubfield₂_C (hψL a))
      (coeffsInSubfield₂_mul (coeffsInSubfield_es (hβL a)) (hgL a ha))) n
  refine ⟨L, x0, FL, hL, D, hD, by rw [← hct]; exact hmtL k', fun kk => ?_⟩
  have hDer : isSubfieldDerivation L (D kk) := ⟨(hD kk).1, (hD kk).2.1, (hD kk).2.2.1⟩
  have hT1 : isCharacterTwist z.β r ψ (coeffwiseMap (D kk) m) (coeffwiseMap (D kk) mt) :=
    coeffwiseMap_tau hDer (hK kk) hr.le hRg hgL (fun a _ => hβL a) hψL
      fun a => (hD kk).2.2.2.1 _ (hψC a)
  have hsm : solvesRegularSingularOde z.T.trace M.R xh m := by
    have e := solvesRegularSingularOde_es_mul hsol (xh - Xs)
    rwa [add_sub_cancel] at e
  have hDa : coeffwiseMap (D kk) z.T.trace = X * derivative (R := z.G.CC) (gg kk) := by
    ext n
    rw [coeffwiseMap, coeff_mk, hGF.2.2 L x0 FL hL D hD kk n]
    cases n with
    | zero => rw [coeff_zero_X_mul, Nat.cast_zero, zero_mul]
    | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  have hs' := sol_D hDer (fun n => hFFL _ (hGF.1 n)) hmL hxhL hDa hsm
  have hml : ∀ n < k, coeff n m = 0 := (coeff_mul_of_coeff_lt_eq_zero hlow).1
  have hm1 : coeff k m = 1 := by rw [hm, (coeff_mul_of_coeff_lt_eq_zero hlow).2, constantCoeff_es, hk1, one_mul]
  have hz := (ode_solution_order _ _ _ _ _ hs').2 k hk (by
    rw [map_add, map_sub, (coeff_mul_of_coeff_lt_eq_zero hml).2, (coeff_mul_of_coeff_lt_eq_zero hml).2, map_mul, constantCoeff_X,
      hGF.2.1 kk, coeffwiseMap, coeff_mk, hm1, subfieldDerivation_one hDer]
    ring)
  obtain ⟨T3, g3, hR3⟩ := hgg kk r hr
  obtain ⟨gt, hTg⟩ : ∃ gt, isCharacterTwist z.β r ψ (gg kk) gt := ⟨_, T3, g3, hR3, rfl⟩
  have hT2 := (hMu _ _ _ _ (tau_conv hb0
    (conv_X_mul (AbsoluteGrothendieck.PointsSpecialisationsForms.Hv.conv_powerSeries_C r (-D kk xh)))) hTm).2
  have hT4 := (hMu _ _ _ _ (hMu _ _ _ _ hT1 hT2).1 (hMu _ _ _ _ hTg hTm).2).1
  have e0 : coeffwiseMap (D kk) m + X * C (-D kk xh) * m + gg kk * m = C 0 := by
    rw [map_neg, map_zero]; linear_combination hz
  rw [e0] at hT4
  have e1 := hU _ _ _ hT4 (tau_conv hb0 (AbsoluteGrothendieck.PointsSpecialisationsForms.Hv.conv_powerSeries_C r 0))
  rw [map_neg, map_zero] at e1
  have e2 := derivation_leading_coeff_eq_neg_mul (D := D kk) (mt := mt) (gt := gt) (k := k') (D kk xh)
    (fun n hn => by rw [hmt]; exact hlowt n hn)
    (by linear_combination e1)
  rwa [hct, hVal kk _ hTg] at e2

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
