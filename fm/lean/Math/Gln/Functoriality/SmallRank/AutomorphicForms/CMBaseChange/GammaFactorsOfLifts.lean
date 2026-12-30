import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GammaFactorsOfLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.GammaDivisor
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open BaseChangeAndInduction.CuspFormLocalComponents₂ BaseChangeAndInduction.Ai BaseChangeAndInduction.Ai.SimpleSupercuspidalChoice
section loc
variable {k K : Fld} [NumberField k] [NumberField K]
theorem ip_supI_eq_at_degree_one_place {h : k ≤ K} {w : AutomorphicTensorProduct.Pl K} (hf : fd h w = 1) {a b : CF k} {a' b' : CF K}
    (H : LocalBaseChangeRelation h {a} (dualI {b}) {a'} (dualI {b'}) w) {χ : Chr (ptV k (und h w))} (hχ : Continuous χ) :
    ip ((isobaricSupport {a'} w).map (tw (cN h w χ))) (isobaricSupport {b'} w) =
      ip ((isobaricSupport {a} (und h w)).map (tw χ)) (isobaricSupport {b} (und h w)) := by
  obtain ⟨c, c0, e⟩ := H
  have e1 := e χ hχ
  have e2 : MeromorphicEq (multisetGammaFactor ((isobaricSupport {a'} w).map (tw (cN h w χ))) (isobaricSupport (dualI {b'}) w) (ψv w))
      fun s => c * multisetGammaFactor ((isobaricSupport {a} (und h w)).map (tw χ)) (isobaricSupport (dualI {b}) (und h w)) (ψv (und h w)) s := by
    refine e1.trans (MeromorphicEq.of_eq fun s => ?_)
    simp [hf, sh, isobaricTwistedLocalGamma]
  have key := LocalBaseChange₃.classScalarProduct_eq_of_multisetGamma_eq (psi_good (und h w)) (psi_good w) ((allCuspidal_isobaricSupport {a} _).tw hχ) (allCuspidal_isobaricSupport (dualI {b}) _)
    ((allCuspidal_isobaricSupport {a'} _).tw (continuous_compNorm rfl hχ)) (allCuspidal_isobaricSupport (dualI {b'}) _) c0 e2
  have tt : ∀ {x : Pt} (S : Multiset (Cl x)), (S.map mirrorClass).map mirrorClass = S := fun S => by
    rw [Multiset.map_map]
    simp [mirrorClass_mirrorClass]
  rwa [isobaricSupport_isobaricDual, isobaricSupport_isobaricDual, tt, tt] at key
theorem support_lift_eq_singleton {N : ℕ} (h0 : 0 < N) {h : k ≤ K} {w : AutomorphicTensorProduct.Pl K} (hf : fd h w = 1) {τ : Cusp k (Fin N)} {T : Cusp K (Fin N)}
    (hc : Cu (localComponentClass τ (und h w))) (H : LocalBaseChangeRelation h {cf τ h0} (dualI {cf τ h0}) {cf T h0} (dualI {cf T h0}) w) :
    ∃ a, isobaricSupport {cf T h0} w = {a} := by
  have e := ip_supI_eq_at_degree_one_place hf H (χ := 1) continuous_one
  rw [characterCompNorm_one] at e
  simp only [tw_one, Multiset.map_id'] at e
  refine exists_singleton_of_classScalarProduct_eq_one (e.trans ?_)
  rw [isobaricSupport_singleton₅, hc.supp, classScalarProduct_singleton_singleton, if_pos rfl]
theorem support_eq_map_twist_of_localBaseChangeRelation {N : ℕ} (h0 : 0 < N) {h : k ≤ K} {w : AutomorphicTensorProduct.Pl K} (hf : fd h w = 1) {τ τ₀ : Cusp k (Fin N)} {T T₀ : Cusp K (Fin N)}
    (hc : Cu (localComponentClass τ (und h w))) (hc₀ : Cu (localComponentClass τ₀ (und h w))) {Δ : ℂ} (rel : localComponentClass τ (und h w) = tw (nu _ Δ) (localComponentClass τ₀ (und h w)))
    {a a₀} (ha : isobaricSupport {cf T h0} w = {a}) (ha₀ : isobaricSupport {cf T₀ h0} w = {a₀})
    (H : LocalBaseChangeRelation h {cf τ h0} (dualI {cf τ₀ h0}) {cf T h0} (dualI {cf T₀ h0}) w) :
    isobaricSupport {cf T h0} w = (isobaricSupport {cf T₀ h0} w).map (tw (nu _ Δ)) := by
  have e := ip_supI_eq_at_degree_one_place hf H (nu_cont (-Δ))
  have n0 : ∀ {x : Pt} (y : Cl x) (t : ℂ), tw (nu x (-t)) (tw (nu x t) y) = y := fun y t => by
    rw [tw_tw, ← nu_add, neg_add_cancel, nu_zero, tw_one]
  have n1 : ∀ {x : Pt} (y : Cl x) (t : ℂ), tw (nu x t) (tw (nu x (-t)) y) = y := fun y t => by
    rw [tw_tw, ← nu_add, add_neg_cancel, nu_zero, tw_one]
  rw [characterCompNorm_nu rfl, ha, ha₀, isobaricSupport_singleton₅, isobaricSupport_singleton₅, hc.supp, hc₀.supp, Multiset.map_singleton, Multiset.map_singleton, classScalarProduct_singleton_singleton,
    classScalarProduct_singleton_singleton, rel, n0, if_pos rfl] at e
  have e' : tw (nu _ (-Δ)) a = a₀ := by
    by_contra hne
    rw [if_neg hne] at e
    exact zero_ne_one e
  rw [ha, ha₀, Multiset.map_singleton, ← e', n1]
end loc
theorem gammaFactors_of_lifts_monomial (I : AutomorphicTensorProduct.In) : InductionGammaFactors := by
  intro k K _ _ h _ b m T l Lf hu hbN hfd hL
  have hS : RankinSelbergTheory.Sha := RankinSelbergTheory.Main.sha
  have hN : 0 < 2 * m + 1 := Nat.succ_pos _
  by_cases hex : ∃ τ z, TwZ T l τ z
  swap
  · exact ⟨0, 0, 0, fun τ z hz => absurd ⟨τ, z, hz⟩ hex⟩
  obtain ⟨τ₀, z₀, h₀⟩ := hex
  have sing : ∀ τ z, TwZ T l τ z → ∀ w, und h w ∈ T.S → ∃ a, isobaricSupport {cfT (Lf τ)} w = {a} := fun τ z hz w hw =>
    support_lift_eq_singleton hN (hfd w hw) (cuspidal_localComponentClass_of_mem I.twC hz hw) ((hL τ ⟨z, hz⟩).2 τ ⟨z, hz⟩ w hw)
  have hm : ∀ w, ∃ f : ℤ, und h w ∈ T.S →
      Mono (ptV K w) (multisetGammaFactor (isobaricSupport {cfT (Lf τ₀)} w) (isobaricSupport {b} w) (ψv w)) f := fun w => by
    by_cases hw : und h w ∈ T.S
    · obtain ⟨a, ha⟩ := sing τ₀ z₀ h₀ w hw
      obtain ⟨f, hf⟩ := mono_of b hN (Lf τ₀) hbN ha
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun e => absurd e hw⟩
  choose f hf using hm
  refine ⟨f, z₀, fun w => multisetGammaFactor (isobaricSupport {cfT (Lf τ₀)} w) (isobaricSupport {b} w) (ψv w), fun τ z hz PK PdK εK hJF => ?_⟩
  refine ⟨fun w => if und h w ∈ T.S1 then z (und h w) - z₀ (und h w)
    else -(z (cv (und h w)) - z₀ (cv (und h w))), fun w e => if_pos e, fun w e => if_neg ?_, fun w hw => ?_⟩
  · have := T.sp _ e
    rwa [conjPlace_conjPlace₂] at this
  · obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 hw
    have hu' : und h w = v := BaseChangeAndInduction.mem_placesOver₆.1 hwv
    subst hu'
    set Δ : ℂ := if und h w ∈ T.S1 then z (und h w) - z₀ (und h w)
      else -(z (cv (und h w)) - z₀ (cv (und h w))) with hΔ
    have rel : localComponentClass τ (und h w) = tw (nu _ Δ) (localComponentClass τ₀ (und h w)) := by
      by_cases e : und h w ∈ T.S1
      · rw [hΔ, if_pos e]; exact rel_s1 hz h₀ e
      · rw [hΔ, if_neg e]
        refine localComponentClass_eq_twist_absValuePow_sub I.twC hz h₀ ?_
        rcases Finset.mem_union.1 hv with h' | h'
        · exact absurd h' e
        · obtain ⟨y, hy, e'⟩ := Finset.mem_image.1 h'
          rw [← e', conjPlace_conjPlace₂]; exact hy
    obtain ⟨a, ha⟩ := sing τ z hz w hv
    obtain ⟨a₀, ha₀⟩ := sing τ₀ z₀ h₀ w hv
    have hs := support_eq_map_twist_of_localBaseChangeRelation hN (hfd w hv) (cuspidal_localComponentClass_of_mem I.twC hz hv) (cuspidal_localComponentClass_of_mem I.twC h₀ hv) rel ha ha₀ ((hL τ ⟨z, hz⟩).2 τ₀ ⟨z₀, h₀⟩ w hv)
    have g := (gamLE (ptV K w) _ _ ((Lf τ).loc w) (b.f.loc w) (ψv w) hN b.2 (psi_good w) (loc_good (Lf τ) w) (loc_good b.f w)
      (loc_gen hS (Lf τ) w hN) (loc_gen hS b.f w b.2))
    have e1 : MeromorphicEq (fun t => εK w t * evq w (PK w) t / evq w (PdK w) (1 - t))
        (multisetGammaFactor (isobaricSupport {cfT (Lf τ)} w) (isobaricSupport {b} w) (ψv w)) := by
      refine (MeromorphicEq.of_eq fun t => (g.1 _ _ _ (hJF w) t).symm).trans ?_
      rw [isobaricSupport_singleton₅, isobaricSupport_singleton₅]
      exact g.2.2
    refine e1.trans ?_
    rw [hs]
    exact gam_shift (psi_good w) (allCuspidal_isobaricSupport _ w) (allCuspidal_isobaricSupport _ w) Δ (hf w hv)
theorem gammaFactors_of_lifts_monomial_of_transitivity (I : AutomorphicTensorProduct.In) (_ : NRt) : InductionGammaFactors := gammaFactors_of_lifts_monomial I
end CMBaseChange
