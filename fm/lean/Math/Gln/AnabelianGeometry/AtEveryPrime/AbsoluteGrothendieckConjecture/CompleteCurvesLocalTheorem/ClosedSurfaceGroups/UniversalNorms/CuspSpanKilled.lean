import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.CuspSpanKilled
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.TransferCocycle

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.TransportRankOne.Cof AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem crossedHom_eq_zero_of_mem_cuspSpan_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {n : ℕ} (ξ : Fin M.h → ℂ_[p]) (hξ : ∀ i, ξ i ^ p ^ n = 1)
    (c : X.F → ℂ_[p]) (hc : Continuous fun v : M.V => c v)
    (hx : ∀ v ∈ M.V, ∀ w ∈ M.V, c (v * w) = c v + AbsoluteGrothendieck.DeterminantFactorization.ev p ξ (th p (M.ab v)) * c w)
    (y : X.P.F) (hy : y ∈ M.up.V) (hD : M.D y ∈ M.C) : c (X.pr y) = 0 := by
  classical
  obtain ⟨hVo, hb, act, c0, up, U, hP, hF, -⟩ := M.up.ex
  obtain ⟨⟨E, hE, -, -⟩, -, -, -, -, hcont⟩ := (AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds_atEveryPrime (p := p) M.h).2.2 n ξ hξ
  let δ : X.P.F → ℂ_[p] := fun v => c (X.pr v) - ∑ r, E (M.D v r) * c (X.pr (M.up.b r))
  have hδ : ∀ v ∈ M.up.V, ∀ w ∈ M.up.V, δ (v * w) = δ v + E (th p (M.up.ab v)) * δ w := by
    intro v hv w hw
    have hDr : ∀ r, E (M.D (v * w) r) = E (M.D v r) + E (th p (M.up.ab v)) * E (M.D w r) := fun r => by
      rw [show M.D (v * w) = _ from hF.1 v hv w hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    simp only [δ, hDr, map_mul, hx _ ((M.hV v).1 hv) _ ((M.hV w).1 hw), ← hE, ← M.hab v hv, add_mul,
      Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  have h1 : δ 1 = 0 := by
    have h := hδ 1 M.up.V.one_mem 1 M.up.V.one_mem
    rw [one_mul, abelianCoords_one hP.2.2.1, binomialMonomial_zero, map_one, one_mul] at h
    exact left_eq_add.mp h
  have c1 : c 1 = 0 := by
    have h := hx 1 M.V.one_mem 1 M.V.one_mem
    rw [one_mul, show M.ab 1 = 0 from funext fun i => ab_one_apply₃_atEveryPrime M i, binomialMonomial_zero, ← hE, map_one, one_mul] at h
    exact left_eq_add.mp h
  let K : Subgroup M.up.V :=
    { carrier := {v | δ v = 0}
      one_mem' := h1
      mul_mem' := fun {v w} hv hw => by
        have hv' : δ v = 0 := hv
        have hw' : δ w = 0 := hw
        show δ ((v : X.P.F) * w) = 0
        rw [hδ v v.2 w w.2, hv', hw', mul_zero, add_zero]
      inv_mem' := fun {v} hv => by
        have hv' : δ v = 0 := hv
        have h := hδ _ (M.up.V.inv_mem v.2) v v.2
        rw [inv_mul_cancel, h1, hv', mul_zero, add_zero] at h
        exact h.symm }
  have hδc : Continuous fun v : M.up.V => δ v := by
    have h2 : Continuous fun v : M.up.V => (⟨X.pr v, (M.hV _).1 v.2⟩ : M.V) :=
      (X.pr_cont.comp continuous_subtype_val).subtype_mk _
    have h3 : Continuous fun v : M.up.V => c (X.pr v) := hc.comp h2
    refine h3.sub (continuous_finsetSum _ fun r _ => Continuous.mul ?_ continuous_const)
    simp only [hE]
    exact hcont M.up.V Set.univ (fun v => M.D v r)
      (fun I => (continuous_coeff_of_locallyConstant_mod_pow (fun v : M.up.V => M.D v r) (fun k => hF.2.2.2.1 k r) I).continuousOn)
      |> continuousOn_univ.1
  have hK : IsClosed (K : Set M.up.V) := isClosed_eq hδc continuous_const
  have hbK : ∀ r, M.up.b r ∈ K := fun r => by
    show c (X.pr (M.up.b r)) - ∑ r', E (M.up.D (M.up.b r) r') * c (X.pr (M.up.b r')) = 0
    rw [hF.2.1 r, fin_castAdd_zero_eq, Finset.sum_eq_single r
      (fun r' _ h => by rw [Pi.single_eq_of_ne h, map_zero, zero_mul]) (by simp)]
    simp
  have hyK : ∀ v ∈ M.up.V, c (X.pr v) = ∑ r, E (M.D v r) * c (X.pr (M.up.b r)) := fun v hv => by
    have h2 : δ v = 0 := AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix.mem_of_isClosed_of_isFreeProPBasis p X.P.hyp.1.2.2.1 hVo hb K hK hbK ⟨v, hv⟩
    exact sub_eq_zero.1 h2
  rw [hyK y hy]
  generalize M.D y = m at hD
  have k1 : ∀ v ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, ∑ r, E (M.D v r) * c (X.pr (M.up.b r)) = 0 := fun v hv => by
    rw [← hyK v (M.up.cap.1 hv), (X.pr_ker v).2 hv, c1]
  unfold ClosedSurfaceClasses.L0.ModAtEveryPrime.C at hD
  induction hD using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨v, hv, rfl⟩ := hm
    exact k1 v hv
  | zero => exact Finset.sum_eq_zero fun r _ => by rw [Pi.zero_apply, map_zero, zero_mul]
  | add a b _ _ ha hb =>
    refine Eq.trans ?_ ((congrArg₂ (· + ·) ha hb).trans (add_zero 0))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [Pi.add_apply, map_add, add_mul]
  | smul a b _ hb =>
    refine Eq.trans ?_ ((congrArg (E a * ·) hb).trans (mul_zero _))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem hom_eq_zero_of_mem_cuspSpan_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (y0 : X.P.F) (hy0 : y0 ∈ M.up.V) (hD : M.D y0 ∈ M.C)
    (y : X.F) (e0 : X.pr y0 = y) (hab : M.ab y = 0)
    (k : ℕ) (l : X.F → ℤ_[p]) (hl : IsHom p (abModPowKernelAtEveryPrime M k) l) : l y = 0 := by
  classical
  have hy : y ∈ M.V := e0 ▸ (M.hV y0).1 hy0
  have hav : abModPow₂AtEveryPrime M k y = 0 := by funext i; simp [abModPow₂AtEveryPrime, hab]
  let a : (Fin M.h → ZMod (p ^ k)) → X.F → ℂ_[p] := fun x v => GaussFieldAbelConverse.zc p (l (modPowTransferCocycleAtEveryPrime M k x v))
  have hc0 : ∀ t : Fin M.h → ZMod (p ^ k), ∑ x, modPowCharacter k t (-x) * a x y = 0 := by
    intro t
    rw [← e0]
    refine crossedHom_eq_zero_of_mem_cuspSpan_atEveryPrime M (fun i => rootOfUnityAddChar k (t i)) (fun i => zmodCharacter_pow_prime_pow_eq_one k (t i))
      (fun v => ∑ x, modPowCharacter k t (-x) * a x v) ?_ ?_ y0 hy0 hD
    · refine continuous_finsetSum _ fun x _ => continuous_const.mul (isometry_zc.continuous.comp ?_)
      exact hl.1.comp_continuous (continuous_modPowTransferCocycle_atEveryPrime M k x) fun v => modPowTransferCocycle_mem_atEveryPrime M k x v.2
    · intro v hv w hw
      have e : ∀ x, a x (v * w) = a x v + a (x + abModPow₂AtEveryPrime M k v) w := fun x => by
        simp only [a]
        rw [modPowTransferCocycle_mul_atEveryPrime M k x hv hw, hl.2 _ (modPowTransferCocycle_mem_atEveryPrime M k x hv) _ (modPowTransferCocycle_mem_atEveryPrime M k _ hw), map_add]
      simp only [e, mul_add, Finset.sum_add_distrib]
      rw [ev_ab_eq_character_abModPow_atEveryPrime, Finset.mul_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.addRight (abModPow₂AtEveryPrime M k v)) _ _ fun x => ?_
      show _ = modPowCharacter k t (abModPow₂AtEveryPrime M k v) * (modPowCharacter k t (-(x + abModPow₂AtEveryPrime M k v)) * a (x + abModPow₂AtEveryPrime M k v) w)
      rw [← mul_assoc, ← quotientCharacter_add, neg_add_rev, add_neg_cancel_left]
  have hs : ∑ x, (∑ t : Fin M.h → ZMod (p ^ k), modPowCharacter k t (-x)) * a x y = 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t _ => hc0 t
  have ho : ∀ x : Fin M.h → ZMod (p ^ k), ∑ t : Fin M.h → ZMod (p ^ k), modPowCharacter k t (-x) =
      if x = 0 then ((p ^ k : ℕ) : ℂ_[p]) ^ M.h else 0 := fun x => by
    simp only [modPowCharacter]
    rw [zmodPow_character_orthogonality (-x)]
    simp only [neg_eq_zero]
  simp only [ho, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  have hp0 : ((p ^ k : ℕ) : ℂ_[p]) ^ M.h ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have h0 : l (modPowTransferCocycleAtEveryPrime M k 0 y) = 0 :=
    isometry_zc.injective (((mul_eq_zero.1 hs).resolve_left hp0).trans (map_zero _).symm)
  have hs0 : abModPowSection₃AtEveryPrime M k 0 ∈ abModPowKernelAtEveryPrime M k := (mem_abModPowKernel_iff_abModPow_eq_zero_atEveryPrime M k).2 ⟨abModPowSection_mem₂_atEveryPrime M k 0, abModPow_abModPowSection₂_atEveryPrime M k 0⟩
  have hyW : y ∈ abModPowKernelAtEveryPrime M k := (mem_abModPowKernel_iff_abModPow_eq_zero_atEveryPrime M k).2 ⟨hy, hav⟩
  have ht := modPowTransferCocycle_mem_atEveryPrime M k 0 hy
  have e1 : modPowTransferCocycleAtEveryPrime M k 0 y * abModPowSection₃AtEveryPrime M k 0 = abModPowSection₃AtEveryPrime M k 0 * y := by
    rw [modPowTransferCocycleAtEveryPrime, hav, add_zero]; group
  have e2 := hl.2 _ ht _ hs0
  rw [e1, hl.2 _ hs0 _ hyW, h0, zero_add] at e2
  exact add_eq_left.mp e2

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
