import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.QuotientCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.CrossedHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.WeightZero

namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem isometry_zc : Isometry (GaussFieldAbelConverse.zc p) :=
  AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p) fun a : ℤ_[p] => padicComplex_norm_algebraMap (a : ℚ_[p])

theorem hom_modPowerKernel_eq_zero_of_foxDerivative_eq_zero {X : Ctx p} (M : Mod X) (y : X.F) (hy : y ∈ M.V) (hab : M.ab y = 0) (hD : M.D y = 0)
    (k : ℕ) (l : X.F → ℤ_[p]) (hl : IsHom p (abModPowKernel₃ M k) l) : l y = 0 := by
  classical
  have hav : abClassModPow M k y = 0 := by funext i; simp [abClassModPow, hab]
  let a : (Fin M.h → ZMod (p ^ k)) → X.F → ℂ_[p] := fun x v => GaussFieldAbelConverse.zc p (l (transferCocycleModPow M k x v))
  have hc0 : ∀ t : Fin M.h → ZMod (p ^ k), ∑ x, modPowCharacter k t (-x) * a x y = 0 := by
    intro t
    refine crossedHom_eq_zero_of_foxDerivative_eq_zero M (fun i => rootOfUnityAddChar k (t i)) (fun i => zmodCharacter_pow_prime_pow_eq_one k (t i))
      (fun v => ∑ x, modPowCharacter k t (-x) * a x v) ?_ ?_ y hy hD
    · refine continuous_finsetSum _ fun x _ => continuous_const.mul (isometry_zc.continuous.comp ?_)
      exact hl.1.comp_continuous (continuous_sectionCocycle M k x) fun v => sectionCocycle_mem_modPowerKernel M k x v.2
    · intro v hv w hw
      have e : ∀ x, a x (v * w) = a x v + a (x + abClassModPow M k v) w := fun x => by
        simp only [a]
        rw [sectionCocycle_mul M k x hv hw, hl.2 _ (sectionCocycle_mem_modPowerKernel M k x hv) _ (sectionCocycle_mem_modPowerKernel M k _ hw), map_add]
      simp only [e, mul_add, Finset.sum_add_distrib]
      rw [ev_th_eq_quotientCharacter, Finset.mul_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.addRight (abClassModPow M k v)) _ _ fun x => ?_
      show _ = modPowCharacter k t (abClassModPow M k v) * (modPowCharacter k t (-(x + abClassModPow M k v)) * a (x + abClassModPow M k v) w)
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
  have h0 : l (transferCocycleModPow M k 0 y) = 0 :=
    isometry_zc.injective (((mul_eq_zero.1 hs).resolve_left hp0).trans (map_zero _).symm)
  have hs0 : abModPowSection M k 0 ∈ abModPowKernel₃ M k := (mem_modPowerKernel_iff_quotientMap_eq_zero M k).2 ⟨quotientSection_mem M k 0, modPowerQuotientMap_quotientSection M k 0⟩
  have hyW : y ∈ abModPowKernel₃ M k := (mem_modPowerKernel_iff_quotientMap_eq_zero M k).2 ⟨hy, hav⟩
  have ht := sectionCocycle_mem_modPowerKernel M k 0 hy
  have e1 : transferCocycleModPow M k 0 y * abModPowSection M k 0 = abModPowSection M k 0 * y := by
    rw [transferCocycleModPow, hav, add_zero]; group
  have e2 := hl.2 _ ht _ hs0
  rw [e1, hl.2 _ hs0 _ hyW, h0, zero_add] at e2
  exact add_eq_left.mp e2

variable (p) in
theorem unramifiedNormReduction_holds : UnramifiedNormReduction p := by
  intro _ hS hJZ X M y
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have h3 : p ≠ 2 := X.hyp.1.1
    omega
  refine ⟨fun hy => ?_, fun hy hab hD k W hW l hl => ?_⟩
  · have hk : ∀ k, y ∈ abModPowKernel₃ M k := fun k => (hy k _ (isModPowerKernel_modPowerKernel M k)).1
    have hab : M.ab y = 0 := funext fun i => padicInt_eq_zero_of_forall_pow_dvd _ fun m => (pow_dvd_iff_toZModPow_eq_zero₃ m _).2 ((hk m).2 i)
    refine ⟨(hk 0).1, hab, ?_, foxDerivative_weightZero_of_weightOne_vanish hS hJZ hp3 M y hy⟩
    obtain ⟨-, -, act, c, up, U, hD⟩ := M.ex
    rw [dZ_foxDerivative_eq_th_sub_one₂ M act c up U hD y (hk 0).1, hab, binomialMonomial_zero, sub_self]
  · have e : W = abModPowKernel₃ M k := Subgroup.ext fun v => (hW v).trans (isModPowerKernel_modPowerKernel M k v).symm
    subst e
    exact hom_modPowerKernel_eq_zero_of_foxDerivative_eq_zero M y hy hab hD k l hl

end AbsoluteGrothendieck.TransportRankOne.Cof
