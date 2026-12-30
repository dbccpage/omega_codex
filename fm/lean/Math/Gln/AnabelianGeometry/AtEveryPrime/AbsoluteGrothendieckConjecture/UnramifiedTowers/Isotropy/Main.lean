import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.Isotropy.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Lifts

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.CrossedHomIsotropy
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Du
open scoped MvPowerSeries.WithPiTopology

noncomputable section

theorem th_iZ_eq_rescale_neg_one_atEveryPrime {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (f : padicIntMvPowerSeries p M.h) :
    restrictToSigmaHomAtEveryPrime z (integralInversionRingHom f) = PowerSeries.rescale (-1) (onZ z.G.io z.β f) := by
  rw [restrictToSigmaHom_apply_atEveryPrime, onZ, ← inversion_map_zc, AbsoluteGrothendieck.W71.Sn.onS_invA, onZ]

theorem unramifiedTower_isotropy_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.UnramifiedTowerOpen.Iso_Cut_atEveryPrime p := by
  intro X M z Q _ _ _ _ _ _ f g n α β y u ξ ξ' hf hQ hK hF hM hy hu hξ hξ'
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := M.ex
  have hab : ∀ i, IsHom p M.V fun y => M.ab y i := hP.2.2.1
  have hVc : IsCompact (M.V : Set X.F) := (Subgroup.isClosed_of_isOpen _ hVo).isCompact
  haveI : CompactSpace M.V := isCompact_iff_compactSpace.mp hVc
  haveI : CompactSpace (M.V.map f) := isCompact_iff_compactSpace.mp (by
    rw [Subgroup.coe_map]
    exact hVc.image hf)
  let S : ProPSurfaceGroupDuality.Gen g n → M.V := Sum.elim α (Sum.elim β y)
  have hS : ∀ t, gensAtEveryPrime α β y t = (S t : X.F) := by
    rintro (i | i | i) <;> rfl
  let ψ := groupElementUnitHomAtEveryPrime M hab
  have hψ : ∀ v, (ψ v : padicIntMvPowerSeries p M.h) = th p (M.ab (v : X.F)) := fun v => rfl
  have hψi : ∀ v, ((ψ⁻¹ v : (padicIntMvPowerSeries p M.h)ˣ) : padicIntMvPowerSeries p M.h) = th p (-M.ab (v : X.F)) := fun v => rfl
  have hπ : ∀ v : M.V, f.subgroupMap M.V v = 1 → f v = 1 := fun v hv => congrArg Subtype.val hv
  have key := ev_z_eq_zero_of_relG_eq_one (ProPSurfaceGroupDuality.surfaceDuality_sections_exist p) (f.subgroupMap M.V)
    ((hf.comp continuous_subtype_val).subtype_mk _) (f.subgroupMap_surjective M.V)
    (AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hQ _) hF ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 M.h).1 ψ
    (continuous_of_isLocallyConstant_mk_pow fun k => isLocallyConstant_mk_binomialMonomial hab k) (fun v => ξ v) (fun v => integralInversionRingHom (ξ' v))
    ⟨continuous_of_isLocallyConstant_mk_pow hξ.2.1, fun v w => hξ.1 v v.2 w w.2⟩
    ⟨continuous_integralInversion.comp (continuous_of_isLocallyConstant_mk_pow hξ'.2.1), fun v w => by
      rw [hψi, ← integralInversion_th, ← map_mul, ← map_add]
      exact congrArg integralInversionRingHom (hξ'.1 v v.2 w w.2)⟩
    (fun v hv => ⟨Units.ext (by rw [hψ, (hK v (hπ v hv)).2]; exact (BinomialCharacter.binomialCharacterProperties_holds p M.h).2.1),
      hξ.2.2 v (hπ v hv), by rw [hξ'.2.2 v (hπ v hv), map_zero]⟩)
    S hM.2.2.1 fun c => Subtype.ext (hy c)
  have h := (ProPSurfaceGroupDuality.surfaceDuality_ring_map_functoriality _ _ (restrictToSigmaHomAtEveryPrime z) g n (ψ ∘ S) u (fun t => by
    rw [Function.comp_apply, hψ, restrictToSigmaHom_th_atEveryPrime (W71.discFunctionProperties_holds₃ p), hu, hS]
    rfl) ((fun v : M.V => ξ v) ∘ S) ((fun v : M.V => integralInversionRingHom (ξ' v)) ∘ S)).2
  rw [key, map_zero] at h
  convert h using 3
  · funext t
    rw [hS, Function.comp_apply, restrictToSigmaHom_apply_atEveryPrime]
    rfl
  · funext t
    rw [hS, Function.comp_apply, Function.comp_apply, th_iZ_eq_rescale_neg_one_atEveryPrime]

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.CrossedHomIsotropy
