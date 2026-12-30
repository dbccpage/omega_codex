import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.LevelSubgroups.VanishingOnSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.LevelSubgroups.Lemmas


namespace AbsoluteGrothendieck.W80.I
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Th AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X)

def modPowerLevelSubgroupAtEveryPrime (k : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i}
  one_mem' := ⟨M.V.one_mem, fun i => by
    have := level_ab_mul_eq_add_atEveryPrime M M.V.one_mem M.V.one_mem
    rw [mul_one] at this
    rw [add_eq_left.mp this.symm]; simp⟩
  mul_mem' := fun {a b} ha hb => ⟨M.V.mul_mem ha.1 hb.1, fun i => by
    rw [level_ab_mul_eq_add_atEveryPrime M ha.1 hb.1]; exact dvd_add (ha.2 i) (hb.2 i)⟩
  inv_mem' := fun {a} ha => ⟨M.V.inv_mem ha.1, fun i => by
    rw [level_ab_inv_eq_neg_atEveryPrime M ha.1]; exact (ha.2 i).neg_right⟩

theorem continuous_ab_on_level_atEveryPrime : Continuous fun v : M.V => M.ab v := by
  obtain ⟨-, -, act, -, -, U, hP, -⟩ := M.ex
  exact continuous_pi fun i => (hP.2.2.1 i).1.domRestrict

theorem isOpen_of_isModPowerKernel_atEveryPrime {k : ℕ} {W : Subgroup X.F} (hW : M.IsModPowerKernel k W) : IsOpen (W : Set X.F) := by
  have h1 : IsOpen {v : M.V | ∀ i, PadicInt.toZModPow k (M.ab v i) = 0} := by
    have := (isLocallyConstant_pi_fin fun i => (isLocallyConstant_toZModPow₃ (p := p) k).comp_continuous
      ((continuous_apply i).comp (continuous_ab_on_level_atEveryPrime M))).isOpen_fiber 0
    convert this using 1
    ext v; simp [funext_iff]
  convert M.ex.1.isOpenMap_subtype_val _ h1 using 1
  ext v
  have e : ∀ a : ℤ_[p], PadicInt.toZModPow k a = 0 ↔ (p : ℤ_[p]) ^ k ∣ a := fun a => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  simp only [SetLike.mem_coe, hW v, Set.mem_image, e]
  exact ⟨fun h => ⟨⟨v, h.1⟩, h.2, rfl⟩, fun ⟨u, hu, e⟩ => e ▸ ⟨u.2, hu⟩⟩

theorem D_eq_zero_of_homs_vanish_on_modPowerKernels_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) {y : X.F}
    (hy : ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → y ∈ W ∧ ∀ l, IsHom p W l → l y = 0) : M.D y = 0 := by
  classical
  funext r
  refine eq_of_forall_sub_mem_maximalIdeal_pow p fun k => ?_
  rw [← Ideal.Quotient.eq]
  have hW : M.IsModPowerKernel k (modPowerLevelSubgroupAtEveryPrime M k) := fun v => Iff.rfl
  obtain ⟨M', e, -⟩ := (hEx.2.2.2 X).1 _ (isOpen_of_isModPowerKernel_atEveryPrime M hW)
  rw [← e] at hW
  obtain ⟨hy1, hy2⟩ := hy k _ hW
  have hb := M'.ex.2.1
  have hle : M'.V ≤ M.V := fun v hv => ((hW v).mp hv).1
  have hth : ∀ v ∈ M'.V, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (th p (M.ab v)) = 1 := fun v hv => by
    rw [mk_binomialMonomial, ← truncatedBinomialMonomial_zero]
    congr 1
    funext i
    rw [Pi.zero_apply, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact ((hW v).mp hv).2 i
  let f1 : M'.V →* Multiplicative (truncatedSeriesRing p M.h k) := MonoidHom.mk'
    (fun v => Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D v r))) fun a b => by
      rw [← ofAdd_add, Subgroup.coe_mul, twisted_cocycle_D_mul_atEveryPrime M (hle a.2) (hle b.2), map_add, map_mul, hth _ a.2, one_mul]
  let f2 : M'.V →* Multiplicative (truncatedSeriesRing p M.h k) := MonoidHom.mk'
    (fun v => Multiplicative.ofAdd (Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k)
      (∑ l, MvPowerSeries.C (padicAbelianization hb v l) * M.D (M'.b l) r))) fun a b => by
      rw [← ofAdd_add, ← map_add, padicAbelianization_mul, ← Finset.sum_add_distrib]
      simp only [Pi.add_apply, map_add, add_mul]
  obtain ⟨-, -, act, -, -, U, -, hD, -⟩ := M.ex
  have hP : IsPGroup p (Multiplicative (truncatedSeriesRing p M.h k)) := by
    obtain ⟨n, hn⟩ := truncatedSeriesRing_card (p := p) (d := M.h) k
    exact IsPGroup.of_card hn
  have l1 : IsLocallyConstant f1 := ((hD.2.2.2.1 k r).comp_continuous
    (continuous_subtype_val.subtype_mk fun v : M'.V => hle v.2)).comp Multiplicative.ofAdd
  have l2 : IsLocallyConstant f2 := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    filter_upwards [(isLocallyConstant_pi_fin fun l => padicAbelianization_lc hb k l).eventually_eq u] with u' hu'
    refine congrArg Multiplicative.ofAdd (Ideal.Quotient.eq.mpr ?_)
    rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun l _ => ?_
    rw [← sub_mul, ← map_sub]
    obtain ⟨t, ht⟩ := (toZModPow_eq_iff_pow_dvd_sub₂ p _ _ _).mp (congrFun hu' l)
    rw [ht, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) k))
  have e := locallyConstant_hom_ext_of_isPGroup hb hP l1 l2 fun i => by
    refine congrArg Multiplicative.ofAdd (congrArg _ ?_)
    simp [padicAbelianization_gen, Pi.single_apply, apply_ite MvPowerSeries.C]
  have h0 : ∀ l, padicAbelianization hb ⟨y, hy1⟩ l = 0 := fun l => by
    have := hy2 (fun x => if h : x ∈ M'.V then padicAbelianization hb ⟨x, h⟩ l else 0) ⟨?_, fun a ha b hb' => ?_⟩
    · simpa [hy1] using this
    · rw [continuousOn_iff_continuous_restrict]
      exact ((continuous_apply l).comp (AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_ab_cont p hb)).congr fun v => by
        simp [v.2]
    · simp only [dif_pos ha, dif_pos hb', dif_pos (M'.V.mul_mem ha hb')]
      exact congrFun (padicAbelianization_mul hb ⟨a, ha⟩ ⟨b, hb'⟩) l
  have := congrArg Multiplicative.toAdd (DFunLike.congr_fun e ⟨y, hy1⟩)
  refine this.trans ?_
  show Ideal.Quotient.mk _ _ = _
  simp [h0]

end

end AbsoluteGrothendieck.W80.I
