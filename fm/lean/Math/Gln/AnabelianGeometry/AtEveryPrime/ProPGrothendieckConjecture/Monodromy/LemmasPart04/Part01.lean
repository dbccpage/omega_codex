import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart04.Part01
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart07.Statement
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.Part04


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.H
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical

theorem e8_of_atEveryPrime (th : T.WeightZeroOneKillingOperatorAtEveryPrime) : E8AtEveryPrime := by
  intro p hp Y E _ _ _ α cα i r cr ro rk dk
  obtain ⟨A, F, f1, f2, f3⟩ := th p Y E α cα i r cr ro rk
  refine f3 fun O₀ l hl => ?_
  obtain ⟨U, le, dk⟩ := dk O₀ (A + 2)
  obtain ⟨O, OU, cO, C, f2⟩ := f2 U
  refine ⟨O, OU.trans le, cO, ?_⟩
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have hV : ProP p U.toSubgroup := fun N n _ => by
    obtain ⟨e, he⟩ := Y.pro ⟨N.map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow hp.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  obtain ⟨g, -, -, x, -, sf⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds_atEveryPrime p Y U.toSubgroup).1 U.isOpen
  have ci : ∀ {N : Subgroup Y.Q} (h : N ≤ U.toSubgroup), Continuous (Subgroup.inclusion h) := fun h => continuous_subtype_val.subtype_mk _
  have ho : ∀ {N : Subgroup Y.Q} (h : N ≤ U.toSubgroup) {ψ : U.toSubgroup →* ℂ_[p]} {c}, IsOpenCharacteristicSubgroup N → c ∈ ContinuousTwistedCocycles ψ → (∀ u, ψ (Subgroup.inclusion h u) = 1) → IsZeroExtendedHom N (eL (Subgroup.inclusion h) c) := fun h ψ c n m k =>
    additiveOn_extension n.1 ((continuous_and_cocycle_of_mem_Zc₂ m).1.comp (ci h)) fun u v => by rw [map_mul, (continuous_and_cocycle_of_mem_Zc₂ m).2, k, one_mul]
  choose c c1 c2 using fun j => h_ex (π := (1 : U.toSubgroup →* PUnit)) hV sf (.const 1) (i := j) rfl 1
  replace c1 : ∀ j, c j ∈ ContinuousTwistedCocycles (1 : U.toSubgroup →* ℂ_[p]) := c1
  have e : (fun u : U.toSubgroup => l u) = ∑ j, l (x j) • c j := trivial_cocycle_ext_generators hV sf (Submodule.subset_span ⟨hl.1.comp continuous_subtype_val, fun u v => by simpa using hl.2.2 _ (le u.2) _ (le v.2)⟩)
    (sum_mem fun j _ => Submodule.smul_mem _ _ (c1 j)) (funext fun j => by simp [show ∀ i, c i (x j) = _ from fun i => congrFun (c2 i) j, Pi.single_apply, -Fintype.sum_sum_type])
  rw [show Set.indicator O l = eL (Subgroup.inclusion OU) fun u : U.toSubgroup => l u from funext fun y => by by_cases h : y ∈ O <;> simp [eL, eF, h], e, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, map_smul]
  refine smul_eq_zero_of_right _ (funext fun z => ?_)
  obtain ⟨g1, g2, -⟩ := f1 O _ cO (ho OU cO (c1 j) fun _ => rfl)
  refine (em (z ∈ O)).elim (fun zO => ?_) (g1.2.1 z)
  obtain ⟨ab, S, q, a1, a2, a3, -, dk⟩ := dk (x j.swap) 1
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (zC p), SenTheoryCharts.norm_zC₂, PadicInt.norm_p]
  have q0 : 0 < ‖((p : ℂ_[p]) ^ q) ^ S.card‖ := by rw [norm_pow, norm_pow, np]; positivity
  refine norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (ge_of_tendsto' (mul_zero C ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 p0).le (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt))).const_mul C) fun n => ?_) q0)
  obtain ⟨N, hN, cN, bd⟩ := f2 n
  have NO : N ≤ O := fun y m => ((hN y).1 m).1
  have NU := NO.trans OU
  let π : U.toSubgroup →* Multiplicative (Fin (A + 2) → ZMod (p ^ n)) := (AddMonoidHom.toMultiplicative ((PadicInt.toZModPow n).toAddMonoidHom.compLeft _)).comp ab
  have cz : Continuous (PadicInt.toZModPow (p := p) n) := continuous_of_continuousAt_zero _ (EventuallyEq.continuousAt (y := 0) (mem_of_superset (Metric.closedBall_mem_nhds 0 (zpow_pos p0 (-n : ℤ))) fun y m =>
    (PadicInt.ker_toZModPow n).ge ((PadicInt.norm_le_pow_iff_mem_span_pow y n).1 (mem_closedBall_zero_iff.1 m))))
  have cπ : ∀ s, Continuous fun u => (π u).toAdd s := fun s => cz.comp ((continuous_apply s).comp (continuous_toAdd.comp a1))
  have πN : ∀ u, π (Subgroup.inclusion NU u) = 1 := fun u => toAdd.injective (funext fun s => (dif_pos (NO u.2)).symm.trans (((hN u).1 u.2).2 (eF (Subgroup.inclusion OU) fun u => (π u).toAdd s)
    (additiveOn_extension cO.1 ((cπ s).comp (ci OU)) fun u v => by rw [map_mul, map_mul]; rfl)))
  have lc : IsLocallyConstant π := (IsLocallyConstant.iff_continuous _).2 (continuous_ofAdd.comp (continuous_pi cπ))
  have su : Function.Surjective π := fun v => (a2 (ofAdd fun s => ((v.toAdd s).val : ℤ_[p]))).imp fun u e => toAdd.injective (funext fun s => by simp [π, e])
  obtain ⟨ε⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative (Fin (A + 2) → ZMod (p ^ n))) ℂ_[p]
  let _ := Fintype.ofEquiv _ ε.symm.toEquiv
  choose d d1 using h_ex hV sf lc (i := j) (by simp [π, a3])
  have k1 : ∀ χ u, ch (p := p) π χ (Subgroup.inclusion NU u) = 1 := fun χ u => by simp [πN]
  have k2 : ∀ χ ≠ 1, (∏ s ∈ S, ∑ j ∈ Finset.range (p ^ q), ch π χ s ^ j) • F (eL (Subgroup.inclusion NU) (d χ)) = 0 := fun χ o => by
    by_cases h : ∀ a ∈ S, ch π χ a ^ p ^ q = 1 → ch π χ a = 1
    swap
    · push Not at h
      obtain ⟨a, m, u, v⟩ := h
      rw [Finset.prod_eq_zero m (by rw [geom_sum_eq v, u, sub_self, zero_div]), zero_smul]
    let ι : N → (ch π χ).ker := fun u => ⟨_, k1 χ u⟩
    refine smul_eq_zero_of_right _ ((Submodule.span_le (p := LinearMap.ker (F ∘ₗ eL ι))).2 ?_ (dk _ (lc.comp fun a => (χ a : ℂ_[p])) (fun u m => by simp [π, show ab u = 1 from m])
      (fun e => o (MonoidHom.ext (su.forall.2 fun u => Units.ext (DFunLike.congr_fun e u)))) h _ (d1 χ).1))
    rintro f ⟨u1, u2, m, m1, u3⟩
    refine (f1 N _ cN (additiveOn_extension (ι := ι) cN.1 (u1.comp ((ci NU).subtype_mk _)) fun u v => u2 (ι u) (ι v))).2.2 m m1 (u3.mono fun e k u v => ?_)
    have := cN.2 (α e) (cα.comp (Continuous.prodMk_right e)) u v
    rw [eF, eF, dif_pos this, dif_pos v]
    exact k _ _ rfl
  have := bd (eL (Subgroup.inclusion NU) (∑ χ, (∏ s ∈ S, ∑ j ∈ Finset.range (p ^ q), ch π χ s ^ j) • d χ)) _ (additiveOn_extension cN.1 (Continuous.comp (by
    rw [Finset.sum_fn]; exact continuous_finsetSum _ fun χ _ => (continuous_and_cocycle_of_mem_Zc₂ (d1 χ).1).1.const_mul _) (ci NU)) fun u v => by
      simp only [Finset.sum_apply, Pi.smul_apply, map_mul (Subgroup.inclusion NU), (continuous_and_cocycle_of_mem_Zc₂ (d1 _).1).2, k1, one_mul, smul_add, Finset.sum_add_distrib]) (fun y => by
    show ‖eF _ _ y‖ ≤ _
    rw [eF]
    split_ifs with h
    exacts [by simpa only [map_one, one_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using norm_sum_characters_le_norm_card hV sf d1 S (p ^ q) _ 1, norm_zero.trans_le (norm_nonneg _)]) (z ^ p ^ n)
  simp only [map_sum, map_smul] at this
  rw [Finset.sum_eq_single 1 (fun χ _ => k2 χ) (by simp), trivial_cocycle_ext_generators hV sf (d1 1).1 (c1 j) ((d1 1).2.trans (c2 j).symm), show eL (Subgroup.inclusion NU) (c j) = Set.indicator N (eL (Subgroup.inclusion OU) (c j)) from funext fun y => by
    by_cases h : y ∈ N
    · rw [Set.indicator_of_mem h]; exact (dif_pos h).trans (dif_pos (t := fun h => c j (Subgroup.inclusion OU ⟨y, h⟩)) (NO h)).symm
    · rw [Set.indicator_of_notMem h]; exact dif_neg h, g2 N NO cN, Pi.smul_apply, Set.indicator_of_mem ((hN _).2 ⟨pow_mem zO _, fun f h => by rw [additiveOn_map_pow h zO, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩), additiveOn_map_pow g1 zO,
    Fintype.card_congr ε.toEquiv] at this
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply, map_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Finset.prod_const, smul_eq_mul, norm_mul, Fintype.card_multiplicative, Fintype.card_pi, ZMod.card,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, norm_pow, np] at this ⊢
  refine le_of_mul_le_mul_left ((Eq.trans_le (mul_left_comm _ _ _) this).trans_eq ?_) (pow_pos (inv_pos.2 p0) n)
  rw [pow_mul, inv_pow, pow_add, inv_pow, inv_pow]
  field_simp

end ProPGrothendieck.MonodromyTensorLemmas.H
