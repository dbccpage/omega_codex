import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusConstant
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Statement

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR MoebiusChainField SpecialisationDatum SpecialisationGaussData RootLiftingAlongResidue MoebiusPointInjective KummerPreimageReduction ResidueEmbeddingOfPlace
  MoebiusResidueEmbedding

theorem reducedChainMemResidueRange_of (hCi : NormalisedChainInTower) : ReducedChainMemResidueRange := by
  intro K _ p l n a u hl hn ha hu P zb0 Sb0 hc0
  obtain ⟨-, hp, hpl, hch, -, hinj⟩ := hu
  have hlu : (l : ClosureResidueField u) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (ClosureResidueField u) p l).mp h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).mp this)
  have hlK := natNe u hlu
  have key : ∀ zb Sb, Chain l (abar u a) zb Sb →
      ∃ z S, Chain l a z S ∧ ∃ hz : z ∈ MarkedLineTower l a, ∃ hw : (⟨z, hz⟩ : MarkedLineTower l a) ∈ P.w,
        J P ⟨⟨z, hz⟩, hw⟩ = zb ∧ Inv u S ∧ redPt u '' S = Sb ∧
        ∀ d : ClosureResidueField u, zb ≠ algebraMap (ClosureResidueField u) _ d := by
    intro zb Sb h
    induction h with
    | base =>
      refine ⟨((tM l a : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))), Set.range a, Chain.base,
        (tM l a).2, tMem P, residueImage_eq_ratFunc_X P, ⟨?_, ?_⟩, (Set.range_comp _ _).symm, ?_⟩
      · have h2 : 2 < n := by omega
        exact ⟨⟨2, h2⟩, (ha.2 ⟨2, h2⟩).2.2 rfl⟩
      · rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ e
        exact congrArg a (hinj e)
      · intro d e
        rw [IsScalarTower.algebraMap_apply (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))] at e
        have e2 := (algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).injective e
        rw [RatFunc.algebraMap_eq_C] at e2
        have := congrArg RatFunc.intDegree e2
        rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
        exact one_ne_zero this
    | @step yb zb1 Sb1 alb beb hyb halb hbeb hneb hzb ih =>
      obtain ⟨y, S, hcy, hy, hyw, hJy, hS, himg, hyc⟩ := ih
      rw [← himg] at halb hbeb
      obtain ⟨al, hal, rfl⟩ := halb
      obtain ⟨be, hbe, rfl⟩ := hbeb
      have hne : al ≠ be := fun e => hneb (by rw [e])
      obtain ⟨m, hm, hJm⟩ := exists_moebius_lift_residue_embedding P ⟨⟨y, hy⟩, hyw⟩ (by rw [hJy]; exact hyc) al be hne
        (fun c h => memU hS (h ▸ hal)) (fun c h => memU hS (h ▸ hbe))
      rw [hJy] at hJm
      obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_pow_nat_eq
        ((m : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))) hl.pos
      have ch0 : Chain l a z0 (ovr l al be S) := Chain.step hcy hal hbe hne (hz0.trans hm)
      obtain ⟨hz0M, -⟩ := hCi (HE.Cl K) l n a inferInstance hl hlK hn ha z0 _ ch0
      set z0M : MarkedLineTower l a := ⟨z0, hz0M⟩ with hyp531
      have hpow : z0M ^ l = (m : MarkedLineTower l a) := Subtype.ext (by simpa [z0M] using hz0)
      have hz0w : z0M ∈ P.w := memPow P.w z0M hl.ne_zero (hpow ▸ m.2)
      have hJ0 : J P ⟨z0M, hz0w⟩ ^ l = moebiusCoordinate (redPt u al) (redPt u be) yb := by
        rw [← residue_embedding_map_pow, ← hJm]
        congr 1
        exact Subtype.ext hpow
      have hzc : ∀ d : ClosureResidueField u, zb1 ≠ algebraMap (ClosureResidueField u) _ d := by
        intro d e
        rw [e, ← map_pow] at hzb
        obtain ⟨e2, he2⟩ := const_of_moebius_eq_const _ _ hneb yb _ hzb.symm
        exact hyc e2 he2
      have hzb0 : zb1 ≠ 0 := by
        have := hzc 0
        rwa [map_zero] at this
      have hJ0ne : J P ⟨z0M, hz0w⟩ ≠ 0 := by
        intro e
        rw [e, zero_pow hl.ne_zero, ← hzb] at hJ0
        exact pow_ne_zero l hzb0 hJ0.symm
      have hζ : (J P ⟨z0M, hz0w⟩ / zb1)⁻¹ ^ l = 1 := by
        rw [inv_pow, div_pow, hJ0, ← hzb, div_self (pow_ne_zero l hzb0), inv_one]
      obtain ⟨ξ, hξ, hξl, hξr⟩ := liftE u hl hlu _ hζ
      refine ⟨((cM l a ξ * z0M : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))), ovr l al be S,
        ?_, (cM l a ξ * z0M).2, mul_mem (cMem P ξ hξ) hz0w, ?_, invariant_kummer_preimage hl hlu hS hal hbe hne,
        by rw [image_reduction_kummer_preimage hl hlu hS hal hbe hne, himg], hzc⟩
      · apply Chain.step hcy hal hbe hne
        rw [IntermediateField.coe_mul, coe_cM_eq_algebraMap, mul_pow, ← map_pow, hξl, map_one, one_mul]
        exact hz0.trans hm
      · have e1 : J P ⟨cM l a ξ * z0M, mul_mem (cMem P ξ hξ) hz0w⟩ =
            J P ⟨cM l a ξ, cMem P ξ hξ⟩ * J P ⟨z0M, hz0w⟩ := residueImage_mul P ⟨cM l a ξ, cMem P ξ hξ⟩ ⟨z0M, hz0w⟩
        rw [e1, residueImage_const P ξ hξ, hξr]
        field_simp
  obtain ⟨z, S, -, hz, hw, hJ, -⟩ := key zb0 Sb0 hc0
  exact ⟨IsLocalRing.residue P.w ⟨⟨z, hz⟩, hw⟩, hJ⟩

end G
end PadicSections
