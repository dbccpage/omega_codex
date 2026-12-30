import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.ClosedAndDegree

noncomputable section

namespace PadicSections
namespace G

theorem levelZeroDatumExists_of_parts (hComp : AbsoluteGaloisCompact) (hSep : OpenNormalSeparate) (hDF : ConstantDegreeExists) (hDU : ConstantDegreeUnique)
    (hDO : ConstantDegreeSurjective) (hD0 : DegreesMultiplesDense) (hOn : LevelZeroPartnerExists) (hCL : LevelZeroConjLeftStable) (hCR : LevelZeroConjRightStable)
    (hPw : LevelZeroProfinitePowStable) (hDE : PartnersSameDegree) (hC1 : LevelZeroCyclicClassLocallyConstant) (hIn : LevelZeroClauseViaMackey) : LevelZeroDatumExists := by
  intro hN3 hR1 hR2 p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨dK, hdK, hdKd⟩ := hDF p K
  obtain ⟨d1, hd1, hd1d⟩ := hDF p (RatFunc (ZMod p))
  let MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (HE.RatFuncZModGaloisGroup p) :=
    ⟨fun g => dK (g : HE.GK K), d1, levelZeroPartners D e1 t m⟩
  have hU1 : ∀ x a, HE.CDegIs p x a → d1 x = a := fun x a h => hDU p _ x _ _ (hd1 x) h
  have hUK : ∀ (g : HE.GK K) a, HE.CDegIs p g a → dK g = a := fun g a h => hDU p _ g _ _ (hdK g) h
  obtain ⟨d0, hd0, ⟨g0, hg0⟩, hall, hmul, hdense⟩ :=
    hD0 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1
  have hpow : ∀ g x g₁ x₁ (a : ProfiniteInteger), (g, x) ∈ MD.CC → IsProfinitePow g a g₁ → IsProfinitePow x a x₁ →
      (g₁, x₁) ∈ MD.CC := hPw p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1
  have hc1 := hC1 hR1 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1
  have hCl : IsClosed ((D.Km m).fixingSubgroup : Set (HE.GK K)) :=
    haveI := (hR.2.1.2.2.2.2.2.2.2.1 m).1
    IntermediateField.fixingSubgroup_isClosed _
  haveI := hComp K
  haveI : CompactSpace (D.Km m).fixingSubgroup := isCompact_iff_compactSpace.mp hCl.isCompact
  haveI := hComp (RatFunc (ZMod p))
  refine ⟨MD, rfl, ?_, fun g => hdK _, fun x => hd1 x, hIn hR1 hR2 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 MD rfl⟩
  refine
    { prof' := ⟨inferInstance, inferInstance, inferInstance⟩
      isProfinite₂ := ⟨inferInstance, inferInstance, inferInstance⟩
      deg'_deg := isProfiniteDegree_restrict _ dK hdKd
      deg_deg := hd1d
      deg_onto := fun a => by
        obtain ⟨x, hx⟩ := hDO p a
        exact ⟨x, hU1 x a hx⟩
      deg'_d0 := ⟨d0, hd0, ⟨g0, hUK _ _ hg0⟩, fun a => by
          obtain ⟨g, hg⟩ := hall a
          exact ⟨g, hUK _ _ hg⟩, fun g => by
          obtain ⟨a, ha⟩ := hmul g
          exact ⟨a, hUK _ _ ha⟩⟩
      deg'_dense := by
        refine hdense.mono ?_
        rintro g ⟨k, hk, hg⟩
        exact ⟨k, hk, hUK _ _ hg⟩
      noTors := fun x n hn h => hN3 p x n hn h
      closed := isClosed_levelZeroPartners D e1 t m
      onto := hOn p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1
      conj' := hCL p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1
      conj := hCR p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1
      pow := hpow
      deg_eq := fun g x h => (hU1 x _ (hDE p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 g x h _ (hdK _)))
      one := ?_
      C1 := hc1 }
  intro x hx
  have h11 : ((1 : (D.Km m).fixingSubgroup), (1 : HE.RatFuncZModGaloisGroup p)) ∈ MD.CC := by
    refine hpow 1 x 1 1 ProfiniteInteger.zero hx ?_ ?_ <;>
    · intro N hN hi
      refine ⟨N.index, ?_, ?_⟩
      · simp [ProfiniteInteger.zero, ProfiniteInteger.ofNat] <;> rfl
      · haveI := hN.2
        simpa using Subgroup.pow_index_mem N _
  apply hSep
  intro N hN
  haveI := hN.2
  obtain ⟨N'', -, hN''⟩ := hc1 N hN.1
  obtain ⟨c, hc⟩ := hN'' 1 1 x 1 (by simp [one_mem]) hx h11
  have : (QuotientGroup.mk x : HE.RatFuncZModGaloisGroup p ⧸ N) = 1 := by
    have hm : (MulAut.conj c).toMonoidHom (QuotientGroup.mk x : HE.RatFuncZModGaloisGroup p ⧸ N) ∈
        Subgroup.zpowers (QuotientGroup.mk (1 : HE.RatFuncZModGaloisGroup p) : HE.RatFuncZModGaloisGroup p ⧸ N) := by
      rw [hc]; exact Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers _)
    rw [QuotientGroup.mk_one, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hm
    simpa using hm
  exact (QuotientGroup.eq_one_iff x).mp this

end G
end PadicSections

end
