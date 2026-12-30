import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem place_stabilizers_atEveryPrime (h : InAtEveryPrime p) : Plc_Cut p := by
  intro M _ _ _ _ _ F _ _ _ _ _ _ n x b S π ε hπ hε hC
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have hF := ((h.grp (Qb p) M (AlgebraicClosure M) S).2.2 F π hπ).1
  obtain ⟨hc, hs, hk⟩ := hπ
  have hq : ∀ c : Qb p, algebraMap (Qb p) (KernelFixedField₃ π) c = algebraMap M (KernelFixedField₃ π) (algebraMap (Qb p) M c) :=
    fun c => Subtype.ext (IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M) c)
  refine ⟨exists_acts_kernelField hc hs, fun ac ha => ⟨injective_of_acts_kernelField hc hs ha, exists_open_normal_fixing_kernelField hc hs ha, fixed_iff_mem_range_algebraMap_kernelField hs ha, fun V => ?_,
    fun O O' hO => exists_conj_valuationSubring_of_comap_eq hc ha O.1 O'.1 hO, fun O => ?_⟩⟩
  · obtain ⟨O, hO⟩ := LN.exists_valuationSubring_comap_eq₁₇ (algebraMap M (KernelFixedField₃ π)) V.1
    refine ⟨⟨O, fun c => ?_, ?_⟩, hO⟩
    · rw [hq, ← ValuationSubring.mem_comap, hO]
      exact V.2.1 c
    · rintro rfl
      exact V.2.2 (hO.symm.trans (eq_top_iff.2 fun z _ => ValuationSubring.mem_top _))
  · let V : Place (Qb p) M := ⟨O.1.comap (algebraMap M (KernelFixedField₃ π)), fun c => by
      rw [ValuationSubring.mem_comap, ← hq]; exact O.2.1 c, valuationSubring_comap_ne_top O.2.2⟩
    obtain ⟨O1, h1⟩ := LN.exists_valuationSubring_comap_eq₁₇ (algebraMap (KernelFixedField₃ π) (AlgebraicClosure M)) O.1
    have h2 : O1.comap (algebraMap M (AlgebraicClosure M)) = V.1 := by
      ext m
      exact SetLike.ext_iff.1 h1 (algebraMap M (KernelFixedField₃ π) m)
    refine ⟨V, rfl, fun hV d hd => ?_, fun c hb => ?_⟩
    · obtain ⟨δ, h3, rfl⟩ := (stabilises_iff_exists_lift_stabilises hc hs ha h1 d).1 hd
      exact (hk δ).2 fun N _ _ _ hN => hN V O1 δ hV ⟨h2, h3⟩
    · obtain ⟨t, ht⟩ := exists_mem_cyc_conj_iff_exists_inertia h.pow hc hF hε (hC.2.2 c) (h2.trans (congrArg Subtype.val hb))
      refine ⟨t, fun d => ?_⟩
      rw [ht, stabilises_iff_exists_lift_stabilises hc hs ha h1]
      exact exists_congr fun δ => and_congr_left fun _ =>
        (and_iff_right (h2.trans (congrArg Subtype.val hb))).symm

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
