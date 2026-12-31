import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix

open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem mem_of_isClosed_of_isFreeProPBasis {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hF : ProP p F)
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {d : ℕ} {g : Fin d → V} (hg : IsFreeProPBasis p V d g)
    (K : Subgroup V) (hK : IsClosed (K : Set V)) (hgK : ∀ i, g i ∈ K) (v : V) : v ∈ K := by
  classical
  have hle : Subgroup.closure (Set.range g) ≤ K := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hgK i
  have hd : v ∈ closure (Subgroup.closure (Set.range g) : Set V) := by
    rw [mem_closure_iff]
    intro W hW hvW
    set W' : Set F := Subtype.val '' W with hW'
    have hW'o : IsOpen W' := hV.isOpenMap_subtype_val W hW
    set u : F := (v : F) with hu
    have hU' : IsOpen ((fun w => u * w) ⁻¹' W') := hW'o.preimage (continuous_const_mul u)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU'
      (by simp only [Set.mem_preimage, mul_one]; exact ⟨v, hvW, rfl⟩)
    set N' : Subgroup F := N.toOpenSubgroup.toSubgroup with hN'
    have : N'.Normal := N.isNormal'
    have hNo : IsOpen (N' : Set F) := N.toOpenSubgroup.isOpen'
    obtain ⟨n, hn⟩ := hF N' hNo inferInstance
    have hcard : Nat.card (F ⧸ N') = p ^ n := hn
    have : Finite (F ⧸ N') :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    have hpg : IsPGroup p (F ⧸ N') := IsPGroup.of_card hcard
    set q : F →* F ⧸ N' := QuotientGroup.mk' N' with hqdef
    have hq : IsLocallyConstant (q : F → F ⧸ N') := by
      rw [IsLocallyConstant.iff_exists_open]
      intro a
      refine ⟨(fun w => a⁻¹ * w) ⁻¹' N', hNo.preimage (continuous_const_mul _), ?_, fun w hw => ?_⟩
      · simp [N'.one_mem]
      · exact (QuotientGroup.eq.2 hw).symm
    set φ : V →* F ⧸ N' := q.comp V.subtype with hφ
    have hφlc : IsLocallyConstant (φ : V → F ⧸ N') := by
      rw [MonoidHom.coe_comp]; exact hq.comp_continuous continuous_subtype_val
    set Q : Subgroup (F ⧸ N') := φ.range with hQ
    have hQp : IsPGroup p Q := hpg.to_subgroup Q
    set q' : V →* Q := φ.rangeRestrict with hq'
    have hq'lc : IsLocallyConstant (q' : V → Q) :=
      IsLocallyConstant.desc _ (Subtype.val : Q → F ⧸ N') hφlc Subtype.val_injective
    set K' : Subgroup Q := Subgroup.closure (Set.range fun i => q' (g i)) with hK'
    have hK'p : IsPGroup p K' := hQp.to_subgroup K'
    obtain ⟨f, hf, hfg⟩ := (hg K' hK'p fun i => ⟨q' (g i), Subgroup.subset_closure ⟨i, rfl⟩⟩).exists
    have hlc : IsLocallyConstant (K'.subtype.comp f : V → Q) := by
      rw [MonoidHom.coe_comp]; exact hf.comp _
    have hval : ∀ i, K'.subtype.comp f (g i) = q' (g i) := fun i => by
      show ((f (g i) : K') : Q) = q' (g i)
      rw [hfg i]
    have huniq : q' = K'.subtype.comp f :=
      (hg Q hQp fun i => q' (g i)).unique ⟨hq'lc, fun i => rfl⟩ ⟨hlc, hval⟩
    have hvK : q' v ∈ K' := by rw [huniq]; exact (f v).2
    have hvK' : q' v ∈ (Subgroup.closure (Set.range g)).map q' := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      exact hvK
    obtain ⟨w, hw, hwq⟩ := Subgroup.mem_map.1 hvK'
    have hφw : q (w : F) = q (v : F) := congrArg Subtype.val hwq
    have hmem : (v : F)⁻¹ * (w : F) ∈ N' := QuotientGroup.eq.1 hφw.symm
    have hWw : (w : F) ∈ W' := by
      have := hN hmem
      simpa [hu] using this
    obtain ⟨w0, hw0, hw0w⟩ := hWw
    have : w0 = w := Subtype.ext hw0w
    exact ⟨w, this ▸ hw0, hw⟩
  exact closure_minimal (fun w hw => hle hw) hK hd

end

end AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix
