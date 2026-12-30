import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SurfaceGroupCharacters.TwistedCocycleCount

namespace AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

theorem twistedCocycles_of_openSubgroups (hT : OpenSubgroupsAreSurfaceGroups) (p : ℕ) [Fact p.Prime] : LeglessGraphSystems.Z_Cut p := by
  intro l _ F _ _ _ _ _ _ g α β N N1 hl hg he hN ⟨a, ha⟩ ⟨y, hy⟩
  obtain ⟨m, hm, t, ht⟩ := exists_galoisField_character_with_kernel p l a hl (N : Subgroup F) N1 hN.1 hN.2 ha y hy
  have htl : IsLocallyConstant t := by
    refine gr_lc_inv _ ((N1 : Subgroup F).subgroupOf N) (N1.isOpen.preimage continuous_subtype_val)
      fun f n hn => ?_
    rw [map_mul, (ht n).2 hn, mul_one]
  have hL := chr_L (N : Subgroup F) N1 hN.1 hN.2 t ht
  obtain ⟨α1, β1, hP⟩ := hT F g α β (N : Subgroup F) hg he N.isOpen
  obtain ⟨hf, hc⟩ := card_pow_le_card_affine_lifts_mul hP t htl
  have : Finite (locallyConstantTwistedCocycles (N : Subgroup F) (characterExtendByZero (N : Subgroup F) t)) := Finite.of_equiv _ (affineLiftsEquivCocycles _ t htl)
  rw [Nat.card_congr (affineLiftsEquivCocycles _ t htl)] at hc
  have hK := GaloisField.card l m hm
  refine ⟨⟨twistedCocyclesCommonZeroSet hL, isOpen_commonZeroSubgroup hL N.isOpen N1.isOpen⟩,
    ⟨⟨⟨le_trans inf_le_left hN.1, le_normaliser_commonZeroSubgroup hL⟩, fun u hu => ((mem_commonZeroSubgroup_iff hL u).1 hu).1,
      exists_relIndex_commonZeroSubgroup_eq_pow hL l m Fact.out hK⟩, commutator_mem_commonZeroSubgroup hL, mem_commonZeroSubgroup_of_commutator_mem hL⟩, ?_⟩
  intro W _ D d h hs hB w0 hw0
  have h1 := card_twistedCocycles_le_pow_sum hL y hy W D d h hB w0 hw0
  have h2 : 1 < Nat.card (GaloisField l m) := Finite.one_lt_card
  have h4 := hc.trans (Nat.mul_le_mul_right _ h1)
  rw [← pow_succ] at h4
  have h3 := (Nat.pow_le_pow_iff_right h2).1 h4
  have h5 : 2 * g - 2 = (g - 1) + (g - 1) := by omega
  rw [h5, mul_add] at hs
  omega

end
end AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
