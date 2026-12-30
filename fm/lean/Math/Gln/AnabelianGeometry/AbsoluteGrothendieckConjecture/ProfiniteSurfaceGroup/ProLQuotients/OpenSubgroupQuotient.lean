import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.ExistenceAndFactorisation

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem gr_up : Up_Cut := by
  intro l _ F _ _ _ _ _ _ U hU
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  refine ⟨gr_up_ex l U, ?_⟩
  intro F1 _ _ _ _ _ _ q hq
  refine ⟨proP_of_largest_proL_quotient q hq, ?_, fun P _ _ t hP ht => gr_up_fac q hq P t hP ht, ?_, ?_⟩
  · show IsClosed ((q.ker.map U.subtype : Subgroup F) : Set F)
    rw [Subgroup.coe_map]
    refine (U.isClosed_of_isOpen hU).isClosedMap_subtype_val _ ?_
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage hq.1
  · intro ψ hψ hψU
    let φ : U ≃* U :=
      { toFun := fun u => ⟨ψ u, (hψU u).2 u.2⟩
        invFun := fun u => ⟨ψ.symm u, (hψU _).1 (by simp)⟩
        left_inv := fun u => by ext; simp
        right_inv := fun u => by ext; simp
        map_mul' := fun u v => by ext; simp }
    obtain ⟨κ, hκ, h⟩ := gr_up_aut q hq φ ((hψ.comp continuous_subtype_val).subtype_mk _)
    refine ⟨κ, hκ, fun u u' hu => ?_⟩
    have : u' = φ u := Subtype.ext hu
    rw [this, h]
  · intro U' F2 _ _ _ _ _ _ q' hUU' _ hq' f hf
    obtain ⟨u', hu', rfl⟩ := Subgroup.mem_map.1 hf
    refine Subgroup.mem_map.2 ⟨⟨u', hUU' u'.2⟩, ?_, rfl⟩
    rw [MonoidHom.mem_ker] at hu' ⊢
    refine (hq.2.2 _).2 fun V hV ho ⟨a, ha⟩ => ?_
    haveI := hV
    let ι : U' →* U := Subgroup.inclusion hUU'
    have hι : Continuous ι := continuous_subtype_val.subtype_mk _
    have hd : (V.comap ι).index ∣ l ^ a := by
      rw [Subgroup.index_comap, ← ha]; exact Subgroup.relIndex_dvd_index_of_normal V ι.range
    obtain ⟨c, hc⟩ := gr_pow_of_dvd (Fact.out : l.Prime) hd
    exact (hq'.2.2 u').1 hu' (V.comap ι) (hV.comap ι) (ho.preimage hι) ⟨c, hc⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
