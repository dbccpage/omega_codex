import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Characters

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem gr_rank (hW : ∀ (l : ℕ) [Fact l.Prime], PuncturedLineInertia.FreenessStatement l) : Rank_Cut := by
  intro l _ F _ _ _ _ _ _ r e U F1 _ _ _ _ _ _ q he hU hq
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have hcU := gr_count l U e he hU
  have hcF : Nat.card (locallyConstantZModChars l F1) = l ^ (U.index * r + 1) := by rw [card_locallyConstantZModChars_eq l U hU q hq, hcU]
  obtain ⟨x, χ, hx, hgen⟩ := gr_basis (U.index * r + 1) hcF
  have hP : PuncturedLineInertia.Proj l F1 := by
    intro P Q _ _ π hC t ht
    have := hC.1
    have : Finite Q := Finite.of_surjective π hC.2.2.1
    obtain ⟨s0, hs0l, hs0⟩ := gr_proj U e he hU P Q π hC.2.2.1 (t.comp q) (by
      show IsLocallyConstant (t ∘ q); exact ht.comp_continuous hq.1)
    obtain ⟨s, hsl, hs⟩ := gr_up_fac q hq P s0 hC.2.1 hs0l
    refine ⟨s, hsl, fun y => ?_⟩
    obtain ⟨u, rfl⟩ := hq.2.1 y
    rw [hs, hs0]; rfl
  have hG : PuncturedLineInertia.Gens l x := fun ψ hψ h => congrArg Subtype.val (hgen ⟨ψ, hψ⟩ h)
  exact ⟨⟨_, hW l F1 _ x hP hG (fun i => ⟨χ i, (χ i).2, hx i⟩)⟩, hcU⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
