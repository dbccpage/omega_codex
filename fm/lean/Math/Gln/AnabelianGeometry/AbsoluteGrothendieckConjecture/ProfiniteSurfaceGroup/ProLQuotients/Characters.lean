import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.DualBasis

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem isPGroup_multiplicative_zmod_prime (l : ℕ) [Fact l.Prime] : IsPGroup l (Multiplicative (ZMod l)) :=
  IsPGroup.of_card (n := 1) (by rw [gr_card_A, pow_one])

theorem card_locallyConstantZModChars_eq (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (U : Subgroup F) (hU : IsOpen (U : Set F)) {F1 : Type} [Group F1] [TopologicalSpace F1]
    [T2Space F1] (q : U →* F1) (hq : Up l U q) :
    Nat.card (locallyConstantZModChars l F1) = Nat.card (gr_H U (Multiplicative (ZMod l))) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have : Finite (Multiplicative (ZMod l)) := Finite.of_equiv _ Multiplicative.ofAdd
  refine Nat.card_congr (Equiv.ofBijective (fun χ => ⟨(χ : F1 →* Multiplicative (ZMod l)).comp q, by
      show IsLocallyConstant ((χ : F1 →* Multiplicative (ZMod l)) ∘ q)
      exact χ.2.comp_continuous hq.1⟩) ⟨fun χ χ' h => ?_, fun ψ => ?_⟩)
  · apply Subtype.ext
    apply MonoidHom.ext
    intro y
    obtain ⟨u, rfl⟩ := hq.2.1 y
    exact DFunLike.congr_fun (congrArg Subtype.val h) u
  · obtain ⟨t, ht, htq⟩ := gr_up_fac q hq (Multiplicative (ZMod l)) ψ.1 (isPGroup_multiplicative_zmod_prime l) ψ.2
    exact ⟨⟨t, ht⟩, Subtype.ext (MonoidHom.ext fun u => htq u)⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
