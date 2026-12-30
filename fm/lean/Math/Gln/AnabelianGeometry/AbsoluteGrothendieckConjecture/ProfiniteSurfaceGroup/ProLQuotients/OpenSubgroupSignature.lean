import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.MarkedCharacterCount

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem gr_num (p : ℕ) [Fact p.Prime] : Num_Cut p := by
  intro F _ _ _ _ _ _ g n α β x U F1 _ _ _ _ _ _ q g1 n1 α1 β1 y hn hgn hx hU hq hM
  obtain ⟨e, he⟩ := gr_fr F g n α β x hn hx
  obtain ⟨r, hr⟩ : ∃ r, 2 * g + n - 1 = r + 1 := ⟨2 * g + n - 2, by omega⟩
  have key : ∀ (m : ℕ) (e : Fin m → F), FreeAll e → m = r + 1 →
      Nat.card (gr_H U (Multiplicative (ZMod p))) = p ^ (U.index * r + 1) := by
    rintro m e he rfl; exact gr_count p U e he hU
  have h2 := card_locallyConstantZModChars_eq p U hU q hq
  rw [gr_mark_count p α1 β1 y hM, key _ e he hr] at h2
  have h4 := Nat.pow_right_injective (Fact.out : p.Prime).two_le h2
  have h5 : 2 * g + n - 2 = r := by omega
  have h6 := hM.1
  rw [h5]
  generalize U.index * r = k at h4 ⊢
  omega

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
