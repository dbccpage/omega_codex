module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Construction
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.CodimensionTwo
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.RegularPair
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem exists_thetaCone_of_levelGood (hN : Ring.GradedNormalisation) (hN2 : Ring.NormalCodimTwoRegular)
    (hB : Ring.CodimTwoOfBoundary) (hRP : Ring.RegularPairModP) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : LevelGood g c M) (hF : ∀ g' ≤ g, ModularFactsAt g' M) : ∃ T : ThetaCone g M, T.Complements := by
  obtain ⟨hfin, htr, hgr, -, hrat⟩ := hF g le_rfl
  have hrad := transversalRadical_of_levelGood hL hF
  obtain ⟨P⟩ := exists_thetaPresentation hN hfin hgr
  obtain ⟨σ₀, n₂, hσ₀, hn₂, h₀, h₂', hreg⟩ :=
    P.exists_regular_pair hN2 hrad (ThetaPresentation.two_le_height_of_levelGood hB hg hL hF P)
  exact P.exists_thetaCone hRP hL.pos hL.four_dvd hfin htr hrat hrad σ₀ n₂ hσ₀ hn₂ h₀ h₂' hreg

theorem nonempty_thetaCone_of_levelGood (hN : Ring.GradedNormalisation) (hN2 : Ring.NormalCodimTwoRegular)
    (hB : Ring.CodimTwoOfBoundary) (hRP : Ring.RegularPairModP) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : LevelGood g c M) (hF : ∀ g' ≤ g, ModularFactsAt g' M) : Nonempty (ThetaCone g M) :=
  let ⟨T, _⟩ := exists_thetaCone_of_levelGood hN hN2 hB hRP hg hL hF
  ⟨T⟩

theorem thetaConeExists_of (hN : Ring.GradedNormalisation) (hN2 : Ring.NormalCodimTwoRegular)
    (hB : Ring.CodimTwoOfBoundary) (hRP : Ring.RegularPairModP) (hr : ExactReduction) (hf : ModularFacts) :
    ThetaConeExists := by
  intro g hg
  obtain ⟨c, M₁, hL⟩ := exists_levelGood hr g
  choose M₂ hM₂ using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup M₂), fun M hM hle h4 => ?_⟩
  refine nonempty_thetaCone_of_levelGood hN hN2 hB hRP hg (hL M (le_trans (le_max_left _ _) hle) hM h4)
    fun g' hg' => hM₂ g' M hM ?_ h4
  exact le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))) (le_trans (le_max_right _ _) hle)

end AbcNumberFields.ThetaHeights
