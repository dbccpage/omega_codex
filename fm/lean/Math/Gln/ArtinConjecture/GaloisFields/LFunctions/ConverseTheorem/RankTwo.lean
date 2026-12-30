import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ConverseTheorem
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTheorem.Main
set_option autoImplicit false
open NumberField

theorem ArtinGalois.ConverseTheoremRankAtLeastTwo.converseRankGeTwoReduction_holds : ArtinGalois.ConverseTheoremRankAtLeastTwo.ConverseRankGeTwoReduction := by
  unfold ArtinGalois.ConverseTheoremRankAtLeastTwo.ConverseRankGeTwoReduction
  intro hAO hNK hBk L2 loc lent brops main ops
  unfold ArtinGalois.ConverseTheoremRankAtLeastTwo.ConverseTheoremRankGeTwo
  intro a ε r hL F _ _ n S hn hS
  exact ArtinGaloisProofs.ConverseTheoremSupercuspidal.converse_theorem_rank_ge_two hAO hNK hBk L2 loc lent brops main ops hL hn S hS
