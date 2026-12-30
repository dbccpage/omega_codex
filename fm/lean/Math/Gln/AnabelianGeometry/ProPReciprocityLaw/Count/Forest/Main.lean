import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Algebraic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Transcendental
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Schur

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count
open Forest

theorem localMapsAreGlobal_of {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} (hp : p ≠ 2) :
    TateFacts → ProductsExist (ι : ℂ →+* ℂ_[p]) → AlgebraicPeriods ι → TranscendentalPeriods ι →
    IndependentOfPrime → DenseOfConstant → DenseOfLarge → EdgesAreIndependent → LinksGiveRelations →
    FiltrationsAreProper → ConjugatesAreLocal → LocalMapsAreGlobal ι := by
  intro hT hP hAP hTP hI hDC hDL hE hL hF hC r d hr
  obtain ⟨K, hK⟩ := exists_linksAreShorterThan ι hE hL hr (d + 1)
  refine ⟨2 * (K * (d + 1)) + d, fun a b A B W R τ S u hd hA hB hgA hgB hτ hS hcyc hw hR hu he => ?_⟩
  have hle := decomposition_le_numberGalois ι
  have hloc := IsLinked.of_isUnit hu he
  replace hB := isVarietyOver_empty hT hTP hI hDL hF hC hK hp hr le_rfl hd hA hB hgA hgB hτ hS hcyc hw hR hloc
  obtain ⟨g, Ω, ⟨P⟩, hΩ, hgΩ⟩ := hP a b A B hA hB hgA hgB
  have hleft := IsLinked.of_eventuallyEq (W.rep_push ι hT hp hA hΩ P.isHom_inl P.isHom_fst P.fst_mul_inl)
  have hright := IsLinked.of_eventuallyEq (R.rep_push ι hT hp hB hΩ P.isHom_inr P.isHom_snd P.snd_mul_inr)
  have huW := W.eventually_isUnit_rep ι hT hp hA
  have huR := R.eventually_isUnit_rep ι hT hp hB
  rw [fixing_algebraicOver_empty] at hleft hright huW huR
  have hglob := isLinked_numberGalois hT hAP hI hDC hF hK hp hr (by rw [mul_add_one]; omega) hΩ hgΩ hτ
    (hw.push _ _ _) (isLocallyDense_of_isLinked hτ.1 hR (hright.symm.mono hle))
    (((hright.mono hle).trans hloc).trans (hleft.symm.mono hle))
  exact ⟨hB, eventually_eq_smul hR.1 hle ((hright.symm.trans hglob).trans hleft) huR huW hu he⟩

end MainClauses.AnabelianReciprocity.ProP.Count
