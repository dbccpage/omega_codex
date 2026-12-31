import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.RamifiedEmbeddingCount.TeichmullerDigitResidueDegree
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.RamifiedEmbeddingCount.EmbeddingCount
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem ramCount (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (m d : ℕ)
    (hm : 0 < m) (hd : 0 < d) (U K' : PadicCoeffField p) [FiniteDimensional ℚ_[p] K'] (hKU : B.𝒦 ≤ U) (hUK : U ≤ K')
    (hdegU : Module.finrank ℚ_[p] U = d * Module.finrank ℚ_[p] B.𝒦)
    (hdegK : Module.finrank ℚ_[p] K' = m * Module.finrank ℚ_[p] U)
    (hgen : U = B.𝒦 ⊔ IntermediateField.adjoin ℚ_[p] {ζ : Qp p | ζ ∈ K' ∧ ∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1})
    (hres : ArtinAllFields.EF.EveryFieldAutomorphy.resDeg K' = ArtinAllFields.EF.EveryFieldAutomorphy.resDeg B.𝒦 * d)
    (E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E'] (hEE : E ≤ E') (ϖ' : OE E') (hsplit : Splits K' E')
    (hunif : IsUnif E' (ϖ' : Qp p)) (hres' : ∀ a : OE E', ∃ b ∈ K', ‖b‖ ≤ 1 ∧ ‖(a : Qp p) - b‖ < 1) :
    let hK : B.𝒦 ≤ K' := hKU.trans hUK
    (∀ τ : SgK B.𝒦 E, Nat.card {σ' : SgK K' E' //
        σ'.comp (IntermediateField.inclusion hK) = (IntermediateField.inclusion hEE).comp τ} = m * d) ∧
    (∀ σ' : SgK K' E', Nat.card {σ'' : SgK K' E' //
        σ''.comp (IntermediateField.inclusion hK) = σ'.comp (IntermediateField.inclusion hK) ∧
        ∀ ζ : K', (∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1) → σ'' ζ = σ' ζ} = m) ∧
    ∀ ψ : SpecialFibreComponents E, Nat.card {ψ' : SpecialFibreComponents E' // ψ'.comp (inc hEE) = ψ} = d := by
  intro hK
  have hKE : B.𝒦 ≤ E := fun x hx => hE.split B.𝒦.val ⟨x, hx⟩
  have hKE' : K' ≤ E' := fun x hx => hsplit K'.val ⟨x, hx⟩
  refine ⟨fun τ => ?_, fun σ' => ?_, fun ψ => ?_⟩
  · exact ArtinAllFieldsProofs.RamifiedEmbeddingCount.count_over hK hsplit ((IntermediateField.inclusion hEE).comp τ) (m * d)
      (by rw [hdegK, hdegU]; ring)
  · have : FiniteDimensional ℚ_[p] U :=
      Module.Finite.of_injective (IntermediateField.inclusion hUK).toLinearMap
        (IntermediateField.inclusion hUK).toRingHom.injective
    rw [← ArtinAllFieldsProofs.RamifiedEmbeddingCount.count_over hUK hsplit (σ'.comp (IntermediateField.inclusion hUK)) m hdegK]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun σ'' => ArtinAllFieldsProofs.RamifiedEmbeddingCount.agree_U hKU hUK hgen σ'' σ')
  · obtain ⟨UE⟩ : Nonempty (ArtinSoluble.C.Rec.Unif p E) := inferInstance
    obtain ⟨UE'⟩ : Nonempty (ArtinSoluble.C.Rec.Unif p E') := inferInstance
    obtain ⟨UK⟩ : Nonempty (ArtinSoluble.C.Rec.Unif p B.𝒦) := inferInstance
    obtain ⟨UK'⟩ : Nonempty (ArtinSoluble.C.Rec.Unif p K') := inferInstance
    have h1 : UK.f = UE.f := ArtinAllFieldsProofs.RamifiedEmbeddingCount.f_eq_of_res hKE hE.res UK UE
    have h2 : UK'.f = UE'.f := ArtinAllFieldsProofs.RamifiedEmbeddingCount.f_eq_of_res hKE' hres' UK' UE'
    have h3 : UK'.f = UK.f * d := by
      rw [← ArtinAllFieldsProofs.RamifiedEmbeddingCount.resDeg_eq K' UK', ← ArtinAllFieldsProofs.RamifiedEmbeddingCount.resDeg_eq B.𝒦 UK]
      exact hres
    exact ArtinAllFieldsProofs.RamifiedEmbeddingCount.card_components_fibre hEE hE.unif hunif UE.f_pos (ArtinAllFieldsProofs.RamifiedEmbeddingCount.card_quot hE.unif UE)
      (by rw [ArtinAllFieldsProofs.RamifiedEmbeddingCount.card_quot hunif UE', ← h2, h3, h1]) ψ
end ArtinAllFieldsProofs.PotentialDiagonalisability
