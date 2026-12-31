import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedBaseChange.EmbeddingList
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem diagEndUnrFields (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (m : ℕ) (hm : 0 < m) :
    ∃ (B₁ : Base p) (E₁ : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E₁) (hEE : E ≤ E₁) (ϖ₁ : OE E₁)
      (hE₁ : IsSplittingCoefficientField B₁ E₁ ϖ₁) (hK : B.𝒦 ≤ B₁.𝒦) (d : ℕ) (b : SgK B.𝒦 E × Fin d ≃ SgK B₁.𝒦 E₁),
      B₁.M = B.M ∧ B₁.π = B.π ∧ B₁.x = B.x ∧ 2 ≤ d ∧
      ordCompl[p] m ∣ p ^ ArtinAllFields.EF.EveryFieldAutomorphy.resDeg B₁.𝒦 - 1 ∧ (∀ ψ₁ : SpecialFibreComponents E₁, frobeniusInvComponent ψ₁ ≠ ψ₁) ∧
      (∀ τ c, (b (τ, c)).comp (IntermediateField.inclusion hK) = (IntermediateField.inclusion hEE).comp τ) ∧
      ∀ τ (c c' : Fin d), c ≠ c' → ∃ ζ : B₁.𝒦, (∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1) ∧
        b (τ, c) ζ ≠ b (τ, c') ζ := by
  classical
  obtain ⟨N, hN0, hpN, hmN, hNp, hnot⟩ := ArtinAllFieldsProofs.RootOfUnityAdjunction.exN B.𝒦 m hm
  have : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) N
  have hζN : ζ ^ N = 1 := hζ.pow_eq_one
  set 𝒦₁ : PadicCoeffField p := ArtinAllFieldsProofs.RootOfUnityAdjunction.adj B.𝒦 ζ with h𝒦₁
  set E₁ : PadicCoeffField p := ArtinAllFieldsProofs.RootOfUnityAdjunction.adj E ζ with hE₁def
  have hK : B.𝒦 ≤ 𝒦₁ := ArtinAllFieldsProofs.RootOfUnityAdjunction.le_adj _ _
  have hEE : E ≤ E₁ := ArtinAllFieldsProofs.RootOfUnityAdjunction.le_adj _ _
  have hζK : ζ ∈ 𝒦₁ := ArtinAllFieldsProofs.RootOfUnityAdjunction.self_mem_adj _ _
  have hζE : ζ ∈ E₁ := ArtinAllFieldsProofs.RootOfUnityAdjunction.self_mem_adj _ _
  have hζM : ζ ∈ B.M := B.rootOfUnity_mem₂ N hN0 hpN ζ hζN
  have fdE1 : FiniteDimensional ℚ_[p] E₁ := by
    have := hE.fd
    exact ArtinAllFieldsProofs.RootOfUnityAdjunction.fd_adj E hN0 hζN
  have hplain : ArtinAllFields.EF.EveryFieldAutomorphy.Plain 𝒦₁ := ArtinAllFieldsProofs.RootOfUnityAdjunction.plain_adj B.plain hN0 hpN hζN
  have hunif : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsUnifL 𝒦₁ B.π := ArtinAllFieldsProofs.RootOfUnityAdjunction.isUnifL_adj B.unif hN0 hpN hζN
  have h5 : ArtinAllFieldsProofs.AuxiliaryFieldChoice.CompatibleRootsHypotheses 𝒦₁ B.π B.x :=
    ⟨Or.inr hunif, B.h5.untilt, ArtinAllFieldsProofs.RootOfUnityAdjunction.plainAt_adjoin_rootOfUnity B.h5.plain hN0 hpN hζN⟩
  have hM : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsPlainTowerUnion 𝒦₁ B.π B.x B.M := by
    refine ⟨ArtinAllFieldsProofs.RootOfUnityAdjunction.adj_le B.hM.le hζM, B.hM.plain, fun y hy => ?_, B.hM.fix, B.hM.roots⟩
    obtain ⟨K', hT, hP, hle, hy'⟩ := B.hM.towers y hy
    exact ⟨ArtinAllFieldsProofs.RootOfUnityAdjunction.adj K' ζ, ArtinAllFieldsProofs.RootOfUnityAdjunction.tower_adjoin hT ζ,
      ArtinAllFieldsProofs.RootOfUnityAdjunction.plain_adj hP hN0 hpN hζN, ArtinAllFieldsProofs.RootOfUnityAdjunction.adj_le hle hζM,
      ArtinAllFieldsProofs.RootOfUnityAdjunction.le_adj K' ζ hy'⟩
  let B₁ : Base p := ⟨𝒦₁, B.M, B.π, B.x, hplain, hunif, h5, hM, B.hD, B.rootOfUnity_mem₂⟩
  let ϖ₁ : OE E₁ := ⟨ϖ, hEE ϖ.2.1, ϖ.2.2⟩
  have hE₁ : IsSplittingCoefficientField B₁ E₁ ϖ₁ := by
    refine ⟨fdE1, ?_, ArtinAllFieldsProofs.RootOfUnityAdjunction.isUnif_adj hE.unif hN0 hpN hζN,
      ArtinAllFieldsProofs.RootOfUnityAdjunction.res_adj B.𝒦 E hE.res hN0 hpN hζN⟩
    exact fun s y => ArtinAllFieldsProofs.RootOfUnityAdjunction.map_mem_adj B.𝒦 E hζ hN0 hpN s
      (fun a => hE.split (s.comp (IntermediateField.inclusion hK)) a) y
  have hd2 : 2 ≤ (minpoly B.𝒦 ζ).natDegree := by
    have hint : IsIntegral B.𝒦 ζ :=
      ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN0.ne', by simp [hζN]⟩
    have h0 := minpoly.natDegree_pos hint
    by_contra hlt
    have h1 : (minpoly B.𝒦 ζ).natDegree = 1 := by omega
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h1
    exact hnot ζ hζ (ha ▸ a.2)
  obtain ⟨b, hb1, hb2⟩ : ∃ b : SgK B.𝒦 E × Fin (minpoly B.𝒦 ζ).natDegree ≃ SgK B₁.𝒦 E₁,
      (∀ τ c, (b (τ, c)).comp (IntermediateField.inclusion hK) = (IntermediateField.inclusion hEE).comp τ) ∧
      (∀ τ (c c' : Fin (minpoly B.𝒦 ζ).natDegree), c ≠ c' → b (τ, c) ⟨ζ, hζK⟩ ≠ b (τ, c') ⟨ζ, hζK⟩) :=
    ArtinAllFieldsProofs.RootOfUnityAdjunction.exists_b B.𝒦 E hζ hN0 hpN hE.split
  refine ⟨B₁, E₁, fdE1, hEE, ϖ₁, hE₁, hK, (minpoly B.𝒦 ζ).natDegree, b, rfl, rfl, rfl, hd2, ?_, ?_, hb1, ?_⟩
  · exact hmN.trans (ArtinAllFieldsProofs.RootOfUnityAdjunction.dvd_resDeg 𝒦₁ hζ hN0 hpN hζK)
  · exact fun ψ => ArtinAllFieldsProofs.RootOfUnityAdjunction.prevComponent_ne_self_of_isPrimitiveRoot E₁ hζ hN0 hpN hNp hζE ψ
  · intro τ c c' hcc
    exact ⟨⟨ζ, hζK⟩, ⟨N, hN0, hpN, Subtype.ext hζN⟩, hb2 τ c c' hcc⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability
