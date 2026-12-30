import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndRamified.ChainPullback
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.StepBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.RamifiedFields
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndRamified.FibreCount
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem diagEndRam (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (m : ℕ) (hm : 0 < m)
    (hμ : ordCompl[p] m ∣ p ^ ArtinAllFields.EF.EveryFieldAutomorphy.resDeg B.𝒦 - 1) (hf : ∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ) :
    ∃ (d : ℕ) (B' : Base p) (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (hEE : E ≤ E') (ϖ' : OE E')
      (hE' : IsSplittingCoefficientField B' E' ϖ') (X' : DistinguishedElementData B'.𝒦 E') (hK : B.𝒦 ≤ B'.𝒦) (b : SgK B.𝒦 E × Fin (m * d) ≃ SgK B'.𝒦 E'),
      0 < d ∧ SplittingBaseChangeData X X' hEE hK b ∧ B'.x ^ m = B.x ∧
      Function.Surjective (fun ψ : SpecialFibreComponents E' => ψ.comp (inc hEE)) ∧
      (∀ ψ' : SpecialFibreComponents E', frobeniusInvComponent ψ' ≠ ψ') ∧
      ∀ w w' : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n),
        Relation.ReflTransGen (PhiModuleTheory.P.Step p frobeniusInvComponent ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) fun _ _ => 1))
          ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w) ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w') →
        Relation.ReflTransGen
          (PhiModuleTheory.P.Step p frobeniusInvComponent (PhiModuleTheory.P.A1.cs (X'.sf n (stSub b st)) (activeSteps X' (stSub b st)) fun _ _ => 1))
          (PhiModuleTheory.P.A1.cs (X'.sf n (stSub b st)) (activeSteps X' (stSub b st)) (wSub hEE w))
          (PhiModuleTheory.P.A1.cs (X'.sf n (stSub b st)) (activeSteps X' (stSub b st)) (wSub hEE w')) := by
  classical
  obtain ⟨d, B', E', hfd, hEE, ϖ', hE', hK, b, hd, hM, hx, hemb, hcnt⟩ :
      ∃ (d : ℕ) (B' : Base p) (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (hEE : E ≤ E') (ϖ' : OE E')
        (_ : IsSplittingCoefficientField B' E' ϖ') (hK : B.𝒦 ≤ B'.𝒦) (b : SgK B.𝒦 E × Fin (m * d) ≃ SgK B'.𝒦 E'),
        0 < d ∧ B'.M = B.M ∧ B'.x ^ m = B.x ∧
        (∀ τ c, (b (τ, c)).comp (IntermediateField.inclusion hK) = (IntermediateField.inclusion hEE).comp τ) ∧
        ∀ X' : DistinguishedElementData B'.𝒦 E', SplittingBaseChangeData X X' hEE hK b →
          (∀ τ₁ τ₁' : SgK B'.𝒦 E', X'.j τ₁ = X'.j τ₁' ↔
            ∀ ζ : B'.𝒦, (∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1) → τ₁ ζ = τ₁' ζ) →
          ∀ (τ : SgK B.𝒦 E) (ψ' : SpecialFibreComponents E'), ψ'.comp (inc hEE) = X.j τ →
            (Finset.univ.filter fun c : Fin (m * d) => ψ' = X'.j (b (τ, c))).card = m := by
    obtain ⟨d, B', E', hfd, hEE, ϖ', hE', hK, b, hd, hM, hx, hemb, hcls, exists_place_above₆⟩ :=
      diagEndRamFields B ϖ hE m hm hμ
    refine ⟨d, B', E', hfd, hEE, ϖ', hE', hK, b, hd, hM, hx, hemb, ?_⟩
    intro X' hS hj τ ψ' hψ'
    have hcount := ArtinAllFieldsProofs.RamifiedFibreCount.count_fib hm hd (fun c => X'.j (b (τ, c)))
      (fun ψ : SpecialFibreComponents E' => ψ.comp (inc hEE) = X.j τ) (fun c => hS.j τ c)
      (fun c => by
        have h := hcls τ c
        simp only [← hj] at h
        convert h using 2)
      (exists_place_above₆ (X.j τ)) ψ' hψ'
    convert hcount using 2
  have := hfd
  obtain ⟨X', hS, hj⟩ := stepKSub ϖ hE ϖ' hE' X hX hEE hK hM m hm hx b hemb
  have hc : ∀ (τ : SgK B.𝒦 E) (ψ' : SpecialFibreComponents E'),
      (Finset.univ.filter fun c : Fin (m * d) => ψ' = X'.j (b (τ, c))).card =
        if ψ'.comp (inc hEE) = X.j τ then m else 0 := by
    intro τ ψ'
    split_ifs with h
    · exact hcnt X' hS hj τ ψ' h
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ hψ
      exact h (by rw [hψ]; exact hS.j τ c)
  exact ⟨d, B', E', hfd, hEE, ϖ', hE', X', hK, b, hd, hS, hx, hS.onto, ArtinAllFieldsProofs.RamifiedFibreCount.noFix hEE hf,
    fun w w' h => ArtinAllFieldsProofs.RamifiedFibreCount.ram_pull X X' hEE b st m hc hf w w' h⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability
