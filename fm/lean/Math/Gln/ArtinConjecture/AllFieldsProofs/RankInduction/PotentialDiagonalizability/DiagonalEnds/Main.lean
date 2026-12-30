import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.UnramifiedStep
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.RamifiedBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.BaseChangeInvariance
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SameClass
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem diagEnd (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (hP' : X.ExactPositionPoint st h')
    (w w' : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (hd : (X.sf n st).IsDiagonalChain w (X.red st h))
    (hd' : (X.sf n st).IsDiagonalChain w' (X.red st h'))
    (hreg : ∀ ψ : SpecialFibreComponents E, StrictAnti fun l : Fin n => ∑ τ ∈ Finset.univ.filter (fun τ => X.j τ = ψ), lamOfK n st τ l) (hu : X.IsUnbrokenTuple st (X.red st h)) (hu' : X.IsUnbrokenTuple st (X.red st h'))
    (ρ ρ' : LRep p n) : IsAttachedToBreuilKisinPoint B.M ϖ X st h ρ → IsAttachedToBreuilKisinPoint B.M ϖ X st h' ρ' → ConnectsWithin B.M ρ ρ' := by
  intro hA hA'
  obtain ⟨B₁, E₁, _, hE1, ϖ₁, hE₁, X₁, hK1, d₁, b₁, hS1, -, hx1, -, -, hf1, hreg1, -⟩ :=
    diagEndUnr (n := n) B ϖ hE X hX st 1 one_pos
  obtain ⟨t, ht, htd, htu, htA⟩ :=
    diagEndLift ϖ hE ϖ₁ hE₁ X hX X₁ hE1 hK1 b₁ hS1 1 one_pos (by rw [pow_one, hx1]) st h w ρ hP hd hA
  obtain ⟨t', ht', htd', htu', htA'⟩ :=
    diagEndLift ϖ hE ϖ₁ hE₁ X hX X₁ hE1 hK1 b₁ hS1 1 one_pos (by rw [pow_one, hx1]) st h' w' ρ' hP' hd' hA'
  obtain ⟨m, hm, hs⟩ := diagEndPol X₁ (stSub b₁ st) _ _ (wSub hE1 w) (wSub hE1 w') htd htd' hf1 (hreg1 hreg)
    (htu hu) (htu' hu')
  obtain ⟨B₂, E₂, _, hE2, ϖ₂, hE₂, X₂, hK2, d₂, b₂, hS2, -, hx2, -, hμ, hf2, -, hs2⟩ :=
    diagEndUnr (n := n) B₁ ϖ₁ hE₁ X₁ hS1.u (stSub b₁ st) m hm
  obtain ⟨s, hsP, hsd, -, hsA⟩ :=
    diagEndLift ϖ₁ hE₁ ϖ₂ hE₂ X₁ hS1.u X₂ hE2 hK2 b₂ hS2 1 one_pos (by rw [pow_one, hx2]) _ t _ ρ ht htd htA
  obtain ⟨s', hsP', hsd', -, hsA'⟩ :=
    diagEndLift ϖ₁ hE₁ ϖ₂ hE₂ X₁ hS1.u X₂ hE2 hK2 b₂ hS2 1 one_pos (by rw [pow_one, hx2]) _ t' _ ρ' ht' htd' htA'
  obtain ⟨d₃, B₃, E₃, _, hE3, ϖ₃, hE₃, X₃, hK3, b₃, -, hS3, hx3, -, hf3, hs3⟩ :=
    diagEndRam (n := n) B₂ ϖ₂ hE₂ X₂ hS2.u (stSub b₂ (stSub b₁ st)) m hm hμ hf2
  obtain ⟨r, hrP, hrd, -, hrA⟩ :=
    diagEndLift ϖ₂ hE₂ ϖ₃ hE₃ X₂ hS2.u X₃ hE3 hK3 b₃ hS3 m hm hx3 _ s _ ρ hsP hsd hsA
  obtain ⟨r', hrP', hrd', -, hrA'⟩ :=
    diagEndLift ϖ₂ hE₂ ϖ₃ hE₃ X₂ hS2.u X₃ hE3 hK3 b₃ hS3 m hm hx3 _ s' _ ρ' hsP' hsd' hsA'
  have key := diagEndSame B₃ ϖ₃ hE₃ X₃ hS3.u _ r r' hrP hrP' _ _ hrd hrd' hf3 (hs3 _ _ (hs2 hf1 m _ _ hs)) ρ ρ' hrA hrA'
  rwa [hS3.M, hS2.M, hS1.M] at key
end ArtinAllFieldsProofs.PotentialDiagonalisability
