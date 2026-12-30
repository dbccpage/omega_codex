import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndUnramified.Pullback
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem diagEndUnrPull {B B₁ : Base p} {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁]
    (X : DistinguishedElementData B.𝒦 E) (X₁ : DistinguishedElementData B₁.𝒦 E₁) (hEE : E ≤ E₁) (hK : B.𝒦 ≤ B₁.𝒦) {d : ℕ}
    (b : SgK B.𝒦 E × Fin d ≃ SgK B₁.𝒦 E₁) (hS : SplittingBaseChangeData X X₁ hEE hK b) (hx : B₁.x = B.x) (hd : 2 ≤ d)
    (hdiff : ∀ τ (c c' : Fin d), c ≠ c' → X₁.j (b (τ, c)) ≠ X₁.j (b (τ, c'))) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) :
      ((∀ ψ : SpecialFibreComponents E, StrictAnti fun l : Fin n =>
          ∑ τ ∈ Finset.univ.filter (fun τ => X.j τ = ψ), lamOfK n st τ l) →
        ∀ ψ₁ : SpecialFibreComponents E₁, StrictAnti fun l : Fin n =>
          ∑ τ ∈ Finset.univ.filter (fun τ => X₁.j τ = ψ₁), lamOfK n (stSub b st) τ l) ∧
      ((∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ) → ∀ (k : ℕ) (w w' : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)),
        Relation.ReflTransGen (PhiModuleTheory.P.Step p frobeniusInvComponent ((k : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) fun _ _ => 1))
          ((k : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w) ((k : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w') →
        Relation.ReflTransGen
          (PhiModuleTheory.P.Step p frobeniusInvComponent ((k : ℤ) • PhiModuleTheory.P.A1.cs (X₁.sf n (stSub b st)) (activeSteps X₁ (stSub b st)) fun _ _ => 1))
          ((k : ℤ) • PhiModuleTheory.P.A1.cs (X₁.sf n (stSub b st)) (activeSteps X₁ (stSub b st)) (wSub hEE w))
          ((k : ℤ) • PhiModuleTheory.P.A1.cs (X₁.sf n (stSub b st)) (activeSteps X₁ (stSub b st)) (wSub hEE w'))) := by
  have hprod : ∀ τ, Associated (tensorAinfInclusion hEE (X.ξ τ)) (∏ c, X₁.ξ (b (τ, c))) := fun τ => by
    obtain ⟨v, -, -, e⟩ := hS.prod τ
    exact ⟨v⁻¹, by rw [e, mul_right_comm, Units.mul_inv, one_mul]⟩
  have hcount := ArtinAllFieldsProofs.UnramifiedDiagonalPullback.count_one hEE X X₁ b hdiff hprod
  refine ⟨fun hreg ψ₁ => ?_, fun hf k w w' hch => ?_⟩
  · have e : (fun l : Fin n => ∑ τ ∈ Finset.univ.filter (fun τ => X₁.j τ = ψ₁), lamOfK n (stSub b st) τ l) =
        fun l => ∑ τ ∈ Finset.univ.filter (fun τ => X.j τ = ψ₁.comp (inc hEE)), lamOfK n st τ l :=
      funext fun l => ArtinAllFieldsProofs.UnramifiedDiagonalPullback.sum_sub b st n X.j X₁.j (fun ψ₁ => ψ₁.comp (inc hEE)) hcount ψ₁ l
    rw [e]
    exact hreg _
  · have hcs : ∀ v : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n),
        PhiModuleTheory.P.A1.cs (X₁.sf n (stSub b st)) (activeSteps X₁ (stSub b st)) (wSub hEE v) =
          fun ψ₁ => PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) v (ψ₁.comp (inc hEE)) :=
      fun v => funext (ArtinAllFieldsProofs.UnramifiedDiagonalPullback.cs_sub hEE X X₁ b st v hcount)
    have hcs1 : PhiModuleTheory.P.A1.cs (X₁.sf n (stSub b st)) (activeSteps X₁ (stSub b st)) (fun _ _ => 1) =
        fun ψ₁ => PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) (fun _ _ => 1) (ψ₁.comp (inc hEE)) := hcs fun _ _ => 1
    rw [hcs w, hcs w', hcs1]
    have : Finite (SpecialFibreComponents E₁) := PadicHodge.O.J_fin
    exact ArtinAllFieldsProofs.UnramifiedDiagonalPullback.chain_lift p frobeniusInvComponent frobeniusInvComponent (fun ψ₁ : SpecialFibreComponents E₁ => ψ₁.comp (inc hEE))
      (ArtinAllFieldsProofs.UnramifiedDiagonalPullback.prevComponent_restrict hEE) frobeniusInvComponent_surjective ArtinAllFieldsProofs.UnramifiedDiagonalPullback.injective_prevComponent ArtinAllFieldsProofs.UnramifiedDiagonalPullback.injective_prevComponent hf hch
end ArtinAllFieldsProofs.PotentialDiagonalisability
