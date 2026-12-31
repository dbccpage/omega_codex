import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.TwistedDifferences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem senOperator_twistedDifference_comm_atEveryPrime (hp2 : 2 ≤ p) (hA : SenOperatorDerivationOfFiniteFunctionsAtEveryPrime p) (hN : SenOperatorEquivarianceAtEveryPrime p) (T : Module.End ℂ_[p] (F → ℂ_[p]))
    (hT : IsSen p (ac p ρ) T) (T' : Module.End ℂ_[p] ((ℕ → F) × F × F → ℂ_[p])) (hT' : IsSen p (diagonalInertiaAction p ρ) T')
    (χ ψ : F → ℂ_[p]) (hχ : χ ∈ Fn p (ac p ρ)) (hψ : ψ ∈ Fn p (ac p ρ)) (hχ0 : T χ = 0) (hψ0 : T ψ = 0)
    (f : F → ℂ_[p]) (hf : f ∈ Fn p (ac p ρ)) (j : ℕ) :
    top_K p χ ψ f j ∈ Fn p (diagonalInertiaAction p ρ) ∧ T' (top_K p χ ψ f j) = top_K p χ ψ (T f) j := by
  obtain ⟨⟨A, hAe⟩, -, hL⟩ := hA hp2 _ _ T' hT'
  have hm : ∀ g, g ∈ A ↔ g ∈ Fn p (diagonalInertiaAction p ρ) := fun g => by rw [← hAe]; rfl
  have pb := fun (ι : (ℕ → F) × F × F → F) h => hN hp2 F _ _ _ T T' ι ⊤ isOpen_univ h hT hT'
  have pb2 := fun (ι : (ℕ → F) × F × F → (ℕ → F) × F × F) h => hN hp2 _ _ _ _ T' T' ι ⊤ isOpen_univ h hT' hT'
  induction j with
  | zero =>
    obtain ⟨a1, a2⟩ := pb (fun t => t.2.1 * t.2.2) (fun σ _ t => (top_ac_mul p ρ σ _ _).symm) f hf
    obtain ⟨b1, b2⟩ := pb (fun t => t.2.1) (fun σ _ t => rfl) f hf
    have e : ∀ g : F → ℂ_[p], top_K p χ ψ g 0 = (g ∘ fun t => t.2.1 * t.2.2) - (g ∘ fun t => t.2.1) :=
      fun g => rfl
    rw [e, e, map_sub, a2, b2]
    exact ⟨(hm _).1 (A.sub_mem ((hm _).2 a1) ((hm _).2 b1)), rfl⟩
  | succ j ih =>
    obtain ⟨a1, a2⟩ := pb (fun t => t.1 0) (fun σ _ t => rfl) χ hχ
    obtain ⟨b1, b2⟩ := pb (fun t => t.1 0) (fun σ _ t => rfl) ψ hψ
    obtain ⟨c1, c2⟩ := pb2 (fun t => (fun i => t.1 (i + 1), t.2.1 * t.1 0, t.2.2))
      (fun σ _ t => by simp only [diagonalInertiaAction, top_ac_mul]) _ ih.1
    obtain ⟨d1, d2⟩ := pb2 (fun t => (fun i => t.1 (i + 1), t.2.1, t.2.2)) (fun σ _ t => rfl) _ ih.1
    have e : ∀ g : F → ℂ_[p], top_K p χ ψ g (j + 1) =
        (χ ∘ fun t => t.1 0) * (top_K p χ ψ g j ∘ fun t => (fun i => t.1 (i + 1), t.2.1 * t.1 0, t.2.2)) -
        (ψ ∘ fun t => t.1 0) * (top_K p χ ψ g j ∘ fun t => (fun i => t.1 (i + 1), t.2.1, t.2.2)) :=
      fun g => rfl
    rw [e, e, map_sub, hL _ a1 _ c1, hL _ b1 _ d1, a2, b2, c2, d2, hχ0, hψ0, ih.2]
    refine ⟨(hm _).1 (A.sub_mem (A.mul_mem ((hm _).2 a1) ((hm _).2 c1))
      (A.mul_mem ((hm _).2 b1) ((hm _).2 d1))), ?_⟩
    funext t
    simp

end

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
