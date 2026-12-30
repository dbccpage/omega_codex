import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.DerivativeNaturality.Main
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open scoped Matrix

theorem padicIntToComplexPadic_ite (c : Prop) [Decidable c] :
    padicIntToComplexPadic p (if c then (1 : ℤ_[p]) else 0) = if c then 1 else 0 := by
  split_ifs <;> simp

theorem ext_co_sum {X I1 I2 : Type} [Fintype I1] [Fintype I2] (e1 : I1 → ℂ_[p]) (e2 : I2 → ℂ_[p])
    (ν1 : X → I1 → ℤ_[p]) (ν2 : X → I2 → ℤ_[p]) :
    co p (Sum.elim e1 e2) (fun y => Sum.elim (ν1 y) (ν2 y)) = co p e1 ν1 + co p e2 ν2 := by
  funext y
  simp [co, Fintype.sum_sum_type]

theorem ext_add (hp : p ≠ 2) {X : Type} {a : padicInertiaSubgroup p → X → X} {I1 I2 : Type} [Fintype I1]
    [DecidableEq I1] [Fintype I2] [DecidableEq I2] {H1 H2 : Subgroup (padicInertiaSubgroup p)}
    {ν1 : X → I1 → ℤ_[p]} {ν2 : X → I2 → ℤ_[p]}
    {B1 : padicInertiaSubgroup p → Matrix I1 I1 ℤ_[p]} {B2 : padicInertiaSubgroup p → Matrix I2 I2 ℤ_[p]}
    {Θ1 : I1 → I1 → ℂ_[p]} {Θ2 : I2 → I2 → ℂ_[p]}
    (hD1 : Dat p a H1 ν1 B1) (hD2 : Dat p a H2 ν2 B2)
    (hΘ1 : isSenDerivMatrix p H1 (repMatrixComplexPadic p B1) Θ1) (hΘ2 : isSenDerivMatrix p H2 (repMatrixComplexPadic p B2) Θ2)
    (d1 : I1 → ℂ_[p]) (d2 : I2 → ℂ_[p]) :
    ∃ (B : padicInertiaSubgroup p → Matrix (I1 ⊕ I2) (I1 ⊕ I2) ℤ_[p]) (Θ : (I1 ⊕ I2) → (I1 ⊕ I2) → ℂ_[p]),
      Dat p a (H1 ⊓ H2) (fun y => Sum.elim (ν1 y) (ν2 y)) B ∧
      isSenDerivMatrix p (H1 ⊓ H2) (repMatrixComplexPadic p B) Θ ∧
      (fun i' => ∑ i, Sum.elim d1 d2 i * Θ i i') =
        Sum.elim (fun i' => ∑ i, d1 i * Θ1 i i') (fun i' => ∑ i, d2 i * Θ2 i i') := by
  have hO : IsOpen ((H1 ⊓ H2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hD1.1.inter hD2.1
  have hR : isContinuousPadicRep p (H1 ⊓ H2) fun σ => Matrix.fromBlocks (B1 σ) 0 0 (B2 σ) := by
    refine ⟨?_, ?_⟩
    · intro σ hσ τ hτ
      rw [Subgroup.mem_inf] at hσ hτ
      simp [Matrix.fromBlocks_multiply, hD1.2.1.1 σ hσ.1 τ hτ.1, hD2.2.1.1 σ hσ.2 τ hτ.2]
    · intro k
      filter_upwards [hD1.2.1.2 k, hD2.2.1.2 k] with σ h1 h2 hσ
      rw [Subgroup.mem_inf] at hσ
      rintro (i | i) (j | j)
      · simpa [Matrix.one_apply] using h1 hσ.1 i j
      · simp [Matrix.one_apply]
      · simp [Matrix.one_apply]
      · simpa [Matrix.one_apply] using h2 hσ.2 i j
  have hE : ∀ σ ∈ H1 ⊓ H2, ∀ (y : X) (i : I1 ⊕ I2),
      Sum.elim (ν1 (a σ y)) (ν2 (a σ y)) i =
        ∑ i', Matrix.fromBlocks (B1 σ) 0 0 (B2 σ) i i' * Sum.elim (ν1 y) (ν2 y) i' := by
    intro σ hσ y i
    rw [Subgroup.mem_inf] at hσ
    rcases i with i | i
    · simp [Fintype.sum_sum_type, hD1.2.2 σ hσ.1 y i]
    · simp [Fintype.sum_sum_type, hD2.2.2 σ hσ.2 y i]
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative p (I1 ⊕ I2) (H1 ⊓ H2) _ hp hO hR
  have n1 := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main (p := p) (I1 ⊕ I2) I1 (H1 ⊓ H2) (H1 ⊓ H2) H1 _ _ Θ Θ1
    (fun j i => if i = Sum.inl j then (1 : ℤ_[p]) else 0) hO le_rfl inf_le_left
    (by intro σ _ j i; rcases i with i | i <;> simp [repMatrixComplexPadic, padicIntToComplexPadic_ite, Fintype.sum_sum_type]) hΘ hΘ1
  have n2 := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main (p := p) (I1 ⊕ I2) I2 (H1 ⊓ H2) (H1 ⊓ H2) H2 _ _ Θ Θ2
    (fun j i => if i = Sum.inr j then (1 : ℤ_[p]) else 0) hO le_rfl inf_le_right
    (by intro σ _ j i; rcases i with i | i <;> simp [repMatrixComplexPadic, padicIntToComplexPadic_ite, Fintype.sum_sum_type]) hΘ hΘ2
  refine ⟨_, Θ, ⟨hO, hR, hE⟩, hΘ, ?_⟩
  funext i'
  rcases i' with i' | i'
  · have a1 : ∀ j, Θ (Sum.inl j) (Sum.inl i') = Θ1 j i' := fun j => by
      simpa [padicIntToComplexPadic_ite, Fintype.sum_sum_type] using n1 j (Sum.inl i')
    have a2 : ∀ j, Θ (Sum.inr j) (Sum.inl i') = 0 := fun j => by
      simpa [padicIntToComplexPadic_ite, Fintype.sum_sum_type] using n2 j (Sum.inl i')
    simp [Fintype.sum_sum_type, a1, a2]
  · have a1 : ∀ j, Θ (Sum.inl j) (Sum.inr i') = 0 := fun j => by
      simpa [padicIntToComplexPadic_ite, Fintype.sum_sum_type] using n1 j (Sum.inr i')
    have a2 : ∀ j, Θ (Sum.inr j) (Sum.inr i') = Θ2 j i' := fun j => by
      simpa [padicIntToComplexPadic_ite, Fintype.sum_sum_type] using n2 j (Sum.inr i')
    simp [Fintype.sum_sum_type, a1, a2]

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
