import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.GroundFieldConstruction
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L NumberField
variable {p : ℕ} [Fact p.Prime] 

theorem exists_iota (B : ArtinSoluble.L.Base p) : ∃ ι : PadicAlgCl p ≃+* ℂ, ∀ a, B.ι (ι a) = a := GroundFieldCharacters.iota B

theorem exists_ground (M : DworkFamily.St.Fld) [NumberField M] (hM : Normal ℚ M) : ∃ p₀, ∀ p ≥ p₀, ∀ [Fact (Nat.Prime p)] (Z : Finset ℕ), p ∉ Z →
    ∃ (C : Const p) (k k' : DworkFamily.St.Fld) (_ : NumberField k) (_ : IsCMField k) (_ : NumberField k'), IsGround C k ∧ Suits p M k k' ∧
      k ≤ k' ∧ IsAbelianGalois ℚ k' ∧ ∀ l ∈ Z, l.Prime → ∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → (l : AlgebraicIntegers₃) ∈ P →
        ∀ g ∈ DworkFamily.St.DecompositionGroupAt P, (∀ ζ : Qb, ζ ^ p = 1 → g ζ = ζ) → g ∈ k'.fixingSubgroup := GroundFieldCharacters.ground M hM

end ArtinAllFields.EF.EveryFieldAutomorphy
