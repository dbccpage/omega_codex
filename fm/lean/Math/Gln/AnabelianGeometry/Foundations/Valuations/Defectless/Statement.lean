import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.OrdersOnModels
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

def IsIntegralPointOfModel (M : GaussModel b F) (Q : HPlace Ω F) : Prop := ∃ c₀ : Ω, ‖b.j c₀‖ ≤ 1 ∧ Val Q M.t c₀

def MemPoleMultipleSpace (M : GaussModel b F) (m : ℕ) (f : F) : Prop :=
  (∀ Q : HPlace Ω F, M.t ∈ Q.1 → f ∈ Q.1) ∧ ∀ Q : HPlace Ω F, M.t ∉ Q.1 → f / M.t ^ m ∈ Q.1

def IsOrthonormalInPoleSpace (M : GaussModel b F) (m r : ℕ) (lam : Fin r → F) : Prop :=
  (∀ k, MemPoleMultipleSpace M m (lam k)) ∧ (∀ k i, lam k ∈ M.V i) ∧
  ∀ c : Fin r → Ω, (∀ k, ‖b.j (c k)‖ ≤ 1) → (∃ k, ‖b.j (c k)‖ = 1) →
    ∃ i, (M.V i).valuation (∑ k, algebraMap Ω F (c k) * lam k) = 1

end

def SupremumAttainedOneVariable : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (f : F), IsIntegral (Algebra.adjoin Ω {M.t}) f →
  (∀ Q, IsIntegralPointOfModel M Q → ∃ c, Val Q f c) ∧ ∃ (Q : HPlace Ω F) (c : Ω), IsIntegralPointOfModel M Q ∧ Val Q f c ∧
    (∀ Q' c', IsIntegralPointOfModel M Q' → Val Q' f c' → ‖b.j c'‖ ≤ ‖b.j c‖) ∧
    (∀ i, ∀ k < (minpoly Ω⟮M.t⟯ f).natDegree, (M.V i).valuation ((minpoly Ω⟮M.t⟯ f).coeff k : F) ≤
      (M.V i).valuation (algebraMap Ω F c) ^ ((minpoly Ω⟮M.t⟯ f).natDegree - k)) ∧
    ∃ k < (minpoly Ω⟮M.t⟯ f).natDegree, ∀ i, (M.V i).valuation ((minpoly Ω⟮M.t⟯ f).coeff k : F) =
      (M.V i).valuation (algebraMap Ω F c) ^ ((minpoly Ω⟮M.t⟯ f).natDegree - k)

def SupremumAttainedSeveralVariables : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (r : ℕ) (K : Type) [Fintype K] (g : K → Fin r → F),
  (∀ k j, IsIntegral (Algebra.adjoin Ω {M.t}) (g k j)) →
  ∃ (Q : Fin r → HPlace Ω F) (c : K → Fin r → Ω), (∀ j, IsIntegralPointOfModel M (Q j)) ∧ (∀ k j, Val (Q j) (g k j) (c k j)) ∧
    ∀ (Q' : Fin r → HPlace Ω F) (c' : K → Fin r → Ω), (∀ j, IsIntegralPointOfModel M (Q' j)) → (∀ k j, Val (Q' j) (g k j) (c' k j)) →
      ‖b.j (∑ k, ∏ j, c' k j)‖ ≤ ‖b.j (∑ k, ∏ j, c k j)‖

def BoundedIffMemGaussRings : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (f : F), IsIntegral (Algebra.adjoin Ω {M.t}) f →
  ((∀ Q c, IsIntegralPointOfModel M Q → Val Q f c → ‖b.j c‖ ≤ 1) → ∀ i, f ∈ M.V i) ∧
  ((∀ i, (M.V i).valuation f < 1) → ∀ Q c, IsIntegralPointOfModel M Q → Val Q f c → ‖b.j c‖ < 1)

def PoleSpaceHasOrthonormalBasis : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (m : ℕ),
  ∃ lam : Fin (Module.finrank Ω (Submodule.span Ω {f : F | MemPoleMultipleSpace M m f})) → F, IsOrthonormalInPoleSpace M m _ lam

def PoleSpaceResidueDimensionBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∃ g : ℕ, ∀ (m : ℕ)
  (lam : Fin (Module.finrank Ω (Submodule.span Ω {f : F | MemPoleMultipleSpace M m f})) → F), IsOrthonormalInPoleSpace M m _ lam →
    ((m * Module.finrank Ω⟮M.t⟯ F + 1 : ℕ) : ℤ) ≤
      g + m * ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) + Module.finrank Ω⟮M.t⟯ F

def ResidueDegreeSumInequality : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) ≤ Module.finrank Ω⟮M.t⟯ F

theorem noDefect_of_orthonormalBasis_of_dimensionBound (hc : PoleSpaceHasOrthonormalBasis) (hd : PoleSpaceResidueDimensionBound) (he : ResidueDegreeSumInequality) : NoDefect₂ := by
  intro l _ Ω κ F _ _ _ _ b M
  obtain ⟨g, hg⟩ := hd l Ω κ F b M
  have hS := he l Ω κ F b M
  set n := Module.finrank Ω⟮M.t⟯ F
  set S := ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i)
  by_contra hne
  have hlt : S + 1 ≤ n := by omega
  obtain ⟨lam, hlam⟩ := hc l Ω κ F b M (n + g)
  have h1 := hg (n + g) lam hlam
  have h2 : ((n + g) * (S + 1) : ℤ) ≤ (n + g) * n := by
    exact_mod_cast Nat.mul_le_mul_left _ hlt
  push_cast at h1
  nlinarith

end PadicSections.G.LocalCurveModels
