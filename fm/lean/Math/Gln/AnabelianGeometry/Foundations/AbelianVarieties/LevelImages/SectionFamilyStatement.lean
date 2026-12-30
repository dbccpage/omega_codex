import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.ReductionToRelationSpaces
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.FinitelyManyRelationSpaces

noncomputable section

open Classical

namespace PadicSections.G.SectionFamilyStatement

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def Fam : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ l : ℕ, l.Prime → l ≠ p →
    ∃ (N D N₀ : ℕ) (C : Finset T.M) (Θ : Finset Ω), N₀ ≠ 0 ∧
      ∀ (m : ℕ) (W : AddSubgroup T.M), T.Λ ≤ W → IsStableMaximalIsotropic T (l ^ (2 * m)) W → 1 ≤ m →
        ∃ (ψ : Fin N → T.M → Ω) (A : T.M), IsBasePointFreeFamily k T (N₀ ^ 2 * l ^ (2 * m)) A ψ ∧
          (∀ X Y : T.M, (∃ a : Ω, ∀ j, ψ j Y = a * ψ j X) ↔ Y - X ∈ W) ∧
          (∀ i : Fin (h + 2) → Fin N, ∃ G : MvPolynomial (Fin (h + 2)) (k0 K k Ω), G ≠ 0 ∧
            G.IsHomogeneous D ∧ ∀ X, MvPolynomial.aeval (fun j => ψ (i j) X) G = 0) ∧
          (∀ G : MvPolynomial (Fin N) (k0 K k Ω), G.IsHomogeneous D →
            (∀ c ∈ C, MvPolynomial.aeval (fun j => ψ j c) G = 0) →
              ∀ X, MvPolynomial.aeval (fun j => ψ j X) G = 0) ∧
          ∀ c ∈ C, ∃ j₀, ψ j₀ c ≠ 0 ∧ ∀ j, ψ j c / ψ j₀ c ∈ Θ

theorem core_of_fam (hF : Fam) : PadicSections.G.ReductionToRelationSpaces.Core := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hK l hl hlp
  obtain ⟨N, D, N₀, C, Θ, hN₀, hm⟩ := hF p K k Ω hp hU h T hT hK l hl hlp
  obtain ⟨𝒥, h𝒥, hin⟩ := PadicSections.G.IdealFiniteness.fin_ideals (F := k0 K k Ω) (N := N) D C Θ
  refine ⟨N, D, N₀, 𝒥, hN₀, h𝒥, fun m W hΛ hMi hm1 => ?_⟩
  obtain ⟨ψ, A, hB, hpar, hrel, hdet, hval⟩ := hm m W hΛ hMi hm1
  exact ⟨ψ, A, hB, hpar, hrel, hin (fun X j => ψ j X) hdet hval⟩

end PadicSections.G.SectionFamilyStatement
