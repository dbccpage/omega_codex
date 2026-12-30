import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.LevelImages
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.RelationSpacesByTuples

noncomputable section

open Classical

namespace PadicSections.G.ReductionToRelationSpaces

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def Core : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ l : ℕ, l.Prime → l ≠ p →
    ∃ (N D N₀ : ℕ) (𝒥 : Set (Set (MvPolynomial (Fin N) (k0 K k Ω)))), N₀ ≠ 0 ∧ 𝒥.Finite ∧
      ∀ (m : ℕ) (W : AddSubgroup T.M), T.Λ ≤ W → IsStableMaximalIsotropic T (l ^ (2 * m)) W → 1 ≤ m →
        ∃ (ψ : Fin N → T.M → Ω) (A : T.M), IsBasePointFreeFamily k T (N₀ ^ 2 * l ^ (2 * m)) A ψ ∧
          (∀ X Y : T.M, (∃ a : Ω, ∀ j, ψ j Y = a * ψ j X) ↔ Y - X ∈ W) ∧
          (∀ i : Fin (h + 2) → Fin N, ∃ G : MvPolynomial (Fin (h + 2)) (k0 K k Ω), G ≠ 0 ∧
            G.IsHomogeneous D ∧ ∀ X, MvPolynomial.aeval (fun j => ψ (i j) X) G = 0) ∧
          PadicSections.G.RelationSpacesByTuples.IdD (k0 K k Ω) D (fun X j => ψ j X) ∈ 𝒥

theorem Fw_of_Core (hC : Core) : LevelImagesFinitelyManyEquations := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hK l hl hlp
  obtain ⟨N, D, N₀, 𝒥, hN₀, h𝒥, hm⟩ := hC p K k Ω hp hU h T hT hK l hl hlp
  obtain ⟨R, 𝒮, h𝒮, hT𝒮⟩ := PadicSections.G.RelationSpacesByTuples.tuples (F := k0 K k Ω) (Ω := Ω) (M := T.M) D 𝒥 h𝒥
  refine ⟨N, D, R, N₀, 𝒮, hN₀, h𝒮, fun m W hΛ hMi hm1 => ?_⟩
  obtain ⟨ψ, A, hB, hpar, hrel, hI⟩ := hm m W hΛ hMi hm1
  obtain ⟨Tp, hTp, hiff⟩ := hT𝒮 _ hI
  exact ⟨ψ, A, hB, hpar, hrel, Tp, hTp, hiff⟩

end PadicSections.G.ReductionToRelationSpaces
