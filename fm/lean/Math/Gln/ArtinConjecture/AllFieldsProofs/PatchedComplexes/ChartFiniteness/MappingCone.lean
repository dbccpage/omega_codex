import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.MappingConeRank.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.EF.Sh

theorem rankAt_cone (k : ℕ) : ∃ k' c : ℕ, ∀ (R : Type) [CommRing R] (Y Y' : ArtinAllFields.OperatorCalculus.Cx R) (f : Y ⟶ Y') (u : R) (r r' : ℤ → ℕ),
    (∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id R) (u ^ k • 𝟙 Y) n (r n)) → (∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id R) (u ^ k • 𝟙 Y') n (r' n)) →
    ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id R) (u ^ k' • 𝟙 (CochainComplex.mappingCone f)) n (c * ∑ j ∈ Finset.Icc (n - 2) (n + 2), (r j + r' j)) := by
  refine ⟨k + k, 1, ?_⟩
  intro R _ Y Y' f u r r' h h' n
  refine (ArtinAllFieldsProofs.MappingConeRank.rankAt_cone_deg f u k k n (h (n + 1)) (h' n)).mono ?_
  have h1 : r (n + 1) ≤ ∑ j ∈ Finset.Icc (n - 2) (n + 2), r j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have h2 : r' n ≤ ∑ j ∈ Finset.Icc (n - 2) (n + 2), r' j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  rw [Finset.sum_add_distrib]
  omega


end ArtinAllFieldsProofs.BlockStagewiseFiniteness
