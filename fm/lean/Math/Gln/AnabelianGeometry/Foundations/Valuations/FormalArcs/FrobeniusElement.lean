import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.ClosureEmbedding
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.ExistsFrobeniusLift

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.ArcFrobenius

open PadicSections.G.FunctionFieldLanglands.RankOneNormInvariance PadicSections.G.FunctionFieldLanglands.FrobeniusOnBase PadicSections.G.FunctionFieldLanglands.ArcValuationRing

theorem frob (F K : Type) [Field F] [Field K] [Algebra K (LaurentSeries F)] (p M : ℕ) [Fact p.Prime] [CharP F p]
    (hF : ∀ c : F, c ^ (p ^ M) = c) :
    ∃ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, (∀ y, g y ∈ O F K ↔ y ∈ O F K) ∧
      ∀ y ∈ O F K, (O F K).valuation (g y - y ^ (p ^ M)) < 1 := by
  haveI := charP_closure_embedding_field F p
  obtain ⟨τ, hτ⟩ := PadicSections.G.FunctionFieldLanglands.FrobeniusExistence.exists_frob (LaurentSeries F) (LaurentSeriesAlgClosure F) p M ClosedUnitBallSubring₁₅
    (fun σ w => by rw [mem_closedUnitBallSubring_iff, mem_closedUnitBallSubring_iff, norm_aut]) (fun c h => frob_base p M hF c h)
  let τK : LaurentSeriesAlgClosure F ≃ₐ[K] LaurentSeriesAlgClosure F := τ.restrictScalars K
  letI : Algebra (AlgebraicClosure K) (LaurentSeriesAlgClosure F) := (ι F K).toRingHom.toAlgebra
  haveI : IsScalarTower K (AlgebraicClosure K) (LaurentSeriesAlgClosure F) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((ι F K).commutes x).symm)
  let g := τK.restrictNormal (AlgebraicClosure K)
  have hg : ∀ y, ι F K (g y) = τ (ι F K y) := fun y => AlgEquiv.restrictNormal_commutes τK _ y
  refine ⟨g, fun y => ?_, fun y hy => ?_⟩
  · rw [mem_O, mem_O, hg, norm_aut]
  · have hgy : g y ∈ O F K := by rw [mem_O, hg, norm_aut]; exact hy
    have hmem : g y - y ^ (p ^ M) ∈ O F K := (O F K).sub_mem hgy ((O F K).pow_mem hy _)
    rw [val_lt _ hmem]
    have h1 := hτ (ι F K y) hy
    rw [mem_max_iff] at h1
    simpa [hg] using h1

end PadicSections.G.FunctionFieldLanglands.ArcFrobenius
