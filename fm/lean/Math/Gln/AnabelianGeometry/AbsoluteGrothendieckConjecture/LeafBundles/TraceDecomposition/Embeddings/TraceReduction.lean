import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.Main

namespace AbsoluteGrothendieck.LeafBundles.TraceDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem inv_prime_mem_subfield_and_one_lt_norm (S : W4Base p Cp G) (F0 : Subfield Cp) :
    (p : Cp)⁻¹ ∈ F0 ∧ 1 < ‖(p : Cp)⁻¹‖ := by
  refine ⟨inv_mem (natCast_mem F0 p), ?_⟩
  rw [norm_inv, S.norm_p, inv_inv]
  exact_mod_cast (Fact.out : p.Prime).one_lt

theorem hasTraceDualEmbeddings_of_isFinitelySpannedOver (S : W4Base p Cp G) (F0 F : Subfield Cp) (h1 : IsClosed (F0 : Set Cp))
    (_h2 : S.C ≤ F0) (_h3 : ∀ j, S.ta j ∈ F0) (_h4 : IsClosed (F : Set Cp)) (_h5 : S.F' ≤ F)
    (h6 : F0 ≤ F) (h7 : isFinitelySpannedOver F0 F) : hasTraceDualEmbeddings F0 F :=
  emb_core F0 F _ (inv_prime_mem_subfield_and_one_lt_norm S F0).1 (inv_prime_mem_subfield_and_one_lt_norm S F0).2 h1 h6 h7

theorem componentBoundFiniteExtension_of_embeddingActs (S : W4Base p Cp G)
    (Hact : ∀ F0 F : Subfield Cp, IsClosed (F0 : Set Cp) → S.C ≤ F0 → (∀ j, S.ta j ∈ F0) →
      IsClosed (F : Set Cp) → S.F' ≤ F → F0 ≤ F → embeddingActsOnSpectralNorm S F0 F) :
    componentBoundFiniteExtension S :=
  stepFin_of2 S (fun F0 F h1 h2 h3 h4 h5 h6 h7 => hasTraceDualEmbeddings_of_isFinitelySpannedOver S F0 F h1 h2 h3 h4 h5 h6 h7) Hact

end

end AbsoluteGrothendieck.LeafBundles.TraceDecomposition
