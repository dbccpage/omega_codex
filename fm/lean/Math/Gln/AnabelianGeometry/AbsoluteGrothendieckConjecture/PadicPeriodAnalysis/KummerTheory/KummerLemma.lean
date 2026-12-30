import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLatticeQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerEmbedding

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

set_option maxHeartbeats 1000000 in
theorem kummerAlgebraEmbedding_of (hN : W4Norm S) : kummerAlgebraEmbedding S := by
  intro F hF n _
  obtain ⟨Θ, hinj, hmono⟩ := exists_embedding_kummerQuotient (S := S) (F := F) (n := n)
    (Tg := (aedeca_small S).addSubgroupOf (S.lat n))
    (ψ := algebraMap (S.PolydiscTateAlgebra F) (FractionRing (S.PolydiscTateAlgebra F)))
    (hE := fun t => (smallExpInTate S hF _ (AddSubgroup.mem_addSubgroupOf.mp t.2)).2)
    (e := expCharacterFracUnits S hF (S.lat n)) hN (IsFractionRing.injective _ _) (hTg_small S)
    (fun t => rfl)
  exact ⟨Θ, hinj, hmono⟩

theorem Kum_thm : AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.kummerExtensionStructure S := fun hN =>
  Kum_of_emb S (kummerAlgebraEmbedding_of S hN) hN

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
