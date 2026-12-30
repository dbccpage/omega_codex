import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLemmaFromEmbedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.LatticeQuotientFinite

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem latticeQuotientFinite_thm : latticeQuotientFinite S := by
  intro n
  haveI := finite_lat_quotient_closure_small S n
  have hle : (AddSubgroup.closure S.T).addSubgroupOf (S.lat n) ≤
      (aedeca_small S).addSubgroupOf (S.lat n) := fun x hx =>
    AddSubgroup.mem_addSubgroupOf.mpr (aedeca_closure_le S (AddSubgroup.mem_addSubgroupOf.mp hx))
  refine Finite.of_surjective (QuotientAddGroup.map _ _ (AddMonoidHom.id _) hle) ?_
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H a => exact ⟨QuotientAddGroup.mk a, rfl⟩

theorem Kum_of_emb (hemb : kummerAlgebraEmbedding S) : AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.kummerExtensionStructure S :=
  kummerExtensionStructure_of_embedding S (latticeQuotientFinite_thm S) hemb

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
