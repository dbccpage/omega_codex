import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerHypothesis

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def gaussKummerIdeal (n : ℕ) : Ideal (AddMonoidAlgebra (polydiscGaussField S) (S.lat n)) :=
  Ideal.span (Set.range fun t : (AddSubgroup.closure S.T).addSubgroupOf (S.lat n) =>
    AddMonoidAlgebra.single (t : S.lat n) (1 : polydiscGaussField S) -
      AddMonoidAlgebra.single 0 ((gaussExpCharacter S n (Multiplicative.ofAdd t) : (polydiscGaussField S)ˣ) : polydiscGaussField S))

theorem isField_quotient_gaussKummerIdeal (hW : W4Norm S) (n : ℕ) :
    IsField (AddMonoidAlgebra (polydiscGaussField S) (S.lat n) ⧸ gaussKummerIdeal S n) := by
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.kummerTheoryPGroup_thm (polydiscGaussField S) p hp.out (exists_isPrimitiveRoot_polydiscGaussField S) (S.lat n)
    ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) (finite_lat_quotient_closure_small S n) (kummerQuotient_torsion S n)
    (gaussExpCharacter S n) ?_
  intro a ha hpa b
  rw [gaussExpCharacter_apply]
  have ha' : (a : padicRationalSpace p S.h) ∉ AddSubgroup.closure S.T := fun h =>
    ha (AddSubgroup.mem_addSubgroupOf.2 h)
  have hpa' : p • (a : padicRationalSpace p S.h) ∈ AddSubgroup.closure S.T :=
    AddSubgroup.mem_addSubgroupOf.1 hpa
  exact pow_prime_ne_seriesMap_expLin S hW (a : padicRationalSpace p S.h) ha' hpa' b

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
