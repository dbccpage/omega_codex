import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.DatumReduction
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.FactoringStatement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.Factoring

namespace PadicSections
namespace G

theorem kummerCrossedHomFacts_graded (hAx1 : DatumInducedCuspPrincipal) (hAx2 : DatumInducedAugmentationValues) (hAx3 : DatumInducedCuspRealization)
    {l : ℕ} (D : SdDatum l) (hl : l.Prime) (hRes : sdRes D) (hNm : sdNm D)
    (A : Type) [AddCommGroup A] [DistribMulAction (DatumQuotientGroup D) A] [TopologicalSpace A]
    (L : FiniteModuleLimit (DatumQuotientGroup D) A) (hL : L.Good) (Y : L.I → Type)
    [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] [∀ a, MulAction (DatumQuotientGroup D) (Y a)] (pt : ∀ a, Y a)
    (C : ∀ a, Y a → AddSubgroup (L.X a))
    (hint : ∀ a, DirectSum.IsInternal (C a)) (hpt : ∀ a, C a (pt a) = ⊥)
    (hC : ∀ a (g : DatumQuotientGroup D) (y : Y a) (m : L.X a), m ∈ C a y → g • m ∈ C a (g • y))
    (hfix : ∀ a (g : DatumQuotientGroup D), g • pt a = pt a)
    (hN : ∀ a, ∃ (N : Subgroup (DatumQuotientGroup D)), N.Normal ∧ IsOpen (N : Set (DatumQuotientGroup D)) ∧
      (∀ g ∈ N, ∀ x : L.X a, g • x = x))
    (hk : ∀ a, ∃ k : ℕ, ∀ x : L.X a, (l ^ k) • x = 0)
    (hst : ∀ a (N'' : Subgroup (DatumQuotientGroup D)), N''.Normal → IsOpen (N'' : Set (DatumQuotientGroup D)) →
      ∃ b, a ≤ b ∧ ∀ y : Y b, y ≠ pt b → MulAction.stabilizer (DatumQuotientGroup D) y ≤ N'')
    (h1a : CuspGeneratorsFixOnlyZero (fun i => QuotientGroup.mk' (sdJ D) (D.c i)) A) (h1b : HasTrivialInvariants (DatumQuotientGroup D) A) :
    KummerCrossedHomFacts (QuotientGroup.mk' (sdJ D)) D.de D.c A :=
  kummerCrossedHomFacts_datum_ax hAx1 hAx2 hAx3 D hl hRes hNm A L hL
    (inducedFactoringOfGrading_holds l (DatumQuotientGroup D) A L Y pt C hint hpt hC hfix hN hk hst) h1a h1b

end G
end PadicSections
