import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ConstantsToValuationRing
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ]

def constantsResidueEquiv [IsAlgClosed k] (w : ValuationSubring κ) (hw : w ≠ ⊤)
    (hk : ∀ c : k, algebraMap k κ c ∈ w) (htr : Algebra.trdeg k κ = 1) :
    IsLocalRing.ResidueField w ≃+* k :=
  (RingEquiv.ofBijective ((IsLocalRing.residue w).comp (constantsToValuationSubring w hk))
    ⟨RingHom.injective _, fun b => by
      obtain ⟨c, h, hc⟩ := exists_residue_algebraMap_eq_of_trdeg_one w hw hk htr b
      exact ⟨c, hc⟩⟩).symm

def residueFieldAlgebraViaConstants [IsAlgClosed k] (L : Type) [Field L] [Algebra k L] (w : ValuationSubring κ) (hw : w ≠ ⊤)
    (hk : ∀ c : k, algebraMap k κ c ∈ w) (htr : Algebra.trdeg k κ = 1) :
    Algebra (IsLocalRing.ResidueField w) L :=
  ((algebraMap k L).comp (constantsResidueEquiv w hw hk htr).toRingHom).toAlgebra

theorem residueFieldAlgebraViaConstants_res [IsAlgClosed k] (L : Type) [Field L] [Algebra k L] (w : ValuationSubring κ)
    (hw : w ≠ ⊤) (hk : ∀ c : k, algebraMap k κ c ∈ w) (htr : Algebra.trdeg k κ = 1)
    (c : k) (h : algebraMap k κ c ∈ w) :
    @algebraMap (IsLocalRing.ResidueField w) L _ _ (residueFieldAlgebraViaConstants L w hw hk htr)
      (IsLocalRing.residue w ⟨_, h⟩) = algebraMap k L c := by
  show algebraMap k L ((constantsResidueEquiv w hw hk htr) (IsLocalRing.residue w ⟨_, h⟩)) = _
  congr 1
  unfold constantsResidueEquiv
  exact RingEquiv.symm_apply_apply _ c

theorem constantReduction_good [IsAlgClosed k] [IsAlgClosed κ] {L F : Type} [Field L] [Algebra k L] [Field F]
    [Algebra κ F] [Algebra L F] (hL : B.IsFunField k L) (hF : B.IsFunField κ F)
    (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (htop : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤)
    (w : ValuationSubring κ) (hw : w ≠ ⊤) (hk : ∀ c : k, algebraMap k κ c ∈ w) :
    letI := residueFieldAlgebraViaConstants L w hw hk htr
    ∃ G : PadicSections.V.GoodRed κ w F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) ∧
      G.NoDefect ∧ G.DegreeOnePlaceReductionUnique ∧
      (∀ (ι : Type) (b : ι → L), LinearIndependent k b → ∀ (s : Finset ι) (c : ι → κ),
        (∑ i ∈ s, algebraMap κ F (c i) * algebraMap L F (b i)) ∈ G.A ↔ ∀ i ∈ s, c i ∈ w) ∧
      (∀ (xi : L →ₐ[k] κ) (P : B.HPlace κ F),
        (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap κ F (xi a)) < 1) →
        ∀ W : B.HPlace (IsLocalRing.ResidueField w) L, W.1 = w.comap xi.toRingHom → G.RedAt P W) ∧
      (∀ (P : B.HPlace κ F) (Q : B.HPlace (IsLocalRing.ResidueField w) L),
        P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q) := by
  letI := residueFieldAlgebraViaConstants L w hw hk htr
  have hset := isClosedEquicharValuedField_of_trdeg_one w hw hk htr
  haveI : IsAlgClosed (IsLocalRing.ResidueField w) := hset.2.2.1
  have hFC : IsConstantCompositum k L κ F := ⟨hL, hF, hcomp, htop⟩
  have htop' : IntermediateField.adjoin κ (Set.range (algebraMap L F)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (⊤ : Subfield F) := trivial
    rw [← htop] at hz
    have hle : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) ≤
        (IntermediateField.adjoin κ (Set.range (algebraMap L F))).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
      · exact IntermediateField.algebraMap_mem _ c
    exact hle hz
  obtain ⟨G, hG, hND, hgauss, hxi, hover⟩ := constantCurve_goodReduction_of_genus_invariant genusInvariantUnderConstantExtension_main F0_holds.1
    F0_holds.2.1 k κ w hset hk (exists_residue_algebraMap_eq_of_trdeg_one w hw hk htr) L
    (fun c h => residueFieldAlgebraViaConstants_res L w hw hk htr c h) hL F (fun c => (hcomp c).symm)
    (fun ι b hb => linearIndependent_constantExtension hFC ι b hb) htop'
  exact ⟨G, hG, hND, F0_holds.1 κ w F L (isClosedEquicharValuedField_iff_closedRankOne.1 hset) inferInstance G hND, hgauss, hxi, hover⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
