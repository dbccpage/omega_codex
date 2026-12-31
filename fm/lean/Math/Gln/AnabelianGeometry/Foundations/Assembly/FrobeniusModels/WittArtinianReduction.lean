import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.Decomposition
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem wittRing_finite_free (h1 : R1) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K)
    (hX : SrcAx p X) (om : TeichmullerMapData X.k p) : WRing X om (TeichmullerWittSubring X.k om (qq X)) := by
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  obtain ⟨⟨hnu, hloc⟩, _, _⟩ := h1 p X.k om
  exact ⟨le_rfl, fun x => Subring.subset_closure (Or.inl ⟨x, trivial, rfl⟩), hnu, hloc⟩

theorem wittQuotientArtinian_of (h1 : R1) (hc : R1c) : WittQuotientArtinian := by
  intro p _ K _ X hX om hom κ
  obtain ⟨_, hfq, _⟩ := hc p K X hX om hom _ (wittRing_finite_free h1 X hX om)
  rcases κ with _ | κ
  · have : Subsingleton (Wkk X om 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    have : Finite (Wkk X om 0) := Finite.of_subsingleton
    infer_instance
  · have : Finite (Wkk X om (κ + 1)) := (hfq (κ + 1) (by omega)).1
    infer_instance

end Hzk
end G
end PadicSections
