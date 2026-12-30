import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductPart01

theorem p5b : Statements₆.P5b := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' X
  show Algebra.trdeg K ↥(T.fl X.1 ⊔ T'.fl X.2) ≤ _
  calc Algebra.trdeg K ↥(T.fl X.1 ⊔ T'.fl X.2) ≤ Algebra.trdeg K (T.fl X.1) + Algebra.trdeg K (T'.fl X.2) :=
        PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le _ _
    _ ≤ (h : Cardinal) + (h' : Cardinal) := add_le_add (hT.o5b X.1) (hT'.o5b X.2)
    _ = ((h + h' : ℕ) : Cardinal) := (Nat.cast_add h h').symm

theorem p5h : Statements₆.P5h := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' X
  obtain ⟨L1, hL1, f1⟩ := hT.o5h X.1
  obtain ⟨L2, hL2, f2⟩ := hT'.o5h X.2
  obtain ⟨-, -, c3, -⟩ := c0_of p K k Ω hp hU
  obtain ⟨L, hL, hle, -⟩ := c3 L1 L2 hL1.2 hL2.2
  refine ⟨L, hL, fun σ hσ => Prod.ext ?_ ?_⟩
  · exact f1 σ fun c hc => hσ c (hle ((le_sup_left : L1 ≤ L1 ⊔ L2) hc))
  · exact f2 σ fun c hc => hσ c (hle ((le_sup_right : L2 ≤ L1 ⊔ L2) hc))

end ThetaProductPart01

end PadicSections.G.ThetaVarieties
