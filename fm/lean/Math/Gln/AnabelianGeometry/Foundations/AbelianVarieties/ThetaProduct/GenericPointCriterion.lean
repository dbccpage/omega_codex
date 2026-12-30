import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.RelativeTranscendenceDegree
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductGenericPoints

open IntermediateField

theorem gen_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (n : ℕ)
    (L : IntermediateField K Ω) (hL : Algebra.trdeg K L < Cardinal.aleph0) (X : T.M) :
    T.Gen n L X ↔ Algebra.trdeg K ↥(L ⊔ T.fl X) = Algebra.trdeg K L + n := by
  unfold ThetaVarietyData.Gen
  rw [PadicSections.G.RelativeTranscendenceDegree.trdeg_rel]
  exact ⟨fun h => by rw [h], fun h => PadicSections.G.RelativeTranscendenceDegree.cardinal_add_left_cancel_of_lt_aleph0 hL h⟩

theorem p6c : Statements₆.P6c := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' L hL
  obtain ⟨X1, g1⟩ := hT.o6c L hL
  rw [gen_iff T h L hL.2] at g1
  have hf1 : Algebra.trdeg K (T.fl X1) < Cardinal.aleph0 :=
    (hT.o5b X1).trans_lt (Cardinal.natCast_lt_aleph0 (n := h))
  obtain ⟨-, -, c3, -⟩ := c0_of p K k Ω hp hU
  obtain ⟨L1, hL1, hle, halg⟩ := c3 L (T.fl X1) hL.2 hf1
  have t1 : Algebra.trdeg K L1 = Algebra.trdeg K ↥(L ⊔ T.fl X1) := PadicSections.G.RelativeTranscendenceDegree.alg_eq hle halg
  obtain ⟨X2, g2⟩ := hT'.o6c L1 hL1
  rw [gen_iff T' h' L1 hL1.2] at g2
  have t2 : Algebra.trdeg K ↥(L1 ⊔ T'.fl X2) = Algebra.trdeg K ↥(L ⊔ T.fl X1 ⊔ T'.fl X2) :=
    PadicSections.G.RelativeTranscendenceDegree.alg_eq (sup_le_sup_right hle _) (PadicSections.G.RelativeTranscendenceDegree.alg_sup halg)
  refine ⟨((X1, X2) : T.M × T'.M), (gen_iff (ThetaVarietyData.prod T T') (h + h') L hL.2 _).2 ?_⟩
  show Algebra.trdeg K ↥(L ⊔ (T.fl X1 ⊔ T'.fl X2)) = _
  rw [← sup_assoc, ← t2, g2, t1, g1, Nat.cast_add, add_assoc]

end ThetaProductGenericPoints

end PadicSections.G.ThetaVarieties
