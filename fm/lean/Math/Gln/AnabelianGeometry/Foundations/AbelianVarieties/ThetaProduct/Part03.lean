import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Part02
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.GenericPointBaseChange
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.CompositeReduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.GenericComponents

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductPart03

open GenericPairOverField

theorem thetaProductClause_of_Ps_S0a (hPs : ThetaFunctionFourthStatement) (hS0a : S0a) : ThetaProductPart02.ThetaProductClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' L hL X hX Y
  have c0 := c0_of p K k Ω hp hU
  obtain ⟨-, c2, c3, -⟩ := c0
  have hk : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L := fun L hL => (c2 L hL).1
  have fin1 : ∀ Z, Algebra.trdeg K (T.fl Z) < Cardinal.aleph0 :=
    fun Z => (hT.o5b Z).trans_lt (Cardinal.natCast_lt_aleph0 (n := h))
  have fin2 : ∀ Z, Algebra.trdeg K (T'.fl Z) < Cardinal.aleph0 :=
    fun Z => (hT'.o5b Z).trans_lt (Cardinal.natCast_lt_aleph0 (n := h'))
  obtain ⟨L1, hL1, hle1, halg1⟩ := c3 L (T.fl X.1) hL.2 (fin1 _)
  obtain ⟨L7, hL7, hle7, -⟩ := c3 L (T.fl Y.1) hL.2 (fin1 _)
  obtain ⟨L6, hL6, hle6, -⟩ := c3 L1 L7 hL1.2 hL7.2
  obtain ⟨W2, gW⟩ := hT'.o6c L6 hL6
  have gW1 : T'.Gen h' L1 W2 :=
    GenericPointBaseChange.gen_down T' hT' L1 L6 hL1 hL6 (le_sup_left.trans hle6) W2 gW
  have gW7 : T'.Gen h' L7 W2 :=
    GenericPointBaseChange.gen_down T' hT' L7 L6 hL7 hL6 (le_sup_right.trans hle6) W2 gW
  have g1X := ThetaProductPointSplitting.gen_fst T T' hT hT' L hL X hX
  have gXW := gen_pair T T' hT hT' L hL X.1 g1X L1 hL1 hle1 halg1 W2 gW1
  obtain ⟨L5, hL5, hle5, halg5⟩ := c3 L (T'.fl W2) hL.2 (fin2 _)
  have gX5 : T.Gen h L5 X.1 := generic_fst_over_algebraic_extension T T' hT hT' L hL _ gXW L5 hL5 hle5 halg5
  have gX2 := ThetaProductPointSplitting.gen_over T T' hT hT' L hL X hX L1 hL1 hle1 halg1
  obtain ⟨sa, haL1, ha2, -⟩ := (hT'.o6d L1 hL1 X.2 gX2).2 W2
  obtain ⟨sb, hbL5, hb1, -⟩ := (hT.o6d L5 hL5 X.1 gX5).2 Y.1
  obtain ⟨sc, hcL7, hc2, -⟩ := (hT'.o6d L7 hL7 W2 gW7).2 Y.2
  have ha0 := specializationOver_anti (hk L1 hL1) haL1
  have hb0 := specializationOver_anti (hk L5 hL5) hbL5
  have hc0 := specializationOver_anti (hk L7 hL7) hcL7
  refine ⟨SpecializationComposition.comp (SpecializationComposition.comp sa sb) sc,
    SpecializationComposition.specializationOver_comp (SpecializationComposition.specializationOver_comp (specializationOver_anti (le_sup_left.trans hle1) haL1)
      (specializationOver_anti (le_sup_left.trans hle5) hbL5)) (specializationOver_anti (le_sup_left.trans hle7) hcL7), ?_⟩
  refine AddSubgroup.mem_prod.2 ⟨?_, ?_⟩
  · show T.red (SpecializationComposition.comp (SpecializationComposition.comp sa sb) sc) X.1 - Y.1 ∈ T.Λ
    have e0 := SpecializationChain.chain3 hPs hS0a hp hU T hT sa sb sc ha0 hb0 hc0 X.1
    have e1 : T.red sa X.1 - X.1 ∈ T.Λ :=
      red_fix T hT hk L1 hL1 sa haL1 X.1 (le_sup_right.trans hle1)
    have e2 : T.red sb (T.red sa X.1) - Y.1 ∈ T.Λ := lam_trans T (red_shift T hT sb hb0 e1) hb1
    have e3 : T.red sc (T.red sb (T.red sa X.1)) - Y.1 ∈ T.Λ :=
      lam_trans T (red_shift T hT sc hc0 e2) (red_fix T hT hk L7 hL7 sc hcL7 Y.1 (le_sup_right.trans hle7))
    exact lam_trans T e0 e3
  · show T'.red (SpecializationComposition.comp (SpecializationComposition.comp sa sb) sc) X.2 - Y.2 ∈ T'.Λ
    have e0 := SpecializationChain.chain3 hPs hS0a hp hU T' hT' sa sb sc ha0 hb0 hc0 X.2
    have e2 : T'.red sb (T'.red sa X.2) - W2 ∈ T'.Λ :=
      lam_trans T' (red_shift T' hT' sb hb0 ha2) (red_fix T' hT' hk L5 hL5 sb hbL5 W2 (le_sup_right.trans hle5))
    have e3 : T'.red sc (T'.red sb (T'.red sa X.2)) - Y.2 ∈ T'.Λ :=
      lam_trans T' (red_shift T' hT' sc hc0 e2) hc2
    exact lam_trans T' e0 e3

end ThetaProductPart03

end PadicSections.G.ThetaVarieties
