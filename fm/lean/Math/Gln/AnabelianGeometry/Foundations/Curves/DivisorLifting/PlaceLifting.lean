import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import Gln.AnabelianGeometry.Foundations.Curves.DivisorLifting.PrincipalDivisors

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem redPt2_eq_of_redAt (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) {V : HPlace E F}
    (hV : V.deg = 1) {W : HPlace (IsLocalRing.ResidueField O) Fb} (hW : G.RedAt V W) :
    G.redPt2 h V hV = W :=
  (h V hV).2 _ _ (h V hV).1.choose_spec.1 hW

theorem redDiv2_mapDomain_of_redAt (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (σ : HPlace (IsLocalRing.ResidueField O) Fb → HPlace E F) (h1 : ∀ W, (σ W).deg = 1)
    (hσ : ∀ W, G.RedAt (σ W) W) (B : HDiv (IsLocalRing.ResidueField O) Fb) :
    G.redDiv2 h (Finsupp.mapDomain σ B) = B := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb]
  | single W n =>
    rw [Finsupp.mapDomain_single]
    unfold GoodRed.redDiv2
    rw [Finsupp.liftAddHom_apply_single, dif_pos (h1 W), Finsupp.singleAddHom_apply,
      redPt2_eq_of_redAt G h (h1 W) (hσ W)]

theorem exists_redAt_of_noDefect (hDisc : Api_Disc5G.{0}) (hset : IsClosedEquicharRankOneValuedField E O) (G : GoodRed E O F Fb)
    (hnd : G.NoDefect) (W : HPlace (IsLocalRing.ResidueField O) Fb) : ∃ V : HPlace E F,
    G.RedAt V W := by
  by_contra hno
  push Not at hno
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  have hB := CBaseT_base (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  obtain ⟨tb, htb⟩ := hB.2.1 W
  have hW1 : W.deg = 1 := hB.2.2.2.2.2.1 W
  obtain ⟨a, ha⟩ := G.res_surj tb
  have hred : G.red (a : F) = tb := by rw [Defs_red_mem G a.2]; exact ha
  have ht : (a : F) ∈ G.discRing2 W := by
    refine ⟨a.2, ?_, fun V hV => absurd hV (hno V)⟩
    rw [hred]
    exact (W.1.valuation_le_one_iff _).1 htb.1.le
  obtain ⟨io, hio, -⟩ := hDisc E O F Fb (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance G hnd W hW1 (a : F) ht
    (by rw [hred]; exact htb)
  obtain ⟨V, -, hV, -⟩ := (hio.2.2.2.2 0 O.zero_mem (by simp)).1
  exact hno V hV

end

end G
end PadicSections
