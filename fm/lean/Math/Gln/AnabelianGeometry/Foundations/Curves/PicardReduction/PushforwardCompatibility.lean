import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

def AutReducesTo (G : GoodRed E O F Fb) (s : ConstantPreservingAut₃ E F)
    (sb : ConstantPreservingAut₃ (IsLocalRing.ResidueField O) Fb) : Prop :=
  ∀ a : F, a ∈ G.A → s.σ a ∈ G.A ∧ G.red (s.σ a) = sb.σ (G.red a)

theorem redAt_push (G : GoodRed E O F Fb) {s : ConstantPreservingAut₃ E F}
    {sb : ConstantPreservingAut₃ (IsLocalRing.ResidueField O) Fb} (hs : AutReducesTo G s sb)
    {V : HPlace E F} {W : HPlace (IsLocalRing.ResidueField O) Fb} (h : G.RedAt V W) :
    G.RedAt (HPlace.push s V) (HPlace.push sb W) := by
  obtain ⟨f, hfA, hreg, hW⟩ := h
  refine ⟨s.σ f, (hs f hfA).1, fun V'' hV'' => ?_, ?_⟩
  · have hne : HPlace.push s.inv V'' ≠ V := by
      intro e; apply hV''; rw [← e, HPlace.push_inv]
    have h1 := hreg _ hne
    change f ∈ V''.1.comap s.inv.σ.symm.toRingHom at h1
    rw [ValuationSubring.mem_comap] at h1
    simpa [ConstantPreservingAut₃.inv] using h1
  · rw [(hs f hfA).2]
    intro hmem
    apply hW
    change sb.σ (G.red f) ∈ W.1.comap sb.σ.symm.toRingHom at hmem
    rw [ValuationSubring.mem_comap] at hmem
    simpa using hmem

theorem pointReduction_push (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) {s : ConstantPreservingAut₃ E F}
    {sb : ConstantPreservingAut₃ (IsLocalRing.ResidueField O) Fb} (hs : AutReducesTo G s sb)
    (V : HPlace E F) (hV : V.deg = 1) (hV' : (HPlace.push s V).deg = 1) :
    G.redPt2 h (HPlace.push s V) hV' = HPlace.push sb (G.redPt2 h V hV) :=
  (h _ hV').2 _ _ (h _ hV').1.choose_spec.1 (redAt_push G hs (h V hV).1.choose_spec.1)

theorem divisorReduction_push (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) {s : ConstantPreservingAut₃ E F}
    {sb : ConstantPreservingAut₃ (IsLocalRing.ResidueField O) Fb} (hs : AutReducesTo G s sb) (D : HDiv E F) :
    G.redDiv2 h (HDiv.push s D) = HDiv.push sb (G.redDiv2 h D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single V n =>
    have hd := placeDegreeAutInvariant_holds E F s V
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      GoodRed.redDiv2, Finsupp.liftAddHom_apply_single]
    by_cases hV : V.deg = 1
    · have hV' : (HPlace.push s V).deg = 1 := hd.trans hV
      rw [dif_pos hV', dif_pos hV]
      simp only [Finsupp.singleAddHom_apply, Finsupp.mapDomain_single]
      rw [pointReduction_push G h hs V hV hV']
    · rw [dif_neg (by rwa [hd]), dif_neg hV]
      simp

theorem pic0Reduction_push (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    {s : ConstantPreservingAut₃ E F} {sb : ConstantPreservingAut₃ (IsLocalRing.ResidueField O) Fb} (hs : AutReducesTo G s sb)
    (x : PicardZero E F) :
    G.pic0Red2 h hd hp (PicardZero.push placeDegreeAutInvariant_holds.{0} s x) =
      PicardZero.push placeDegreeAutInvariant_holds.{0} sb (G.pic0Red2 h hd hp x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [GoodRed.pic0Red2, PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact divisorReduction_push G h hs D.1

end G
end PadicSections
