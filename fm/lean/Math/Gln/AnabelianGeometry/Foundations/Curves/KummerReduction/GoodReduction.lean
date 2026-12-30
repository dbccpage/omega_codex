import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.KummerStepGenus
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.FiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.DegreeOverSimpleSubfield
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.KummerValuation

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem kummerGaussReduction_good (hDeg : KummerExtensionDegree) (hGa : KummerGaussRingUnique) (hurwitzStatement : KummerHurwitzOfNotPow)
    (hRU : Api_RedUnit5G.{0}) (hC : ReductionKeepsNonDivisibleCount)
    {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] {S : Set (HPlace E F)}
    {l : ℕ} (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    (R : GoodReductionWithPlaces E O F Fb S) (f : F) (hf : f ∈ R.Gr.A) (hU : IsDivisorDivisibleOff S l f)
    (hnp : ¬ ∃ c : Fb, c ^ l = R.Gr.res ⟨f, hf⟩)
    {F' : Type} [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F'] (y : F')
    (hy : y ^ l = algebraMap F F' f) (hyF : IntermediateField.adjoin F ({y} : Set F') = ⊤)
    {Fb' : Type} [Field Fb'] [Algebra Fb Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']
    [IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'] (yb : Fb')
    (hyb : yb ^ l = algebraMap Fb Fb' (R.Gr.res ⟨f, hf⟩))
    (hyFb : IntermediateField.adjoin Fb ({yb} : Set Fb') = ⊤) :
    ∃ G' : GoodRed E O F' Fb', G'.NoDefect ∧ G'.A.comap (algebraMap F F') = R.Gr.A ∧
      (∀ B : ValuationSubring F', B.comap (algebraMap F F') = R.Gr.A → B = G'.A) ∧
      (∀ a : F, a ∈ R.Gr.A → G'.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a)) ∧
      y ∈ G'.A ∧ G'.red y = yb ∧ FiniteDimensional F F' ∧ Module.finrank F F' = l ∧
      FiniteDimensional Fb Fb' ∧ Module.finrank Fb Fb' = l := by
  classical
  haveI hEc : IsAlgClosed E := hE.1
  haveI hkc : IsAlgClosed (IsLocalRing.ResidueField O) := hE.2.2.1
  have hl1 : l ≠ 0 := hl.ne_zero
  have hnpF := not_exists_pow_eq_of_residue_not_pow R.Gr.A R.Gr.res l hl1 f hf hnp
  obtain ⟨hFD, hFr⟩ := hDeg F F' l f y hl hnpF hy hyF
  obtain ⟨hFbD, hFbr⟩ := hDeg Fb Fb' l (R.Gr.res ⟨f, hf⟩) yb hl hnp hyb hyFb
  obtain ⟨A', res', hcom, huniq, hval, hsurj, hzero, hcompat, hyA, hyres⟩ :=
    hGa F R.Gr.A Fb R.Gr.res R.Gr.res_surj R.Gr.res_eq_zero l hl f hf hnp F' y hy hyF Fb' yb
      hyb hyFb
  have hmem : ∀ a : F, algebraMap F F' a ∈ A' ↔ a ∈ R.Gr.A := fun a => by
    rw [← hcom]; rfl
  have hFF' : IsFunField E F' := finiteExtensionFunctionField_holds.{0} E F F' hEc hFD R.Gr.fun_F
  have hFb' : IsFunField (IsLocalRing.ResidueField O) Fb' :=
    finiteExtensionFunctionField_holds.{0} (IsLocalRing.ResidueField O) Fb Fb' hkc hFbD R.Gr.isFunField_reduction
  obtain ⟨hf0, D, hD, hDl⟩ := hU
  have hall : AllDegOne E F := (CBaseT_base E F R.Gr.fun_F).2.2.2.2.2.1
  have hres0 : R.Gr.res ⟨f, hf⟩ ≠ 0 := by
    intro h0; exact hnp ⟨0, by rw [h0, zero_pow hl1]⟩
  have hval1 : R.Gr.A.valuation f = 1 := by
    have h1 : R.Gr.A.valuation f ≤ 1 := (R.Gr.A.valuation_le_one_iff _).2 hf
    have h2 : ¬ R.Gr.A.valuation f < 1 := fun h => hres0 ((R.Gr.res_eq_zero ⟨f, hf⟩).2 h)
    exact le_antisymm h1 (not_lt.1 h2)
  have hDb := hRU E O F Fb (isClosedEquicharValuedField_iff_closedRankOne.mp hE) inferInstance R.Gr R.nd R.h f D hf hval1 hD
    (fun V _ => hall V)
  rw [Defs_red_mem R.Gr hf] at hDb
  have hcnt := hC E O F Fb S l hl R D hall hDl
  have hl0E : (l : E) ≠ 0 := by
    intro h; apply hl0
    rw [ringChar.spec] at h ⊢
    rwa [← hE.2.2.2.2]
  obtain ⟨g₁, hg₁, hg₁e⟩ := hurwitzStatement E F F' l y f D hEc hl hl0E hf0 hnpF hy hD hyF R.Gr.fun_F
    R.Gr.genus (NonDivisiblePlaces l D) R.Gr.genus_F (mem_nonDivisiblePlaces_iff l D)
  obtain ⟨g₂, hg₂, hg₂e⟩ := hurwitzStatement (IsLocalRing.ResidueField O) Fb Fb' l yb (R.Gr.res ⟨f, hf⟩)
    (R.Gr.redDiv2 R.h D) hkc hl hl0 hres0 hnp hyb hDb hyFb R.Gr.isFunField_reduction R.Gr.genus
    (NonDivisiblePlaces l _) R.Gr.isGenus_reduction (mem_nonDivisiblePlaces_iff l _)
  have hg : g₂ = g₁ := by rw [hcnt] at hg₁e; omega
  let G' : GoodRed E O F' Fb' :=
    { A := A'
      int_iff := fun c => by
        rw [IsScalarTower.algebraMap_apply E F F', hmem]; exact R.Gr.int_iff c
      val_surj := fun a => by
        obtain ⟨b, hb⟩ := hval a
        obtain ⟨c, hc⟩ := R.Gr.val_surj b
        refine ⟨c, ?_⟩
        rw [hb, IsScalarTower.algebraMap_apply E F F' c]
        exact valuationEqInExtension_holds F F' R.Gr.A A' hmem b _ hc
      res := res'
      res_surj := hsurj
      res_eq_zero := hzero
      res_const := fun c hc => by
        have h1 : algebraMap F F' (algebraMap E F c) ∈ A' := (hmem _).2 ((R.Gr.int_iff c).2 hc)
        have e : (⟨algebraMap E F' c, by rw [IsScalarTower.algebraMap_apply E F F']; exact h1⟩ : A')
            = ⟨algebraMap F F' (algebraMap E F c), h1⟩ :=
          Subtype.ext (IsScalarTower.algebraMap_apply E F F' c)
        rw [e, hcompat _ ((R.Gr.int_iff c).2 hc) h1, R.Gr.res_const c hc,
          ← IsScalarTower.algebraMap_apply]
      genus := g₁
      fun_F := hFF'
      isFunField_reduction := hFb'
      genus_F := hg₁
      isGenus_reduction := hg ▸ hg₂ }
  have hGA : G'.A = A' := rfl
  have hred : ∀ a : F, a ∈ R.Gr.A → G'.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a) := by
    intro a ha
    rw [Defs_red_mem G' ((hmem a).2 ha), Defs_red_mem R.Gr ha]
    exact hcompat a ha _
  obtain ⟨x, hxA, htr, hpos, heq⟩ := R.nd
  have hr1 := degreeOverSimpleSubfield_holds.{0} E F F' l x hl.pos hFr hpos
  have hr2 := degreeOverSimpleSubfield_holds.{0} (IsLocalRing.ResidueField O) Fb Fb' l (R.Gr.red x) hl.pos hFbr
    (heq ▸ hpos)
  refine ⟨G', ⟨algebraMap F F' x, (hmem x).2 hxA, ?_, ?_, ?_⟩, hcom, huniq, hred, hyA, ?_,
    hFD, hFr, hFbD, hFbr⟩
  · rw [hred x hxA]
    exact (transcendental_algebraMap_iff (algebraMap Fb Fb').injective).2 htr
  · rw [hr1]; exact Nat.mul_pos hl.pos hpos
  · rw [hred x hxA, hr1, hr2, heq]
  · rw [Defs_red_mem G' hyA]; exact hyres

end G
end PadicSections
