import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

theorem exists_vanishing_discParameter_of_value (hLift : RegularFunctionLiftsToDisc)
    {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (hC : ClosedRk1G E O) (hk : PerfectField (IsLocalRing.ResidueField O))
    (G : GoodRed E O F Fb) (hND : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (V : HPlace E F)
    (hV : V.deg = 1)
    (hVal : ∀ t : F, t ∈ G.discRing2 (G.redPt2 h V hV) → IsUnif (G.redPt2 h V hV) (G.red t) →
      ∃ a : E, a ∈ O ∧ O.valuation a < 1 ∧ IsValueAtPlace V t a) :
    ∃ t : F, t ∈ G.discRing2 (G.redPt2 h V hV) ∧
      IsUnif (G.redPt2 h V hV) (G.red t) ∧ IsValueAtPlace V t 0 := by
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  obtain ⟨s, hs⟩ := (CBaseT_base (IsLocalRing.ResidueField O) Fb G.isFunField_reduction).2.1 (G.redPt2 h V hV)
  have hsW : s ∈ (G.redPt2 h V hV).1 := ((G.redPt2 h V hV).1.valuation_le_one_iff s).1 hs.1.le
  obtain ⟨t0, ht0, hred0⟩ := hLift E O F Fb hC hk G hND h _ s hsW
  have hu0 : IsUnif (G.redPt2 h V hV) (G.red t0) := hred0 ▸ hs
  obtain ⟨a, haO, ha1, hval⟩ := hVal t0 ht0 hu0
  have hcA : algebraMap E F a ∈ G.A := (G.int_iff a).2 haO
  have hres : G.red (algebraMap E F a) = 0 := by
    rw [Defs_red_mem G hcA, G.res_const a haO]
    have : IsLocalRing.residue O ⟨a, haO⟩ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      exact ha1
    rw [this, map_zero]
  have hc : algebraMap E F a ∈ G.discRing2 (G.redPt2 h V hV) := by
    refine ⟨hcA, ?_, fun V' _ => V'.2.1 a⟩
    rw [hres]; exact (G.redPt2 h V hV).1.zero_mem
  have ht0A : t0 ∈ G.A := ht0.1
  have hredt : G.red (t0 - algebraMap E F a) = G.red t0 := by
    rw [Defs_red_mem G (sub_mem ht0A hcA), Defs_red_mem G ht0A]
    have : G.res ⟨t0 - algebraMap E F a, sub_mem ht0A hcA⟩ =
        G.res ⟨t0, ht0A⟩ - G.res ⟨algebraMap E F a, hcA⟩ := by
      rw [← map_sub]; rfl
    rw [this, ← Defs_red_mem G hcA, hres, sub_zero]
  refine ⟨t0 - algebraMap E F a, (G.discRing2 _).sub_mem ht0 hc, ?_, ?_⟩
  · rw [hredt]; exact hu0
  · unfold IsValueAtPlace at hval ⊢
    simpa using hval

end Z
end G
end PadicSections
