import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.RiemannRochLift
import Gln.AnabelianGeometry.Foundations.Curves.DivisorLifting.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.KummerNormalisationStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem CRdSixC2SecResValV3_inL {k F : Type} [Field k] [Field F] [Algebra k F] {f : F}
    {X Y : HDiv k F} (hf : IsDivOf k F f Y) (hXY : ∀ P, 0 ≤ X P + Y P) : InL X f := by
  intro P t ht
  rw [hf P t ht]
  have h1 := PadicSections.G.V.valuation_pos_and_lt_one_of_isUnif ht
  exact (zpow_le_zpow_iff_right_of_lt_one₀ h1.1 h1.2).2 (by linarith [hXY P])

theorem CRdSixC2SecResValV3_val {E : Type} [Field E] {O : ValuationSubring E} {F : Type}
    [Field F] [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) {u : F} (hA : u ∈ G.A) (hr : G.red u ≠ 0) : G.A.valuation u = 1 := by
  refine le_antisymm ((G.A.valuation_le_one_iff u).2 hA) (not_lt.1 fun hlt => hr ?_)
  rw [Defs_red_mem G hA]
  exact (G.res_eq_zero ⟨u, hA⟩).2 hlt

theorem CRdSixC2SecResValV3_edge {k F : Type} [Field k] [Field F] [Algebra k F]
    (hunif : ∀ P : HPlace k F, ∃ t : F, IsUnif P t) {f : F} {X Y : HDiv k F}
    (hf : IsDivOf k F f Y) (hL : f ∈ LSp X) (W : HPlace k F)
    (hn : f ∉ LSp (X - Finsupp.single W (1 : ℤ))) : X W + Y W = 0 := by
  classical
  have hb := PadicSections.G.V.add_nonneg_of_inL_of_isDivOf hunif (inL_of_mem_LSp₂ hL) hf
  by_contra hne
  have h1 : 1 ≤ X W + Y W := by have := hb W; omega
  apply hn
  apply PadicSections.O.mem_lSp_of_inL
  refine CRdSixC2SecResValV3_inL hf fun P => ?_
  rw [Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs with hh
  · subst hh; omega
  · have := hb P; omega

end G
end PadicSections

end
