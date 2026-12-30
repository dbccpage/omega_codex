import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.LiftedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.RiemannRochLargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Unconditional
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBound

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem isGenus_of_isGenus_reduction (G : GoodRed E O F Fb) (γ : ℕ)
    (hγ : IsGenus (IsLocalRing.ResidueField O) Fb γ) : IsGenus E F γ := by
  have e : G.genus = γ := PadicSections.O.isGenus_unique₁₅ G.isGenus_reduction hγ
  exact e ▸ G.genus_F

theorem exists_mem_lSp_red_eq (hset : IsClosedEquicharRankOneValuedField E O) (hall : AllDegOne E F)
    (G : GoodRed E O F Fb) (hnd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (γ : ℕ)
    (hγ : IsGenus (IsLocalRing.ResidueField O) Fb γ) (D1 : HDiv E F)
    (hdeg : 2 * (γ : ℤ) - 1 ≤ HDiv.deg D1) (fb : Fb) (hfb : fb ∈ LSp (G.redDiv2 h D1)) :
    ∃ f ∈ LSp D1, f ∈ G.A ∧ G.red f = fb := by
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, -, -, -, -, hallB, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  have h1 := riemannRoch_of_two_genus_sub_one_le_deg PadicSections.K.riemannRoch_algClosed G.fun_F γ (isGenus_of_isGenus_reduction G γ hγ) D1 hdeg
  have h2 := riemannRoch_of_two_genus_sub_one_le_deg PadicSections.K.riemannRoch_algClosed G.isFunField_reduction γ hγ (G.redDiv2 h D1)
    (by rw [deg_redDiv2_eq_deg G h hall hallB]; exact hdeg)
  rw [deg_redDiv2_eq_deg G h hall hallB] at h2
  have hdim : Module.finrank E (LSp D1) =
      Module.finrank (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D1)) := by
    have : (Module.finrank E (LSp D1) : ℤ) =
      (Module.finrank (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D1)) : ℤ) := by
      rw [h1, h2]
    exact_mod_cast this
  exact (PadicSections.G.K.riemannRochSpaceReduction_holds E O F Fb (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance G hnd h D1
    (fun V _ => hall V)).2 hdim fb hfb

theorem exists_isDivOf_red_redDiv2 (hset : IsClosedEquicharRankOneValuedField E O) (hall : AllDegOne E F)
    (G : GoodRed E O F Fb) (hnd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) {f : F} (hfA : f ∈ G.A)
    (hf0 : G.red f ≠ 0) :
    f ≠ 0 ∧ ∃ Df : HDiv E F, IsDivOf E F f Df ∧
      IsDivOf (IsLocalRing.ResidueField O) Fb (G.red f) (G.redDiv2 h Df) := by
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, -, hdivE, -, -, -, -⟩ := CBaseT_base E F G.fun_F
  have hf : f ≠ 0 := by
    rintro rfl
    apply hf0
    rw [Defs_red_mem G hfA]
    exact map_zero G.res
  have hv : G.A.valuation f = 1 := by
    refine le_antisymm ((G.A.valuation_le_one_iff f).2 hfA) (not_lt.1 fun hlt => hf0 ?_)
    rw [Defs_red_mem G hfA]
    exact (G.res_eq_zero _).2 hlt
  obtain ⟨Df, hDf⟩ := hdivE f hf
  exact ⟨hf, Df, hDf, PadicSections.G.K.reductionOfUnits_holds E O F Fb (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance G hnd h f Df hfA hv hDf
    (fun V _ => hall V)⟩

end G
end PadicSections
