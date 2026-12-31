import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDefs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

theorem RPlaceKLo_upperG (hR : RiemannRochAlgClosed.{0}) {k Fb : Type} [Field k] [IsAlgClosed k] [Field Fb] [Algebra k Fb]
    (hF : IsFunField k Fb) {g : ℤ} (hg : IsGenus k Fb g) (X : HDiv k Fb) :
    (Module.finrank k (LSp X) : ℤ) ≤ max (HDiv.deg X) (2 * g - 1) + 1 - g := by
  classical
  have hB := CBaseT_base

  obtain ⟨-, -, -, -, hinf, hdeg1, -⟩ := hB k Fb hF
  haveI : Nonempty (HPlace k Fb) := Infinite.nonempty _
  obtain ⟨P⟩ := (inferInstance : Nonempty (HPlace k Fb))
  set m : ℕ := (2 * g - 1 - HDiv.deg X).toNat with hm
  have hm1 : 2 * g - 1 - HDiv.deg X ≤ (m : ℤ) := Int.self_le_toNat _
  have hm2 : (m : ℤ) = max (2 * g - 1 - HDiv.deg X) 0 := by
    rw [hm, Int.toNat_eq_max]
  have hdeg : (X + Finsupp.single P (m : ℤ)).deg = HDiv.deg X + m := by
    rw [divisor_deg_add₁₉, divisor_deg_single₁₁, hdeg1 P]; push_cast; ring
  have hle : X ≤ X + Finsupp.single P (m : ℤ) := by
    intro V
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have h1 := finrank_LSp_of_large_degree hB hR hF hg (X + Finsupp.single P (m : ℤ)) (by rw [hdeg]; omega)
  have h2 := finrank_riemannRochSpace_mono hg hle
  rw [hdeg] at h1
  have h3 : HDiv.deg X + (m : ℤ) = max (HDiv.deg X) (2 * g - 1) := by
    rw [hm2]; omega
  omega


theorem minimalDivisorDegreeLowerBound_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : MinimalDivisorDegreeLowerBound := by
  intro hDR E _ O F _ _ Fb _ _ hC G hND V N X hX hN
  haveI : IsAlgClosed E := hC.1
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  have hV1 : V.deg = 1 := placesDegreeOneOverAlgClosed_holds E F G.fun_F V
  have hdegV : HDiv.deg (PlaceMultipleDivisor₂ V N) = N := by
    unfold PlaceMultipleDivisor₂; rw [divisor_deg_single₁₁, hV1]; simp
  have hfd := (G.genus_F.1 (PlaceMultipleDivisor₂ V N)).1
  have hlow := (G.genus_F.1 (PlaceMultipleDivisor₂ V N)).2
  have hdim := hDR E O F Fb hC.1 G hND (LSp (PlaceMultipleDivisor₂ V N)) hfd
  have hfX := (G.isGenus_reduction.1 X).1
  have hmono : Module.finrank (IsLocalRing.ResidueField O) (ReducedRiemannRochSpan G V N) ≤
      Module.finrank (IsLocalRing.ResidueField O) (LSp X) := Submodule.finrank_mono hX.2.1
  have hup := RPlaceKLo_upperG hRR G.isFunField_reduction G.isGenus_reduction X
  obtain ⟨-, -, -, hl0, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  have hg0 := (G.isGenus_reduction.1 0).2
  rw [CPMove_deg_zero, hl0] at hg0
  have hRS : ReducedRiemannRochSpan G V N = ReductionSpan G (LSp (PlaceMultipleDivisor₂ V N)) := rfl
  rw [← hRS] at hdim
  rw [hdegV] at hlow
  by_contra h
  rw [not_le] at h
  have hmax : max (HDiv.deg X) (2 * G.genus - 1) < (N : ℤ) := max_lt h (by omega)
  omega

end K
end G
end PadicSections
