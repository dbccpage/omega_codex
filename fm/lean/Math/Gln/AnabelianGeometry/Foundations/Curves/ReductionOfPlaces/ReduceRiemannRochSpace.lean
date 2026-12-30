import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.LiftRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem RPlaceInto_nonnegG (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) {X : HDiv E F}
    (hX : ∀ V, 0 ≤ X V) (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    0 ≤ (G.redDiv2 h X) W := by
  classical
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_apply]
  apply Finset.sum_nonneg
  intro V _
  dsimp only
  split_ifs with hV
  · rw [Finsupp.singleAddHom_apply, Finsupp.single_apply]
    split_ifs
    · exact hX V
    · exact le_refl 0
  · simp

theorem goodRed_red_mul_of_mem₂ (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [Defs_red_mem G (G.A.mul_mem _ _ ha hb), Defs_red_mem G ha, Defs_red_mem G hb, ← map_mul]
  rfl

end

theorem riemannRochReductionInclusion_of_reductionOfUnits (hU : Api_RedUnit5G.{0}) : RiemannRochReductionInclusion.{0} := by
  intro E _ O F _ _ Fb _ _ hc hperf G hG h D hD f hfL hfA
  have hEc : IsAlgClosed E := hc.1
  have hkc : IsAlgClosed (IsLocalRing.ResidueField O) := hc.2.2.2.1
  have hB := CBaseT_base E F G.fun_F
  by_cases f0 : f = 0
  · subst f0
    rw [Defs_red_mem G G.A.zero_mem]
    exact (show G.res 0 ∈ _ by rw [map_zero]; exact Submodule.zero_mem _)
  obtain ⟨c, hcv⟩ := G.val_surj f
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hcv
    exact f0 hcv
  have hcA : algebraMap E F c ∈ G.A := by
    rw [← G.A.valuation_le_one_iff, ← hcv, G.A.valuation_le_one_iff]; exact hfA
  have hcO : c ∈ O := (G.int_iff c).1 hcA
  have hc0' : algebraMap E F c ≠ 0 := (map_ne_zero _).2 hc0
  set u := (algebraMap E F c)⁻¹ * f with hu
  have hfu : f = algebraMap E F c * u := by
    rw [hu, ← mul_assoc, mul_inv_cancel₀ hc0', one_mul]
  have hu1 : G.A.valuation u = 1 := by
    rw [hu, map_mul, map_inv₀, ← hcv, inv_mul_cancel₀]
    rwa [Ne, Valuation.zero_iff]
  have huA : u ∈ G.A := by rw [← G.A.valuation_le_one_iff, hu1]
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, map_zero] at hu1; exact zero_ne_one hu1
  obtain ⟨Du, hDu⟩ := hB.2.2.1 u hu0
  have hdeg : ∀ V ∈ Du.support, V.deg = 1 := fun V _ => hB.2.2.2.2.2.1 V
  have hR := hU E O F Fb hc hperf G hG h u Du huA hu1 hDu hdeg
  have huL : InL D u := by
    rw [← CPMove_mem]
    have : u = (c⁻¹ : E) • f := by
      rw [hu, Algebra.smul_def, map_inv₀]
    rw [this]
    exact Submodule.smul_mem _ _ hfL
  have hnn : ∀ V, 0 ≤ (D + Du) V := fun V => by
    rw [Finsupp.add_apply]; exact PadicSections.O.add_nonneg_of_isDivOf_of_inL hB.2.1 hDu huL V
  have hbL : G.red u ∈ LSp (G.redDiv2 h D) := by
    rw [CPMove_mem]
    refine PadicSections.O.inL_of_isDivOf_of_add_nonneg₂ hR (fun W => ?_)
    have := RPlaceInto_nonnegG G h hnn W
    rw [map_add, Finsupp.add_apply] at this
    exact this
  rw [hfu, goodRed_red_mul_of_mem₂ G hcA huA, Defs_red_mem G hcA, G.res_const c hcO, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hbL

end K
end G
end PadicSections
