import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.RadicandOrderDivisibility
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.FinitePlacesAbove
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.DivisorOfFunction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem kummerRootUnitAfterScaling_pow {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Γ} {n : ℕ} (hn : 0 < n)
    (h : v ^ n = 1) : v = 1 := by
  rcases lt_trichotomy v 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 hn.ne').ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 hn.ne').ne'

theorem kummerRootUnitAfterScaling_holds : KummerRootUnitAfterScaling := by
  intro p hp ka K _ _ _ _ _ hK M et hin n hn0 hpn hn y hy0 hyn hyg S hS
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have : Algebra.IsAlgebraic (constantExtensionSubfield p K) (Cl K) := isAlgebraic_closure_over_subfield (constantExtensionSubfield p K) (fun a => constantExtensionSubfield_K a)
  obtain ⟨hAC, hF⟩ := isFunField_constantExtension₂ hp hK
  choose T hT using constantExtensionPlacesOverFinite_holds p hp ka K hK
  let h : constantExtensionSubfield p K := ⟨y ^ n, hyn⟩
  have hh0 : h ≠ 0 := fun e => pow_ne_zero n hy0 (congrArg Subtype.val e)
  let Dh := divisorOfFunction hF h
  have hDh := absDivisorC_spec hF hh0
  let SS := S.biUnion T
  let D0 : B.HDiv (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) :=
    ∑ P ∈ SS, Finsupp.single P (Dh P / n)
  have hD0 : ∀ P ∈ SS, D0 P = Dh P / n := by
    intro P hP
    simp only [D0, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single P (fun P' _ hne => if_neg hne) (fun h' => absurd hP h'), if_pos rfl]
  obtain ⟨b, E, hb0, hbE, hmove⟩ := PadicSections.K.moving_lemma_curve _ _ hF D0 SS
  refine ⟨(b : Cl K), b.2, fun e => hb0 (Subtype.ext e), ?_⟩
  intro w hw ⟨x, hxS, hbw⟩
  let V := PlaceBelowValuation p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) w hw
  have hVx : constantExtensionPlaceOver x V.1 := by
    intro a
    change algebraMap K (Cl K) a ∈ w ↔ a ∈ x.1
    rw [← hbw]; rfl
  have hVS : V ∈ SS := Finset.mem_biUnion.2 ⟨x, hxS, (hT x V).2 hVx⟩
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  have hdvd := dvd_order_radicand hp hK M et hin hn0 hpn y hyg h hh0 rfl x (hS x hxS) V hVx ht
    (Dh V) (hDh V t ht)
  have hE : E V = -(Dh V / n) := by
    have := hmove V hVS
    rw [Finsupp.add_apply, hD0 V hVS] at this
    omega
  have hz : V.1.valuation (h * b ^ n) = 1 := by
    rw [map_mul, map_pow, hDh V t ht, hbE V t ht, hE, ← zpow_natCast, ← zpow_mul, ← zpow_add₀
      (B.Voc_unif_ne_zero V ht)]
    have : Dh V + -(Dh V / n) * (n : ℤ) = 0 := by
      rw [neg_mul, Int.ediv_mul_cancel hdvd, add_neg_cancel]
    rw [this, zpow_zero]
  have hz0 : h * b ^ n ≠ 0 := mul_ne_zero hh0 (pow_ne_zero _ hb0)
  have hw1 : w.valuation (((h * b ^ n : constantExtensionSubfield p K)) : Cl K) = 1 := by
    rw [valuation_eq_one_iff_mem_and_inv_mem₁₈ _ hz0] at hz
    have hz0' : ((h * b ^ n : constantExtensionSubfield p K) : Cl K) ≠ 0 := fun e => hz0 (Subtype.ext e)
    rw [valuation_eq_one_iff_mem_and_inv_mem₁₈ _ hz0']
    refine ⟨hz.1, ?_⟩
    have := hz.2
    change (((h * b ^ n)⁻¹ : constantExtensionSubfield p K) : Cl K) ∈ w at this
    simpa using this
  have hyb : ((y * b) ^ n : Cl K) = ((h * b ^ n : constantExtensionSubfield p K) : Cl K) := by
    simp [h, mul_pow]
  apply kummerRootUnitAfterScaling_pow hn0
  rw [← map_pow, hyb, hw1]

end FunctionFieldLFunctionRoots
end G
end PadicSections
