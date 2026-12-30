import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.NoRationalPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerExtensionAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part02
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part01
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.FrobeniusExistenceStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.InertiaFrobenius
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.FrobeniusExistence
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

theorem inertiaFixesClosureConstants_holds : InertiaFixesClosureConstants := by
  intro p hp K _ _ w _ i hi
  have : Fact p.Prime := ⟨hp⟩
  exact fixes_constants_of_inertAt p w i hi

theorem frobeniusOfFiniteExtension_holds : FrobeniusOfFiniteExtension := by
  intro p hp ka K _ _ _ _ _ hK K1 _ ka1 _ _ _ _ hK1 φ hφ Φ hcomp w1 v hov g hg r hr
  obtain ⟨W1, hbW1, hF1⟩ := hg
  have hW1 : W1 ≠ ⊤ := ne_top_of_below_ne_top₂ hbW1 w1.2.2
  set W := W1.comap φ.symm.toRingHom with hWdef
  have hWW1 : W.comap φ.toRingHom = W1 := valuationSubring_comap_symm_comap φ W1
  have hWne : W ≠ ⊤ := comap_symm_ne_top φ W1 hW1
  have hbW : HE.below W = v.1 := by
    rw [← below_comap_algebraMap_eq_below_comap φ hφ W1, hbW1]
    exact hov
  obtain ⟨hk, hc⟩ := mem_iff_and_valuation_sub_pow_lt_one_of_comap φ g (Φ g : HE.GK K) (hcomp g) W
    (Nat.card (IsLocalRing.ResidueField (HE.below W1))) (by rw [hWW1]; exact hF1.1)
    (by rw [hWW1]; exact hF1.2)
  obtain ⟨F, hF⟩ := FunctionFieldLFunctionRoots.frobEx_holds ka K hK W hWne
  have hNN : Nat.card (IsLocalRing.ResidueField (HE.below W1)) =
      Nat.card (IsLocalRing.ResidueField (HE.below W)) ^ r := by
    rw [hbW1, hbW, card_residueField_eq_card_pow_deg hp hK1 w1, card_residueField_eq_card_pow_deg hp hK v, hr, pow_mul]
  have hFk := pow_apply_mem_valuationSubring_iff hF.1 r
  have hFc := valuation_pow_apply_sub_pow_lt_one hF.1 _ hF.2 r
  have hI : HE.InertAt ((Φ g : HE.GK K) * (F ^ r)⁻¹) W :=
    inertAt_mul_inv_of_valuation_sub_pow_lt_one hk hFk _ hc (by rw [hNN]; exact hFc)
  have hact : HE.act (F ^ r)⁻¹ W = W := by
    ext x
    show ((F ^ r)⁻¹).symm x ∈ W ↔ x ∈ W
    exact hFk x
  have hI2 := inertAt_conj (F ^ r)⁻¹ hI
  rw [hact] at hI2
  refine ⟨F, W, hWne, hbW, hF, (F ^ r)⁻¹ * (Φ g : HE.GK K), ?_, ?_⟩
  · have e : (F ^ r)⁻¹ * ((Φ g : HE.GK K) * (F ^ r)⁻¹) * ((F ^ r)⁻¹)⁻¹ =
        (F ^ r)⁻¹ * (Φ g : HE.GK K) := by group
    rw [e] at hI2
    exact hI2
  · rw [mul_inv_cancel_left]

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
