import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.GaloisActionOnPlaces

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

theorem galois_apply_inv_apply₃ (F : HE.GK K) (a : HE.Cl K) : F (F⁻¹ a) = a := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem inertAt_mul₅ {a b : HE.GK K} {w : ValuationSubring (HE.Cl K)} (ha : HE.InertAt a w)
    (hb : HE.InertAt b w) : HE.InertAt (a * b) w := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [AlgEquiv.mul_apply, ha.1, hb.1]
  · rw [AlgEquiv.mul_apply, show a (b x) - x = (a (b x) - b x) + (b x - x) by ring]
    exact Valuation.map_add_lt _ (ha.2 _ ((hb.1 x).2 hx)) (hb.2 x hx)

theorem inertAt_mul_inv_of_frobAt {F F' : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hF : HE.FrobAt F w)
    (hF' : HE.FrobAt F' w) : HE.InertAt (F' * F⁻¹) w := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hF'.1, ← hF.1, galois_apply_inv_apply₃]
  · have hb : F⁻¹ a ∈ w := by rw [← hF.1, galois_apply_inv_apply₃]; exact ha
    rw [AlgEquiv.mul_apply]
    set b := F⁻¹ a
    have hab : a = F b := (galois_apply_inv_apply₃ F a).symm
    rw [hab, show F' b - F b = (F' b - b ^ Nat.card (IsLocalRing.ResidueField (HE.below w))) -
      (F b - b ^ Nat.card (IsLocalRing.ResidueField (HE.below w))) by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hF'.2 b hb) (hF.2 b hb))

theorem below_act₆ (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) :
    HE.below (HE.act g w) = HE.below w := by
  ext x
  show g.symm (algebraMap K (HE.Cl K) x) ∈ w ↔ algebraMap K (HE.Cl K) x ∈ w
  rw [AlgEquiv.commutes]

theorem inertAt_conj {i : HE.GK K} (g : HE.GK K) {w : ValuationSubring (HE.Cl K)}
    (hi : HE.InertAt i w) : HE.InertAt (g * i * g⁻¹) (HE.act g w) := by
  have h := GaloisActionValuationRings.inert_conj g⁻¹ i (HE.act g w) (by rwa [GaloisActionValuationRings.act_inv])
  simpa using h

theorem frobAt_conj₂ {F : HE.GK K} (g : HE.GK K) {w : ValuationSubring (HE.Cl K)}
    (hF : HE.FrobAt F w) : HE.FrobAt (g * F * g⁻¹) (HE.act g w) := by
  have hq := congrArg (fun u : ValuationSubring K => Nat.card (IsLocalRing.ResidueField u))
    (below_act₆ g w)
  unfold HE.FrobAt
  rw [hq]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [GaloisActionValuationRings.mem_act, GaloisActionValuationRings.mem_act]
    have e : g.symm ((g * F * g⁻¹) a) = F (g.symm a) := by simp [AlgEquiv.mul_apply]
    rw [e, hF.1]
  · have e : HE.act g w = w.comap (g.symm : HE.Cl K ≃+* HE.Cl K).toRingHom := rfl
    rw [e, GaloisActionValuationRings.vlt_comap]
    have hm : g.symm a ∈ w := (GaloisActionValuationRings.mem_act g w a).1 ha
    have e2 : (g.symm : HE.Cl K ≃+* HE.Cl K) ((g * F * g⁻¹) a -
        a ^ Nat.card (IsLocalRing.ResidueField (HE.below w))) =
        F (g.symm a) - (g.symm a) ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) := by
      simp [AlgEquiv.mul_apply]
    rw [e2]
    exact hF.2 _ hm

theorem two_le_card_residueField_of_frobAt {F : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hF : HE.FrobAt F w) :
    2 ≤ Nat.card (IsLocalRing.ResidueField (HE.below w)) := by
  by_cases h0 : Nat.card (IsLocalRing.ResidueField (HE.below w)) = 0
  · exfalso
    have := hF.2 0 w.zero_mem
    rw [h0, pow_zero, map_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  · have := Nat.finite_of_card_ne_zero h0
    exact Finite.one_lt_card

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
