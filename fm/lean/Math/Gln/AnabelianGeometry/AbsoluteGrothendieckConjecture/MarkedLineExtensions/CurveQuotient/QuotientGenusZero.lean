import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.PlaceRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.RiemannHurwitz.Main

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M0 Mf : Type} [Field M0] [Algebra (RatFunc k) M0]
  [FiniteDimensional (RatFunc k) M0] [Algebra k M0] [IsScalarTower k (RatFunc k) M0] [Field Mf]
  [Algebra (RatFunc k) Mf] [FiniteDimensional (RatFunc k) Mf] [Algebra k Mf] [IsScalarTower k (RatFunc k) Mf]
  [Algebra M0 Mf] [FiniteDimensional M0 Mf] [IsScalarTower k M0 Mf]
  {n' m : ℕ} {b : Fin n' → Place k Mf} {cb : Fin n' → Fin (m + 3)}

variable (M0 b) in
def placeUnderClass (hc : Function.Surjective cb) (c : Fin (m + 3)) : Place k M0 := placeUnder₂ M0 (b (hc c).choose)

variable {H : Subgroup (RingAut Mf)} (hM : ∀ h ∈ H, ∀ z : M0, h (algebraMap M0 Mf z) = algebraMap M0 Mf z)
  (htr : ∀ V W : Place k Mf, placeUnder₂ M0 V = placeUnder₂ M0 W → ∃ h ∈ H, ∀ z, z ∈ V.1 ↔ h z ∈ W.1)
  (hb : Function.Injective b) (hc : Function.Surjective cb)
  (hcl : ∀ h ∈ H, ∀ i, ∃ j, cb j = cb i ∧ ∀ z, z ∈ (b i).1 ↔ h z ∈ (b j).1)
  (hcl2 : ∀ i j, cb i = cb j → ∃ h ∈ H, ∀ z, z ∈ (b i).1 ↔ h z ∈ (b j).1)
include hM htr hcl hcl2

theorem place_restriction_eq_qP_iff (W : Place k Mf) (c : Fin (m + 3)) : placeUnder₂ M0 W = placeUnderClass M0 b hc c ↔ ∃ j, cb j = c ∧ W = b j := by
  rw [placeUnderClass, placeUnder_eq_iff_exists_same_class hM htr hcl hcl2, (hc c).choose_spec]

theorem place_restriction_cusp_eq_qP (i : Fin n') : placeUnder₂ M0 (b i) = placeUnderClass M0 b hc (cb i) := (place_restriction_eq_qP_iff hM htr hc hcl hcl2 _ _).2 ⟨i, rfl, rfl⟩

include hb in
theorem quotient_cusp_place_injective : Function.Injective (placeUnderClass M0 b hc) := fun c c' h => by
  obtain ⟨j, hj, hj'⟩ := (place_restriction_eq_qP_iff hM htr hc hcl hcl2 _ c').1 h
  rw [← hj, ← hb hj', (hc c).choose_spec]

variable [Finite H] (hN : Module.finrank M0 Mf = Nat.card H)
  (hg : 2 * FunctionFieldAdelesRiemannRoch.gen k Mf + n' ≤ Nat.card H * (m + 1) + 2)
include hb hc hN hg

theorem qc_g0 : FunctionFieldAdelesRiemannRoch.gen k M0 = 0 := by
  classical
  have h1 := AbsoluteGrothendieck.ProPCurveIsomorphisms.RiemannHurwitzWithPoints₂.riemannHurwitz_with_points k M0 Mf (Finset.univ.image (placeUnderClass M0 b hc)) (Finset.univ.image b)
    (fun W V hV hW => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hV
      obtain ⟨j, -, rfl⟩ := (place_restriction_eq_qP_iff hM htr hc hcl hcl2 W c).1 (Subtype.ext hW)
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [Finset.card_image_of_injective _ (quotient_cusp_place_injective hM htr hb hc hcl hcl2), Finset.card_image_of_injective _ hb,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hN] at h1
  have h2 : (2 * FunctionFieldAdelesRiemannRoch.gen k Mf + n' : ℤ) ≤ Nat.card H * (m + 1) + 2 := by exact_mod_cast hg
  have h3 : (0 : ℤ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have h4 : (Nat.card H : ℤ) * FunctionFieldAdelesRiemannRoch.gen k M0 ≤ 0 := by push_cast at h1; nlinarith
  have h5 : (FunctionFieldAdelesRiemannRoch.gen k M0 : ℤ) ≤ 0 := by nlinarith
  omega

end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
