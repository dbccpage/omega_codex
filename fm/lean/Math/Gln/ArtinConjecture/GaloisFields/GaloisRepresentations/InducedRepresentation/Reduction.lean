import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.CosetsAndCocycle
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.Reduction
set_option autoImplicit false
set_option maxHeartbeats 800000
open Polynomial Matrix DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedRepresentationReduction (red_main norm_int_lt pm isUnit_det_pm charpoly_key)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem red (S : InductionData p d2) (d3 : I3 p d1 d2) {ψ : Rep p 1} (hnear : ∀ g ∈ Gal S.InducingField, ‖(ψ g).val 0 0 - 1‖ < 1) :
    RedIs d2.k (IndRep S.s S.InducingField ψ) d3.residualCharpoly := by
  intro g hg
  classical
  have hkp : ∀ x ∈ Gal d2.k, x ∈ Gal d2.kp := fun x hx => mem_gal_kp_of_mem_gal_k₂ hx
  have hω : ∀ x, d2.ω x = 1 ∨ d2.ω x = -1 := fun x => by
    unfold I2.ω quad; split <;> simp
  have hωz : ∀ x, ((d2.ω x : ZMod p)) * (d2.ω x : ZMod p) = 1 := fun x => by
    rcases hω x with h | h <;> simp [h]
  have hcos := S.cos'
  obtain ⟨hs, hinj, -⟩ := hcos
  have key : ∀ h ∈ Gal d2.k, ∀ a, (S.s a)⁻¹ * h ∈ Gal S.InducingField ↔ S.c h = S.c (S.s a) := by
    intro h hh a
    have hm : (S.s a)⁻¹ * h ∈ Gal d2.k := mul_mem (inv_mem (hs a)) hh
    have hc := S.induced_isCocycle _ (hkp _ (hs a)) _ (hkp _ hm)
    rw [mul_inv_cancel_left] at hc
    rw [S.mem_gal_inducingField_iff]
    simp only [hm, true_and]
    constructor
    · intro h0; simpa [h0] using hc
    · intro h0
      rw [h0, left_eq_add] at hc
      exact (IsUnit.of_mul_eq_one _ (hωz _)).mul_right_eq_zero.1 hc
  have cinj : Function.Injective fun a => S.c (S.s a) := fun a a' haa =>
    hinj a a' ((key _ (hs a') a).2 haa.symm)
  let E : Fin p ≃ ZMod p := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨cinj, by simp⟩)
  let A : Matrix (Fin p) (Fin p) (Ql p) := fun a b =>
    if (S.s a)⁻¹ * g * S.s b ∈ Gal S.InducingField then (ψ ((S.s a)⁻¹ * g * S.s b)).val 0 0 else 0
  let A' := Matrix.reindex E E A
  let e : ZMod p := (d2.ω g : ZMod p)
  have hclose : ∀ x y, ‖A' x y - ((pm ℤ e (S.c g)) x y : Ql p)‖ < 1 := by
    intro x y
    obtain ⟨a, rfl⟩ := E.surjective x
    obtain ⟨b, rfl⟩ := E.surjective y
    have hc : S.c (g * S.s b) = S.c g + e * S.c (S.s b) := S.induced_isCocycle _ (hkp _ hg) _ (hkp _ (hs b))
    have hiff : (S.s a)⁻¹ * g * S.s b ∈ Gal S.InducingField ↔ E a = S.c g + e * E b := by
      rw [mul_assoc, key _ (mul_mem hg (hs b)) a, hc]
      exact eq_comm
    change ‖A (E.symm (E a)) (E.symm (E b)) - ((if E a = S.c g + e * E b then (1 : ℤ) else 0 : ℤ) : Ql p)‖ < 1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp only [A]
    by_cases hx : E a = S.c g + e * E b
    · rw [if_pos hx, if_pos (hiff.2 hx), Int.cast_one]
      exact hnear _ (hiff.2 hx)
    · rw [if_neg hx, if_neg (mt hiff.1 hx)]; simp
  obtain ⟨hu, hco⟩ := red_main A' (pm ℤ e (S.c g)) (isUnit_det_pm _ _ (hωz g)) hclose
  have huA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
    rwa [Matrix.det_reindex_self] at hu
  have hr : (IndRep S.s S.InducingField ψ g).val = A := by
    unfold IndRep
    simp only
    rw [dif_pos]
    · exact huA.unit_spec
  intro i
  rw [hr, ← Matrix.charpoly_reindex E A]
  refine ⟨(hco i).1, ?_⟩
  have hq : d3.residualCharpoly g = ((X - 1) ^ (d3.b + 1) * (X - C (d2.ω g)) ^ d3.b : ℤ[X]).map (Int.castRingHom (Ql p)) := by
    simp [I3.residualCharpoly]
  have h2 : p ≠ 2 := by have := d3.ge7; omega
  have hk := norm_int_lt (p := p) _ (charpoly_key d3.b d3.hb h2 (d2.ω g) (hω g) (S.c g) i)
  have he : (A'.charpoly - d3.residualCharpoly g).coeff i =
      (A'.charpoly - (pm ℤ e (S.c g)).charpoly.map (Int.castRingHom (Ql p))).coeff i +
      ((((pm ℤ e (S.c g)).charpoly - (X - 1) ^ (d3.b + 1) * (X - C (d2.ω g)) ^ d3.b).coeff i : ℤ) : Ql p) := by
    rw [hq]; simp only [coeff_sub, Polynomial.coeff_map, eq_intCast, Int.cast_sub]; ring
  change ‖(A'.charpoly - d3.residualCharpoly g).coeff i‖ < 1
  rw [he]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hco i).2 hk)

end ArtinGaloisProofs.B3tau
