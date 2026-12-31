import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YRes2
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal

theorem eq_one_add_sum_of_conj {R A : Type} [CommRing R] [Ring A] [Algebra R A] {n : ℕ} {X X' T Φ : A} (h : X * X' = 1) (h' : X' * X = 1)
    (η : Fin n → R) (e : X * T * X' = 1 + ∑ i, η i • (X * Φ * X' - 1) ^ (i : ℕ)) :
    T = 1 + ∑ i, η i • (Φ - 1) ^ (i : ℕ) := by
  have conj : ∀ k : ℕ, (X * Φ * X' - 1) ^ k = X * (Φ - 1) ^ k * X' := fun k => by
    induction k with
    | zero => simp [h]
    | succ k ih =>
      rw [pow_succ, ih, show X * Φ * X' - 1 = X * (Φ - 1) * X' by simp [mul_sub, sub_mul, h],
        show X * (Φ - 1) ^ k * X' * (X * (Φ - 1) * X') = X * (Φ - 1) ^ k * (X' * X) * (Φ - 1) * X' by simp only [mul_assoc],
        h', mul_one, pow_succ, mul_assoc X]
  have := congrArg (fun a => X' * a * X) e
  simp only [conj, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_one, mul_smul_comm, smul_mul_assoc] at this
  simpa only [mul_assoc, h', mul_one, ← mul_assoc X' X, one_mul] using this

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {w : Place p} {v : F.Prime}

theorem frob_pow_mem (le : F' ≤ F) {m : F.G} (hm : (m : 𝔾 p) • w = v.place) {φ : F.G} {x : F'.G} {d : ℕ}
    (e : w.resDeg F'.G = d * w.resDeg F.G) (hφ : v.place.IsFrob F.G φ) (hx : w.IsFrob F'.G x) :
    (((φ ^ d)⁻¹ * (m * Fld.res le x * m⁻¹) : F.G) : 𝔾 p) ∈ v.place.I := by
  have hw : w = (m : 𝔾 p)⁻¹ • v.place := by rw [← hm, inv_smul_smul]
  have h0 : w.IsFrob F.G ((m : 𝔾 p)⁻¹ * φ * m) := by
    simpa [hw] using hφ.smul (inv_mem m.2)
  have hd : w.resDeg F'.G / w.resDeg F.G = d := by
    rw [e, Nat.mul_div_cancel _ (Place.resDeg_pos F.K w)]
  have a := (Subgroup.mem_inf.1 (Place.IsFrob.of_le (K := F.G) (L := F'.G) h0 hx le)).1
  rw [hd] at a
  rw [← hm]
  have b := (Place.conj_mem_I_smul (g := (m : 𝔾 p))).2 a
  have eq : (((φ ^ d)⁻¹ * (m * Fld.res le x * m⁻¹) : F.G) : 𝔾 p) =
      (m : 𝔾 p) * ((((m : 𝔾 p)⁻¹ * φ * m) ^ d)⁻¹ * (x : 𝔾 p)) * (m : 𝔾 p)⁻¹ := by
    have c : ((m : 𝔾 p)⁻¹ * φ * m) ^ d = (m : 𝔾 p)⁻¹ * (φ : 𝔾 p) ^ d * m := by
      rw [show (m : 𝔾 p)⁻¹ * φ * m = (m : 𝔾 p)⁻¹ * φ * ((m : 𝔾 p)⁻¹)⁻¹ by simp, conj_pow, inv_inv]
    rw [c]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, SubmonoidClass.coe_pow]
    show _ = _
    group
    rfl
  rw [eq]; exact b

end ArtinAllFieldsProofs.YRes2
end
