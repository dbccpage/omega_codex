import Gln.ArtinConjecture.GaloisFields.Families.GroundFieldChange.BaseChangeData
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.Main
set_option autoImplicit false
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SeedInducedCharpoly
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine IsFrob IsRep Ql Rep)
open ArtinGalois.Fam
open ArtinGaloisProofs.DescendedBaseChange (gal_sup gal_anti cc_one)

theorem charpoly_dite_isUnit_eq {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (X Y : Matrix n n R)
    (U : (Matrix n n R)ˣ) (σ : n ≃ n) (h : X = U.val * Y.submatrix σ σ * U⁻¹.val) :
    (if hX : IsUnit X then hX.unit else 1 : (Matrix n n R)ˣ).val.charpoly =
      (if hY : IsUnit Y then hY.unit else 1 : (Matrix n n R)ˣ).val.charpoly := by
  have hs : (Y.submatrix σ σ).charpoly = Y.charpoly := by
    have := Matrix.charpoly_reindex σ.symm Y
    rwa [Matrix.reindex_apply, Equiv.symm_symm] at this
  have hu : IsUnit X ↔ IsUnit Y := by
    rw [h, Units.isUnit_mul_units, Units.isUnit_units_mul, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_submatrix_equiv_self, ← Matrix.isUnit_iff_isUnit_det]
  by_cases hY : IsUnit Y
  · rw [dif_pos (hu.2 hY), dif_pos hY, IsUnit.unit_spec, IsUnit.unit_spec, h, Matrix.coe_units_inv, Matrix.charpoly_units_conj, hs]
  · rw [dif_neg (fun h' => hY (hu.1 h')), dif_neg hY]

def mt {p N : ℕ} [Fact p.Prime] (s : Fin N → AbsGaloisRat) (Mf : Fld) (ψ : Rep p 1) (g : AbsGaloisRat) :
    Matrix (Fin N) (Fin N) (Ql p) := fun a b =>
  if (s a)⁻¹ * g * s b ∈ Gal Mf then (ψ ((s a)⁻¹ * g * s b)).val 0 0 else 0

theorem indRep_eq {p N : ℕ} [Fact p.Prime] (s : Fin N → AbsGaloisRat) (Mf : Fld) (ψ : Rep p 1) (g : AbsGaloisRat) :
    ArtinGalois.Data.IndRep s Mf ψ g = if h : IsUnit (mt s Mf ψ g) then h.unit else 1 := rfl

theorem units_val_mul_apply_zero_zero {R : Type} [CommRing R] (u v : (Matrix (Fin 1) (Fin 1) R)ˣ) :
    (u * v).val 0 0 = u.val 0 0 * v.val 0 0 := by
  simp [Matrix.mul_apply]

variable {B : Base}

theorem psiEta_one {D : Datum B} (A : F0 D) : A.psiEta 1 = A.ψ := by
  funext g
  simp [F0.psiEta]

theorem cc_inv_mul {D : Datum B} (A : F0 D) {x y : AbsGaloisRat} (hx : x ∈ Gal D.F) (hy : y ∈ Gal D.F) :
    A.cc (x⁻¹ * y) = ((A.ω x⁻¹ : ℤ) : ZMod B.p) * (A.cc y - A.cc x) := by
  have h1 := A.cocyc x⁻¹ (inv_mem hx) y hy
  have h2 := A.cocyc x⁻¹ (inv_mem hx) x hx
  rw [inv_mul_cancel, cc_one A] at h2
  rw [h1]
  linear_combination (-1 : ZMod B.p) * h2

theorem cc_inv_mul_eq {D : Datum B} (A : F0 D) {x y : AbsGaloisRat} (hx : x ∈ Gal D.F) (hy : y ∈ Gal D.F) :
    A.cc (x⁻¹ * y) = 0 ↔ A.cc x = A.cc y := by
  rw [cc_inv_mul A hx hy, eq_comm (a := A.cc x), ← sub_eq_zero (a := A.cc y)]
  rcases A.ωpm x⁻¹ with h | h
  · simp [h]
  · simp [h]
    rw [sub_eq_zero, sub_eq_zero, eq_comm]

theorem mem_gal_sup_iff_cocycle_eq_zero₂ {D : Datum B} (A : F0 D) {y : AbsGaloisRat} (hy : y ∈ Gal D.K) :
    y ∈ Gal (D.kF ⊔ A.M) ↔ A.cc y = 0 := by
  have hk : y ∈ Gal D.kF := gal_anti (sup_le D.hEK D.hFK) hy
  have hf : y ∈ Gal D.F := gal_anti D.hFK hy
  rw [gal_sup, A.hM]
  simp [hk, hf]

theorem t_inj {D : Datum B} (A : F0 D) : Function.Injective fun a => A.cc (A.t a) := by
  intro a b hab
  have tK : ∀ a, A.t a ∈ Gal D.K := A.cos.1
  have hm : (A.t a)⁻¹ * A.t b ∈ Gal D.K := mul_mem (inv_mem (tK a)) (tK b)
  refine A.cos.2.1 a b ?_
  rw [gal_sup, A.hM]
  exact ⟨hm, gal_anti D.hFK hm, (cc_inv_mul_eq A (gal_anti D.hFK (tK a)) (gal_anti D.hFK (tK b))).2 hab⟩

theorem t_bij {D : Datum B} (A : F0 D) : Function.Bijective fun a => A.cc (A.t a) := by
  have : NeZero B.p := ⟨B.fp.out.ne_zero⟩
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨t_inj A, ?_⟩
  simp [ZMod.card]

theorem pol_eq {D D' : Datum B} (A : F0 D) (A' : F0 D') (hK : D.K ≤ D'.K) (hψ : A'.ψ = A.ψ)
    (hc : A'.cc = A.cc) {g : AbsGaloisRat} (hg : g ∈ Gal D'.K) : A'.Pol 1 g = A.Pol 1 g := by
  let e := Equiv.ofBijective _ (t_bij A)
  let e' := Equiv.ofBijective _ (t_bij A')
  let σ : Fin B.p ≃ Fin B.p := e'.trans e.symm
  have hσ : ∀ a, A.cc (A.t (σ a)) = A.cc (A'.t a) := fun a =>
    (e.apply_symm_apply (e' a)).trans (congrFun hc (A'.t a))
  have tK : ∀ a, A.t a ∈ Gal D.K := A.cos.1
  have tK' : ∀ a, A'.t a ∈ Gal D'.K := A'.cos.1
  have tKK : ∀ a, A'.t a ∈ Gal D.K := fun a => gal_anti hK (tK' a)
  set S := Gal (D.kF ⊔ A.M) with hSdef
  have hS : ∀ a, (A.t (σ a))⁻¹ * A'.t a ∈ S := fun a => (mem_gal_sup_iff_cocycle_eq_zero₂ A (mul_mem (inv_mem (tK _)) (tKK a))).2
    ((cc_inv_mul_eq A (gal_anti D.hFK (tK _)) (gal_anti D.hFK (tKK a))).2 (hσ a))
  have hm : ∀ x ∈ S, ∀ y ∈ S, A.ψ (x * y) = A.ψ x * A.ψ y := A.rep.1
  have h1 : A.ψ 1 = 1 := by
    have := hm 1 (one_mem _) 1 (one_mem _)
    rwa [one_mul, left_eq_mul] at this
  let c : Fin B.p → Ql B.p := fun a => (A.ψ ((A.t (σ a))⁻¹ * A'.t a)).val 0 0
  let c' : Fin B.p → Ql B.p := fun a => (A.ψ ((A.t (σ a))⁻¹ * A'.t a)⁻¹).val 0 0
  have hcc : ∀ a, c' a * c a = 1 := fun a => by
    show (A.ψ ((A.t (σ a))⁻¹ * A'.t a)⁻¹).val 0 0 * (A.ψ ((A.t (σ a))⁻¹ * A'.t a)).val 0 0 = 1
    rw [← units_val_mul_apply_zero_zero, ← hm _ (inv_mem (hS a)) _ (hS a), inv_mul_cancel, h1]
    simp
  let U : (Matrix (Fin B.p) (Fin B.p) (Ql B.p))ˣ := ⟨Matrix.diagonal c', Matrix.diagonal c,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; exact congrArg _ (funext hcc),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; exact congrArg _ (funext fun a => by rw [mul_comm]; exact hcc a)⟩
  have hmat : mt A'.t (D'.kF ⊔ A'.M) A.ψ g = U.val * (mt A.t (D.kF ⊔ A.M) A.ψ g).submatrix σ σ * U⁻¹.val := by
    ext a b
    show _ = (Matrix.diagonal c' * (mt A.t (D.kF ⊔ A.M) A.ψ g).submatrix σ σ * Matrix.diagonal c) a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
    unfold mt
    have hx' : (A'.t a)⁻¹ * g * A'.t b = ((A.t (σ a))⁻¹ * A'.t a)⁻¹ * ((A.t (σ a))⁻¹ * g * A.t (σ b)) *
        ((A.t (σ b))⁻¹ * A'.t b) := by group
    have hK' : (A'.t a)⁻¹ * g * A'.t b ∈ Gal D'.K := mul_mem (mul_mem (inv_mem (tK' a)) hg) (tK' b)
    have hiff : (A'.t a)⁻¹ * g * A'.t b ∈ Gal (D'.kF ⊔ A'.M) ↔ (A.t (σ a))⁻¹ * g * A.t (σ b) ∈ S := by
      rw [mem_gal_sup_iff_cocycle_eq_zero₂ A' hK', hc, ← mem_gal_sup_iff_cocycle_eq_zero₂ A (gal_anti hK hK'), hx', Subgroup.mul_mem_cancel_right S (hS b),
        Subgroup.mul_mem_cancel_left S (inv_mem (hS a))]
    by_cases hx : (A.t (σ a))⁻¹ * g * A.t (σ b) ∈ S
    · rw [if_pos (hiff.2 hx), if_pos hx, hx', hm _ (mul_mem (inv_mem (hS a)) hx) _ (hS b),
        hm _ (inv_mem (hS a)) _ hx, units_val_mul_apply_zero_zero, units_val_mul_apply_zero_zero]
    · rw [if_neg (fun h' => hx (hiff.1 h')), if_neg hx, mul_zero, zero_mul]
  unfold F0.Pol
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, psiEta_one, psiEta_one, hψ, indRep_eq, indRep_eq,
    charpoly_dite_isUnit_eq _ _ U σ hmat]

end ArtinGaloisProofs.SeedInducedCharpoly
