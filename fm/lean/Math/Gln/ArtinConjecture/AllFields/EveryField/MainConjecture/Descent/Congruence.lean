import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.LocallyConstantCochains
noncomputable section
namespace ArtinAllFields.EF.MC.FlagPathCongruence
open ArtinSoluble Gal Gal.Framed Filter IsLocalRing
variable {n : ℕ} {B B' : Type} [CommRing B] [CommRing B'] {I J : Ideal B} {x y x' y' : Mat n B} {t : Fin n → B} {u : Bool} {a : Prop}

def MatCongruent (I : Ideal B) (x y : Mat n B) : Prop := x.map (Ideal.Quotient.mk I) = y.map (Ideal.Quotient.mk I)
theorem cg_iff : MatCongruent I x y ↔ ∀ i k, x i k - y i k ∈ I := Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => Ideal.Quotient.eq)
theorem MatCongruent.refl (x : Mat n B) : MatCongruent I x x := rfl
theorem MatCongruent.symm (h : MatCongruent I x y) : MatCongruent I y x := Eq.symm h
theorem MatCongruent.trans (h : MatCongruent I x y) (k : MatCongruent I y x') : MatCongruent I x x' := Eq.trans h k
theorem MatCongruent.mul (h : MatCongruent I x y) (k : MatCongruent I x' y') (t) : MatCongruent I (triangularAlgebraMul t x x') (triangularAlgebraMul t y y') := by unfold MatCongruent at *; rw [map_orderMul, map_orderMul, h, k]
theorem MatCongruent.map (h : MatCongruent I x y) (f : B →+* B') {J : Ideal B'} (l : I ≤ J.comap f) : MatCongruent J (x.map f) (y.map f) := cg_iff.2 fun i k => by simpa using l (cg_iff.1 h i k)
variable (t) in
def omap (f : B →+* B') : Ot t →* Ot (f ∘ t) := ⟨⟨fun y => Ot.of _ (((Ot.of t).symm y).map f), f.mapMatrix.map_one⟩, map_orderMul t f⟩

theorem uni_unit (h : IsUni u x) : IsUnit (Ot.of t x) := ⟨⟨Ot.of t x, Ot.of t (uinv t x), congrArg El.y (h.uinv t).2.2, congrArg El.y (h.uinv t).2.1⟩, rfl⟩
theorem uni_one : IsUni u (1 : Mat n B) := ⟨fun i k h => Matrix.one_apply_ne (by rintro rfl; simp [Out] at h), Matrix.one_apply_eq⟩
theorem tri_map (h : x ∈ tri n B u) (f : B →+* B') : x.map f ∈ tri n B' u := fun i k o => by simp [h i k o]
theorem uni_map (h : IsUni u x) (f : B →+* B') : IsUni u (x.map f) := ⟨tri_map h.1 f, by simp [h.2]⟩
theorem MatCongruent.unit [IsLocalRing B] (h : MatCongruent (maximalIdeal B) x y) (k : IsUnit (Ot.of t y)) : IsUnit (Ot.of t x) := by
  rw [Ot.isUnit_iff, ← isUnit_map_iff (residue B), RingHom.map_det, RingHom.mapMatrix_apply, map_toMat] at k ⊢
  rwa [show x.map (residue B) = y.map (residue B) from h]
theorem MatCongruent.eq_one [IsLocalRing B] (h : MatCongruent (maximalIdeal B) x 1) (e : x = triangularAlgebraMul t x x) : x = 1 := (h.unit (t := t) isUnit_one).mul_eq_left.1 e.symm

open Classical in
def path (n : ℕ) (s : B) (a : Prop) (u : Bool) : Mat n B := .of fun i k => if i = k then 1 else if a ∧ Out u i k ∧ (i.1 + 1 = k.1 ∨ k.1 + 1 = i.1) then s else 0
theorem path_map (s : B) (f : B →+* B') : (path n s a u).map f = path n (f s) a u := by ext; simp [path, apply_ite f]
theorem path_zero : path n (0 : B) a u = 1 := by ext; simp [path, Matrix.one_apply]
theorem path_uni (s : B) : IsUni (!u) (path n s a u) := ⟨fun i k h => by
  have : i ≠ k ∧ ¬ Out u i k := by cases u <;> simp [Out] at h ⊢ <;> omega
  simp [path, this], by simp [path]⟩

end ArtinAllFields.EF.MC.FlagPathCongruence
