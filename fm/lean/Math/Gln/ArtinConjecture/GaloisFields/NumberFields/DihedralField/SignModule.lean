import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.SplitPrime

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Pointwise
open scoped Matrix
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_i6lin

variable {d1 : I1} {p : ℕ} [Fact p.Prime]

def rho (d2 : I2 d1) (p : ℕ) : AbsGaloisRat → Matrix (Fin 1) (Fin 1) (ZMod p) := fun g _ _ => ((d2.ω g : ℤ) : ZMod p)

lemma rho_mulVec (d2 : I2 d1) (g : AbsGaloisRat) (m : Fin 1 → ZMod p) :
    (rho d2 p g *ᵥ m) 0 = (d2.ω g : ZMod p) * m 0 := by
  simp [rho, Matrix.mulVec, dotProduct]

open Classical in
def cv (Q : Ideal Zb) (χ : AbsGaloisRat → ZMod p) : PlaceOfAlgebraicClosure → AbsGaloisRat → Fin 1 → ZMod p :=
  fun v g _ => if v = Sum.inl Q then χ g else 0

lemma rho_mul (d2 : I2 d1) (a b : AbsGaloisRat) : rho d2 p (a * b) = rho d2 p a * rho d2 p b := by
  ext i j
  fin_cases i; fin_cases j
  simp [rho, Matrix.mul_apply, ArtinGaloisProofs.DihedralFieldConstruction.ω_mul]

lemma rho_one (d2 : I2 d1) {h : AbsGaloisRat} (hh : d2.ω h = 1) : rho d2 p h = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [rho, hh]

lemma rho_cop (d2 : I2 d1) (hp2 : p ≠ 2) : Nat.Coprime (Nat.card (rho d2 p '' (Gal d2.kp : Set AbsGaloisRat))) p := by
  have hp : p.Prime := Fact.out
  let A : Matrix (Fin 1) (Fin 1) (ZMod p) := Matrix.of fun _ _ => 1
  let B : Matrix (Fin 1) (Fin 1) (ZMod p) := Matrix.of fun _ _ => -1
  have hsub : rho d2 p '' (Gal d2.kp : Set AbsGaloisRat) ⊆ ({A, B} : Set (Matrix (Fin 1) (Fin 1) (ZMod p))) := by
    rintro _ ⟨g, -, rfl⟩
    rcases ArtinGaloisProofs.DihedralFieldConstruction.ω_val d2 g with e | e
    · left; ext i j; simp [rho, e, A]
    · right; ext i j; simp [rho, e, B]
  have hfin : ({A, B} : Set (Matrix (Fin 1) (Fin 1) (ZMod p))).Finite := Set.toFinite _
  have hle : Nat.card (rho d2 p '' (Gal d2.kp : Set AbsGaloisRat)) ≤ 2 := by
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard hsub hfin).trans ?_
    refine (Set.ncard_insert_le _ _).trans ?_
    rw [Set.ncard_singleton]
  have hpos : 0 < Nat.card (rho d2 p '' (Gal d2.kp : Set AbsGaloisRat)) := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_pos (hfin.subset hsub)).2 ⟨rho d2 p 1, 1, (Gal d2.kp).one_mem, rfl⟩
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_)
  have := Nat.le_of_dvd hpos h
  have h2 := hp.two_le
  omega

lemma samePl_symm {F : Fld} {P P' : Ideal Zb} (h : LieOverSamePlace F P P') : LieOverSamePlace F P' P := Eq.symm h
lemma samePl_trans {F : Fld} {P P' P'' : Ideal Zb} (h : LieOverSamePlace F P P') (h' : LieOverSamePlace F P' P'') :
    LieOverSamePlace F P P'' := Eq.trans h h'

end ArtinGaloisProofs.b1_i6lin
