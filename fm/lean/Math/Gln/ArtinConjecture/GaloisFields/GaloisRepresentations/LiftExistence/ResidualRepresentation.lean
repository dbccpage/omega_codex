import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.AdmissibleField
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.ConjugateSelfDualRestriction
set_option autoImplicit false
open scoped Matrix Classical
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift Polynomial

noncomputable section
namespace ArtinGaloisProofs.B3pre1

variable {p : ℕ} [Fact p.Prime]

theorem charpoly_signMatrix {n : ℕ} (u : ℤˣ) (hn : n % 2 = 1) :
    (sg n (Ql p) u).charpoly = (X - 1) ^ (n / 2 + 1) * (X - C ((u : ℤ) : Ql p)) ^ (n / 2) := by
  unfold sg
  rw [Matrix.charpoly_diagonal,
    Fin.prod_univ_eq_prod_range (fun i => X - C (if i ≤ n / 2 then (1 : Ql p) else ((u : ℤ) : Ql p))) n]
  have hr : Finset.range n = Finset.range ((n / 2 + 1) + n / 2) := by congr 1; omega
  rw [hr, Finset.prod_range_add]
  congr 1
  · rw [Finset.prod_congr rfl (fun i hi => by rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]),
      Finset.prod_const, Finset.card_range, map_one]
  · rw [Finset.prod_congr rfl (fun i _ => by rw [if_neg (by omega)]), Finset.prod_const, Finset.card_range]

theorem chi_sq (a : ℚ) (g : AbsGaloisRat) : ((chi (ArtinGalois.Data.sq a) g : ℤˣ) : ℤ) = quad a g := by
  unfold chi quad
  split_ifs <;> rfl

theorem redBar_of {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {K F : Fld} {δ : Qb} {r : Rep p p}
    (h : RedIs K r d3.residualCharpoly) (hle : Gal (kF δ F) ≤ Gal K) : RedBar δ (ArtinGalois.Data.sq (d2.l1 : ℚ)) F r := by
  intro g hg i
  have e := (h g (hle hg) i).2
  have hp : p % 2 = 1 := by have := d3.hb; omega
  have hb : p / 2 = d3.b := by have := d3.hb; omega
  rw [Polynomial.coeff_sub] at e
  rw [charpoly_signMatrix _ hp, hb, chi_sq]
  exact e

end ArtinGaloisProofs.B3pre1
