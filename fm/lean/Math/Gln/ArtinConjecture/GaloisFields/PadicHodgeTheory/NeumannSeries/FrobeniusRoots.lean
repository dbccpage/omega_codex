import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.SeriesBounds
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.glue178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def rt (m : ℕ) (x : Fl p) : Fl p := (iterateFrobeniusEquiv (Fl p) p m).symm x

theorem frobeniusRoot_pow (m : ℕ) (x : Fl p) : rt m x ^ p ^ m = x := by
  have h := (iterateFrobeniusEquiv (Fl p) p m).apply_symm_apply x
  rwa [iterateFrobeniusEquiv_apply] at h

theorem pow_inj (m : ℕ) {x y : Fl p} (h : x ^ p ^ m = y ^ p ^ m) : x = y := by
  apply (iterateFrobeniusEquiv (Fl p) p m).injective
  simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  exact h

theorem pow_ne (m : ℕ) {x : Fl p} (h : x ≠ 0) : x ^ p ^ m ≠ 0 := by
  intro h0
  apply h
  apply pow_inj m
  rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

theorem sum_pow_char_pow_tilt (m : ℕ) {n : ℕ} (f : Fin n → Fl p) : (∑ i, f i) ^ p ^ m = ∑ i, f i ^ p ^ m := by
  have h := map_sum (iterateFrobenius (Fl p) p m) f Finset.univ
  simp only [iterateFrobenius_def] at h
  exact h

theorem frobeniusRoot_mem_fixR {H : Subgroup (Γ p)} {x : Fl p} (hx : x ∈ fixedFieldIntegers H) (m : ℕ) : rt m x ∈ fixedFieldIntegers H := by
  intro g hg
  apply pow_inj m
  rw [← map_pow, frobeniusRoot_pow]
  exact hx g hg

theorem sub_delta (m : ℕ) (a : Fl p) (c : Prop) [Decidable c] :
    a ^ p ^ m - (if c then 1 else 0) = (a - if c then 1 else 0) ^ p ^ m := by
  rw [sub_pow_char_pow]
  split_ifs <;> simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

end
end ArtinGaloisProofs.glue178
