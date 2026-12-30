import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceWordRing

namespace PadicSections
namespace MagnusFiltration
namespace WordCoefficientFiltration

open Classical

variable {X : Type}

theorem freeAlgebraWord_nil : freeAlgebraWord (R := ℤ) ([] : List X) = 1 := by simp [freeAlgebraWord]

theorem freeAlgebraWord_cons₂ (a : X) (e : List X) :
    freeAlgebraWord (R := ℤ) (a :: e) = FreeAlgebra.ι ℤ a * freeAlgebraWord e := by
  simp [freeAlgebraWord]

theorem freeAlgebraWord_append₂ (e f : List X) :
    freeAlgebraWord (R := ℤ) (e ++ f) = freeAlgebraWord e * freeAlgebraWord f := by
  simp [freeAlgebraWord]

theorem equiv_freeAlgebraWord (e : List X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeAlgebraWord (R := ℤ) e) =
      MonoidAlgebra.single (FreeMonoid.ofList e) 1 := by
  induction e with
  | nil => simp [freeAlgebraWord_nil, MonoidAlgebra.one_def]
  | cons a e ih =>
    rw [freeAlgebraWord_cons₂, map_mul, ih]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single]

theorem basis_eq (m : FreeMonoid X) :
    FreeAlgebra.basisFreeMonoid ℤ X m = freeAlgebraWord (R := ℤ) m.toList := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := X)).injective
  rw [equiv_freeAlgebraWord]
  simp [FreeAlgebra.basisFreeMonoid]

theorem wordCoeff_eq (c : FreeAlgebra ℤ X) (e : List X) :
    wordCoeff c e = (FreeAlgebra.basisFreeMonoid ℤ X).repr c (FreeMonoid.ofList e) := by
  simp [wordCoeff, FreeAlgebra.basisFreeMonoid]

theorem wordCoeff_add₄ (c d : FreeAlgebra ℤ X) (e : List X) :
    wordCoeff (c + d) e = wordCoeff c e + wordCoeff d e := by simp [wordCoeff_eq]

theorem wordCoeff_sub₄ (c d : FreeAlgebra ℤ X) (e : List X) :
    wordCoeff (c - d) e = wordCoeff c e - wordCoeff d e := by simp [wordCoeff_eq]

theorem wordCoeff_zero₄ (e : List X) : wordCoeff (0 : FreeAlgebra ℤ X) e = 0 := by simp [wordCoeff_eq]

theorem wordCoeff_smul₄ (r : ℤ) (c : FreeAlgebra ℤ X) (e : List X) :
    wordCoeff (r • c) e = r * wordCoeff c e := by
  rw [wordCoeff_eq, wordCoeff_eq, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem wordCoeff_sum₃ {ι : Type} (s : Finset ι) (f : ι → FreeAlgebra ℤ X) (e : List X) :
    wordCoeff (∑ i ∈ s, f i) e = ∑ i ∈ s, wordCoeff (f i) e := by
  simp [wordCoeff_eq, map_sum, Finsupp.finsetSum_apply]

theorem wordCoeff_freeAlgebraWord (e v : List X) : wordCoeff (freeAlgebraWord (R := ℤ) e) v = if v = e then 1 else 0 := by
  unfold wordCoeff
  rw [equiv_freeAlgebraWord]
  simp [Finsupp.single_apply, eq_comm]

theorem repr_eq (c : FreeAlgebra ℤ X) (m : FreeMonoid X) :
    (FreeAlgebra.basisFreeMonoid ℤ X).repr c m = wordCoeff c m.toList := by
  rw [wordCoeff_eq, FreeMonoid.ofList_toList]

theorem decomp (c : FreeAlgebra ℤ X) :
    c = ∑ m ∈ ((FreeAlgebra.basisFreeMonoid ℤ X).repr c).support,
      wordCoeff c m.toList • freeAlgebraWord (R := ℤ) m.toList := by
  conv_lhs => rw [← (FreeAlgebra.basisFreeMonoid ℤ X).linearCombination_repr c]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [basis_eq, repr_eq]
  rfl

theorem mem_supp {c : FreeAlgebra ℤ X} {m : FreeMonoid X}
    (h : m ∈ ((FreeAlgebra.basisFreeMonoid ℤ X).repr c).support) : wordCoeff c m.toList ≠ 0 := by
  rw [← repr_eq]; exact Finsupp.mem_support_iff.mp h

theorem mul_decomp (d c : FreeAlgebra ℤ X) :
    d * c = ∑ a ∈ ((FreeAlgebra.basisFreeMonoid ℤ X).repr d).support,
      ∑ b ∈ ((FreeAlgebra.basisFreeMonoid ℤ X).repr c).support,
      (wordCoeff d a.toList * wordCoeff c b.toList) • freeAlgebraWord (R := ℤ) (a.toList ++ b.toList) := by
  conv_lhs => rw [decomp d, decomp c]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, freeAlgebraWord_append₂]

def Filt (L : ℕ) (c : FreeAlgebra ℤ X) : Prop := ∀ e : List X, e.length < L → wordCoeff c e = 0

theorem Filt_zero_level (c : FreeAlgebra ℤ X) : Filt 0 c := fun e h => absurd h (by omega)

theorem Filt_mono {L L' : ℕ} {c : FreeAlgebra ℤ X} (h : Filt L c) (hL : L' ≤ L) : Filt L' c :=
  fun e he => h e (by omega)

theorem Filt_add {L : ℕ} {c d : FreeAlgebra ℤ X} (hc : Filt L c) (hd : Filt L d) :
    Filt L (c + d) := fun e he => by rw [wordCoeff_add₄, hc e he, hd e he, add_zero]

theorem Filt_sub {L : ℕ} {c d : FreeAlgebra ℤ X} (hc : Filt L c) (hd : Filt L d) :
    Filt L (c - d) := fun e he => by rw [wordCoeff_sub₄, hc e he, hd e he, sub_zero]

theorem Filt_freeAlgebraWord {L : ℕ} (e : List X) (h : L ≤ e.length) : Filt L (freeAlgebraWord (R := ℤ) e) :=
  fun v hv => by rw [wordCoeff_freeAlgebraWord, if_neg (by rintro rfl; omega)]

theorem Filt_iota (a : X) : Filt 1 (FreeAlgebra.ι ℤ a) := by
  have := Filt_freeAlgebraWord (L := 1) [a] (by simp)
  simpa [freeAlgebraWord] using this

theorem Filt_mul {L L' : ℕ} {d c : FreeAlgebra ℤ X} (hd : Filt L d) (hc : Filt L' c) :
    Filt (L + L') (d * c) := by
  intro v hv
  rw [mul_decomp, wordCoeff_sum₃]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [wordCoeff_sum₃]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [wordCoeff_smul₄, wordCoeff_freeAlgebraWord]
  split_ifs with h
  · exfalso
    have h1 : L ≤ a.toList.length := by
      by_contra h'; exact mem_supp ha (hd _ (by omega))
    have h2 : L' ≤ b.toList.length := by
      by_contra h'; exact mem_supp hb (hc _ (by omega))
    rw [h, List.length_append] at hv; omega
  · simp

theorem hasCoeffWeightGe_zero_level (p w : ℕ) (c : FreeAlgebra ℤ X) : HasCoeffWeightGe p w 0 c := fun e => by simp

theorem hasCoeffWeightGe_mono {p w m m' : ℕ} {c : FreeAlgebra ℤ X} (h : HasCoeffWeightGe p w m c) (hm : m' ≤ m) :
    HasCoeffWeightGe p w m' c := fun e => (pow_dvd_pow _ (by omega)).trans (h e)

theorem hasCoeffWeightGe_add {p w m : ℕ} {c d : FreeAlgebra ℤ X} (hc : HasCoeffWeightGe p w m c) (hd : HasCoeffWeightGe p w m d) :
    HasCoeffWeightGe p w m (c + d) := fun e => by rw [wordCoeff_add₄]; exact dvd_add (hc e) (hd e)

theorem hasCoeffWeightGe_smul {p w m : ℕ} (r : ℤ) {c : FreeAlgebra ℤ X} (hc : HasCoeffWeightGe p w m c) :
    HasCoeffWeightGe p w m (r • c) := fun e => by rw [wordCoeff_smul₄]; exact Dvd.dvd.mul_left (hc e) _

theorem hasCoeffWeightGe_sum {p w m : ℕ} {ι : Type} (s : Finset ι) (f : ι → FreeAlgebra ℤ X)
    (h : ∀ i ∈ s, HasCoeffWeightGe p w m (f i)) : HasCoeffWeightGe p w m (∑ i ∈ s, f i) := fun e => by
  rw [wordCoeff_sum₃]; exact Finset.dvd_sum fun i hi => h i hi e

theorem hasCoeffWeightGe_pow_smul {p w m : ℕ} (k : ℕ) {c : FreeAlgebra ℤ X} (hc : HasCoeffWeightGe p w m c) :
    HasCoeffWeightGe p w (m + k) (((p : ℤ) ^ k) • c) := fun e => by
  rw [wordCoeff_smul₄]
  refine (pow_dvd_pow _ (show m + k - w * e.length ≤ k + (m - w * e.length) by omega)).trans ?_
  rw [pow_add]; exact mul_dvd_mul_left _ (hc e)

theorem hasCoeffWeightGe_smul_of_filt {p w j L : ℕ} {r : ℤ} (hr : (p : ℤ) ^ j ∣ r) {d : FreeAlgebra ℤ X}
    (hd : Filt L d) : HasCoeffWeightGe p w (j + w * L) (r • d) := fun v => by
  rw [wordCoeff_smul₄]
  by_cases hv : v.length < L
  · rw [hd v hv]; simp
  · have : w * L ≤ w * v.length := Nat.mul_le_mul_left _ (by omega)
    exact Dvd.dvd.mul_right ((pow_dvd_pow _ (by omega)).trans hr) _

theorem hasCoeffWeightGe_mul_of_filt {p w m L : ℕ} {d c : FreeAlgebra ℤ X} (hd : Filt L d) (hc : HasCoeffWeightGe p w m c) :
    HasCoeffWeightGe p w (m + w * L) (d * c) := by
  intro v
  rw [mul_decomp, wordCoeff_sum₃]
  refine Finset.dvd_sum fun a ha => ?_
  rw [wordCoeff_sum₃]
  refine Finset.dvd_sum fun b hb => ?_
  rw [wordCoeff_smul₄, wordCoeff_freeAlgebraWord]
  split_ifs with h
  · have h1 : L ≤ a.toList.length := by
      by_contra h'; exact mem_supp ha (hd _ (by omega))
    rw [mul_one]
    refine Dvd.dvd.mul_left ((pow_dvd_pow _ ?_).trans (hc b.toList)) _
    have : w * L ≤ w * a.toList.length := Nat.mul_le_mul_left _ h1
    rw [h, List.length_append, Nat.mul_add]; omega
  · simp

theorem wordCoeff_one₂ (v : List X) : wordCoeff (1 : FreeAlgebra ℤ X) v = if v = [] then 1 else 0 := by
  rw [← freeAlgebraWord_nil, wordCoeff_freeAlgebraWord]

theorem wordCoeff_iota_mul_nil (a : X) (c : FreeAlgebra ℤ X) :
    wordCoeff (FreeAlgebra.ι ℤ a * c) [] = 0 := by
  conv_lhs => rw [decomp c]
  rw [Finset.mul_sum, wordCoeff_sum₃]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [mul_smul_comm, ← freeAlgebraWord_cons₂, wordCoeff_smul₄, wordCoeff_freeAlgebraWord]; simp

theorem wordCoeff_iota_mul_cons (a b : X) (c : FreeAlgebra ℤ X) (v : List X) :
    wordCoeff (FreeAlgebra.ι ℤ a * c) (b :: v) = if b = a then wordCoeff c v else 0 := by
  conv_lhs => rw [decomp c]
  conv_rhs => rw [decomp c]
  rw [Finset.mul_sum, wordCoeff_sum₃]
  split_ifs with h
  · subst h
    rw [wordCoeff_sum₃]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm, ← freeAlgebraWord_cons₂, wordCoeff_smul₄, wordCoeff_smul₄, wordCoeff_freeAlgebraWord, wordCoeff_freeAlgebraWord]; simp
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [mul_smul_comm, ← freeAlgebraWord_cons₂, wordCoeff_smul₄, wordCoeff_freeAlgebraWord]; simp [h]

end WordCoefficientFiltration
end MagnusFiltration
end PadicSections
