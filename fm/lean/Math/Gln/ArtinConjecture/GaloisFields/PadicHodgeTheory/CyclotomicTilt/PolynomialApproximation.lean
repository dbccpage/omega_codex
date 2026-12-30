import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.OrderRaisingBound
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
namespace ArtinGaloisProofs.CyclotomicTiltInjectivity
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def IsIntPolynomialModPow (z : Fl p) (N : ℕ) (x : Fl p) : Prop := ∃ q : ℤ[X], piT z ^ N ∣ x - aeval (piT z) q

def InClosureIntPolynomials (z : Fl p) (x : Fl p) : Prop := ∀ N, IsIntPolynomialModPow z N x

variable {z : Fl p}

theorem VN_of_pow_dvd_sub {N : ℕ} {x y : Fl p} (h : piT z ^ N ∣ x - y) (hy : IsIntPolynomialModPow z N y) : IsIntPolynomialModPow z N x := by
  obtain ⟨q, hq⟩ := hy
  exact ⟨q, by rw [show x - aeval (piT z) q = (x - y) + (y - aeval (piT z) q) by ring]; exact dvd_add h hq⟩

theorem VN_closed_add {N : ℕ} {x y : Fl p} (hx : IsIntPolynomialModPow z N x) (hy : IsIntPolynomialModPow z N y) : IsIntPolynomialModPow z N (x + y) := by
  obtain ⟨q, hq⟩ := hx; obtain ⟨q', hq'⟩ := hy
  exact ⟨q + q', by rw [map_add, show x + y - (aeval (piT z) q + aeval (piT z) q') =
    (x - aeval (piT z) q) + (y - aeval (piT z) q') by ring]; exact dvd_add hq hq'⟩

theorem VN_closed_neg {N : ℕ} {x : Fl p} (hx : IsIntPolynomialModPow z N x) : IsIntPolynomialModPow z N (-x) := by
  obtain ⟨q, hq⟩ := hx
  exact ⟨-q, by rw [map_neg, show -x - -aeval (piT z) q = -(x - aeval (piT z) q) by ring]; exact (dvd_neg).2 hq⟩

theorem VN_closed_sub {N : ℕ} {x y : Fl p} (hx : IsIntPolynomialModPow z N x) (hy : IsIntPolynomialModPow z N y) : IsIntPolynomialModPow z N (x - y) := by
  rw [sub_eq_add_neg]; exact VN_closed_add hx (VN_closed_neg hy)

theorem VN_closed_mul {N : ℕ} {x y : Fl p} (hx : IsIntPolynomialModPow z N x) (hy : IsIntPolynomialModPow z N y) : IsIntPolynomialModPow z N (x * y) := by
  obtain ⟨q, hq⟩ := hx; obtain ⟨q', hq'⟩ := hy
  refine ⟨q * q', ?_⟩
  rw [map_mul, show x * y - aeval (piT z) q * aeval (piT z) q' =
    x * (y - aeval (piT z) q') + (x - aeval (piT z) q) * aeval (piT z) q' by ring]
  exact dvd_add (dvd_mul_of_dvd_right hq' _) (dvd_mul_of_dvd_left hq _)

theorem VN_intCast (N : ℕ) (k : ℤ) : IsIntPolynomialModPow z N (k : Fl p) := ⟨C k, by simp⟩

theorem VN_of_zero (N : ℕ) : IsIntPolynomialModPow z N (0 : Fl p) := ⟨0, by simp⟩

theorem VN_finset_sum {N : ℕ} {ι : Type} (s : Finset ι) (f : ι → Fl p) (h : ∀ i ∈ s, IsIntPolynomialModPow z N (f i)) :
    IsIntPolynomialModPow z N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using VN_of_zero (z := z) N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact VN_closed_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem VN_aeval_int_polynomial {N : ℕ} {y : Fl p} (hy : IsIntPolynomialModPow z N y) (q : ℤ[X]) : IsIntPolynomialModPow z N (aeval y q) := by
  obtain ⟨q2, h2⟩ := hy
  refine ⟨q.comp q2, ?_⟩
  rw [aeval_comp]
  refine h2.trans ?_
  simpa only [eval_map_algebraMap] using sub_dvd_eval_sub y (aeval (piT z) q2) (q.map (algebraMap ℤ (Fl p)))

theorem InClosureIntPolynomials.add {x y : Fl p} (hx : InClosureIntPolynomials z x) (hy : InClosureIntPolynomials z y) : InClosureIntPolynomials z (x + y) := fun N => VN_closed_add (hx N) (hy N)
theorem InClosureIntPolynomials.sub {x y : Fl p} (hx : InClosureIntPolynomials z x) (hy : InClosureIntPolynomials z y) : InClosureIntPolynomials z (x - y) := fun N => VN_closed_sub (hx N) (hy N)
theorem InClosureIntPolynomials.mul {x y : Fl p} (hx : InClosureIntPolynomials z x) (hy : InClosureIntPolynomials z y) : InClosureIntPolynomials z (x * y) := fun N => VN_closed_mul (hx N) (hy N)
theorem InClosureIntPolynomials.int (k : ℤ) : InClosureIntPolynomials z (k : Fl p) := fun N => VN_intCast N k
theorem InClosureIntPolynomials.zero : InClosureIntPolynomials z (0 : Fl p) := fun N => VN_of_zero N
theorem InClosureIntPolynomials.sum {ι : Type} (s : Finset ι) (f : ι → Fl p) (h : ∀ i ∈ s, InClosureIntPolynomials z (f i)) : InClosureIntPolynomials z (∑ i ∈ s, f i) :=
  fun N => VN_finset_sum s f fun i hi => h i hi N
theorem InClosureIntPolynomials.aeval {y : Fl p} (hy : InClosureIntPolynomials z y) (q : ℤ[X]) : InClosureIntPolynomials z (aeval y q) := fun N => VN_aeval_int_polynomial (hy N) q

theorem InClosureIntPolynomials.of_dvd {x y : Fl p} (h : ∀ N, piT z ^ N ∣ x - y) (hy : InClosureIntPolynomials z y) : InClosureIntPolynomials z x :=
  fun N => VN_of_pow_dvd_sub (h N) (hy N)

theorem InClosureIntPolynomials.inClosureIntPolynomials_of_inV {x : Fl p} (hx : InV z x) : InClosureIntPolynomials z x := by
  obtain ⟨c, hc⟩ := hx
  intro N
  refine ⟨∑ n ∈ Finset.range N, C ((c n : ℕ) : ℤ) * X ^ n, ?_⟩
  simpa [map_sum] using hc N

theorem InV.zero : InV z (0 : Fl p) := ⟨fun _ => 0, fun N => by simp⟩

theorem InV.add {x y : Fl p} (hx : InV z x) (hy : InV z y) : InV z (x + y) := by
  obtain ⟨c, hc⟩ := hx; obtain ⟨c', hc'⟩ := hy
  refine ⟨fun n => c n + c' n, fun N => ?_⟩
  have e : x + y - ∑ n ∈ Finset.range N, (((c n + c' n : ℕ)) : Fl p) * piT z ^ n =
      (x - ∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n) +
        (y - ∑ n ∈ Finset.range N, ((c' n : ℕ) : Fl p) * piT z ^ n) := by
    simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]; ring
  rw [e]; exact dvd_add (hc N) (hc' N)

theorem InV.sum {ι : Type} (s : Finset ι) (f : ι → Fl p) (h : ∀ i ∈ s, InV z (f i)) : InV z (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (InV.zero (z := z))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact InV.add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end
end ArtinGaloisProofs.CyclotomicTiltInjectivity
