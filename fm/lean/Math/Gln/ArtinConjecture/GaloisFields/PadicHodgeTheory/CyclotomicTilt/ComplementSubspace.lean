import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.CharacterPowerValuation
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
namespace ArtinGaloisProofs.CyclotomicTiltValuation
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

abbrev io : ZMod p →+* Fl p := ZMod.castHom (dvd_refl p) (Fl p)

def ev (z : Fl p) : (ZMod p)[X] →+* Fl p := eval₂RingHom io (piT z)

theorem ev_X (z : Fl p) : ev z X = piT z := eval₂_X _ _

theorem ev_C (z : Fl p) (a : ZMod p) : ev z (C a) = io a := eval₂_C _ _

theorem zmodToTilt_natCast (n : ℕ) : (io (n : ZMod p) : Fl p) = n := map_natCast _ n

theorem zmodToTilt_eq_val (a : ZMod p) : io a = ((a.val : ℕ) : Fl p) := by rw [← zmodToTilt_natCast, ZMod.natCast_zmod_val]

theorem inV_polynomial_eval (z : Fl p) (P : (ZMod p)[X]) : InV z (ev z P) := by
  refine ⟨fun n => (P.coeff n).val, fun N => ?_⟩
  have e : ev z P = ∑ n ∈ Finset.range (N + (P.natDegree + 1)), io (P.coeff n) * piT z ^ n := by
    show P.eval₂ io (piT z) = _
    rw [eval₂_eq_sum_range' io (n := N + (P.natDegree + 1)) (by omega)]
  rw [e, Finset.sum_range_add]
  simp only [zmodToTilt_eq_val, add_sub_cancel_left]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (by rw [pow_add]; exact dvd_mul_right _ _) _

theorem trunc {z x : Fl p} (hx : InV z x) (N : ℕ) : ∃ P : (ZMod p)[X], piT z ^ N ∣ x - ev z P := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨∑ n ∈ Finset.range N, C ((c n : ℕ) : ZMod p) * X ^ n, ?_⟩
  have e : ev z (∑ n ∈ Finset.range N, C ((c n : ℕ) : ZMod p) * X ^ n) =
      ∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, ev_C, ev_X, zmodToTilt_natCast]
  rw [e]; exact hc N

def IsFiniteZetaPolynomialSum (z : Fl p) (x : Fl p) : Prop :=
  ∃ (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → (ZMod p)[X]), (∀ je ∈ S, IsExp (p := p) je) ∧
    x = ∑ je ∈ S, zr z je.1 ^ je.2 * ev z (v je)

theorem finV'_single {z : Fl p} {j e : ℕ} (h : IsExp (p := p) (j, e)) (P : (ZMod p)[X]) :
    IsFiniteZetaPolynomialSum z (zr z j ^ e * ev z P) :=
  ⟨{(j, e)}, fun _ => P, by simpa using h, by simp⟩

theorem finV'_zero (z : Fl p) : IsFiniteZetaPolynomialSum z 0 := ⟨∅, fun _ => 0, by simp, by simp⟩

theorem finV'_add {z x y : Fl p} (hx : IsFiniteZetaPolynomialSum z x) (hy : IsFiniteZetaPolynomialSum z y) : IsFiniteZetaPolynomialSum z (x + y) := by
  classical
  obtain ⟨S1, v1, h1, rfl⟩ := hx
  obtain ⟨S2, v2, h2, rfl⟩ := hy
  refine ⟨S1 ∪ S2, fun je => (if je ∈ S1 then v1 je else 0) + (if je ∈ S2 then v2 je else 0), ?_, ?_⟩
  · intro je hje
    rcases Finset.mem_union.1 hje with h | h
    · exact h1 je h
    · exact h2 je h
  · have key : ∀ je : ℕ × ℕ, zr z je.1 ^ je.2 * ev z ((if je ∈ S1 then v1 je else 0) + (if je ∈ S2 then v2 je else 0)) =
        (if je ∈ S1 then zr z je.1 ^ je.2 * ev z (v1 je) else 0) +
          (if je ∈ S2 then zr z je.1 ^ je.2 * ev z (v2 je) else 0) := by
      intro je
      split_ifs <;> simp [map_add, mul_add]
    rw [Finset.sum_congr rfl fun je _ => key je, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

theorem finV'_neg {z x : Fl p} (hx : IsFiniteZetaPolynomialSum z x) : IsFiniteZetaPolynomialSum z (-x) := by
  obtain ⟨S, v, h, rfl⟩ := hx
  refine ⟨S, fun je => -v je, h, ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun je _ => ?_
  rw [map_neg, mul_neg]

theorem finV'_sub {z x y : Fl p} (hx : IsFiniteZetaPolynomialSum z x) (hy : IsFiniteZetaPolynomialSum z y) : IsFiniteZetaPolynomialSum z (x - y) := by
  rw [sub_eq_add_neg]; exact finV'_add hx (finV'_neg hy)

theorem finV'_sum {z : Fl p} {ι : Type} (T : Finset ι) (f : ι → Fl p) (h : ∀ i ∈ T, IsFiniteZetaPolynomialSum z (f i)) :
    IsFiniteZetaPolynomialSum z (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using finV'_zero z
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact finV'_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem inV'_iff {z x : Fl p} : MemFractionalPowerSpan z x ↔ ∀ N, ∃ w, IsFiniteZetaPolynomialSum z w ∧ piT z ^ N ∣ x - w := by
  constructor
  · intro hx N
    obtain ⟨S, v, hv, hN⟩ := hx N
    choose P hP using fun je : ℕ × ℕ => fun (h : InV z (v je)) => trunc h N
    refine ⟨∑ je ∈ S.attach, zr z je.1.1 ^ je.1.2 * ev z (P je.1 (hv je.1 je.2).2),
      finV'_sum _ _ fun je _ => finV'_single (hv je.1 je.2).1 _, ?_⟩
    have e : x - ∑ je ∈ S.attach, zr z je.1.1 ^ je.1.2 * ev z (P je.1 (hv je.1 je.2).2) =
        (x - ∑ je ∈ S, zr z je.1 ^ je.2 * v je) +
          ∑ je ∈ S.attach, zr z je.1.1 ^ je.1.2 * (v je.1 - ev z (P je.1 (hv je.1 je.2).2)) := by
      rw [← Finset.sum_attach S (fun je => zr z je.1 ^ je.2 * v je)]
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    exact dvd_add hN (Finset.dvd_sum fun je _ => dvd_mul_of_dvd_right (hP _ _) _)
  · intro h N
    obtain ⟨w, ⟨S, v, hv, rfl⟩, hN⟩ := h N
    exact ⟨S, fun je => ev z (v je), fun je hje => ⟨hv je hje, inV_polynomial_eval z _⟩, hN⟩

theorem inV'_of_fin {z x : Fl p} (hx : IsFiniteZetaPolynomialSum z x) : MemFractionalPowerSpan z x :=
  inV'_iff.2 fun _ => ⟨x, hx, by simp⟩

theorem inV'_of_approx {z x : Fl p} (h : ∀ N, ∃ y, MemFractionalPowerSpan z y ∧ piT z ^ N ∣ x - y) : MemFractionalPowerSpan z x := by
  refine inV'_iff.2 fun N => ?_
  obtain ⟨y, hy, hxy⟩ := h N
  obtain ⟨w, hw, hyw⟩ := inV'_iff.1 hy N
  exact ⟨w, hw, by rw [show x - w = (x - y) + (y - w) by ring]; exact dvd_add hxy hyw⟩

theorem inV'_add {z x y : Fl p} (hx : MemFractionalPowerSpan z x) (hy : MemFractionalPowerSpan z y) : MemFractionalPowerSpan z (x + y) := by
  refine inV'_iff.2 fun N => ?_
  obtain ⟨w1, h1, d1⟩ := inV'_iff.1 hx N
  obtain ⟨w2, h2, d2⟩ := inV'_iff.1 hy N
  exact ⟨w1 + w2, finV'_add h1 h2, by rw [show x + y - (w1 + w2) = (x - w1) + (y - w2) by ring]; exact dvd_add d1 d2⟩

theorem inV'_neg {z x : Fl p} (hx : MemFractionalPowerSpan z x) : MemFractionalPowerSpan z (-x) := by
  refine inV'_iff.2 fun N => ?_
  obtain ⟨w1, h1, d1⟩ := inV'_iff.1 hx N
  exact ⟨-w1, finV'_neg h1, by rw [show -x - -w1 = -(x - w1) by ring]; exact (dvd_neg).2 d1⟩

theorem inV'_sub {z x y : Fl p} (hx : MemFractionalPowerSpan z x) (hy : MemFractionalPowerSpan z y) : MemFractionalPowerSpan z (x - y) := by
  rw [sub_eq_add_neg]; exact inV'_add hx (inV'_neg hy)

theorem inV'_zero (z : Fl p) : MemFractionalPowerSpan z 0 := inV'_of_fin (finV'_zero z)

theorem inV'_sum {z : Fl p} {ι : Type} (T : Finset ι) (f : ι → Fl p) (h : ∀ i ∈ T, MemFractionalPowerSpan z (f i)) :
    MemFractionalPowerSpan z (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using inV'_zero z
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact inV'_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end
end ArtinGaloisProofs.CyclotomicTiltValuation
