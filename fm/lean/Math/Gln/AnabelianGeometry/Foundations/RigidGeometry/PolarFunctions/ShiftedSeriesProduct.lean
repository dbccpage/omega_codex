import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.ShiftedSeries
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace DiscPolarProducts

theorem pi_single_place_difference_apply {B : Type} [Field B] {n : ℕ} {Lt : Fin n → Type} [∀ i, Field (Lt i)] [∀ i, Algebra B (Lt i)] (j0 i : Fin n)
    (P1 P2 : HPlace B (Lt j0)) (W : HPlace B (Lt i)) :
    ((Pi.single j0 (Finsupp.single P1 1 - Finsupp.single P2 1) : ∀ i, HDiv B (Lt i)) i) W =
      if h : j0 = i then (if h ▸ P1 = W then 1 else 0) - (if h ▸ P2 = W then 1 else 0) else 0 := by
  by_cases h : j0 = i
  · subst h
    simp only [Pi.single_eq_same, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, dite_true]
  · rw [dif_neg h, Pi.single_eq_of_ne' h]; rfl

theorem cast_eq_iff {B : Type} [Field B] {n : ℕ} {Lt : Fin n → Type} [∀ i, Field (Lt i)] [∀ i, Algebra B (Lt i)] {a c d : Fin n}
    (h1 : a = c) (h2 : d = c) (x : HPlace B (Lt a)) (y : HPlace B (Lt d)) :
    ((h1 ▸ x : HPlace B (Lt c)) = h2 ▸ y) ↔ ((h1.trans h2.symm) ▸ x : HPlace B (Lt d)) = y := by
  subst h1; subst h2; rfl

theorem lin_eq {B : Type} [NormedField B] (z : B) : BoundedSeriesCancellation.lin z = PowerSeries.X - PowerSeries.C z := by
  simp [BoundedSeriesCancellation.lin, PowerSeries.algebraMap_eq]

theorem ev_X_pow {B : Type} [NormedField B] (z : B) (k : ℕ) : BoundedSeriesCancellation.ev z (PowerSeries.X ^ k) = z ^ k := by
  simp only [BoundedSeriesCancellation.ev, PowerSeries.coeff_X_pow]
  rw [tsum_eq_single k (fun n hn => by simp [hn])]
  simp

theorem bd_X_pow {B : Type} [NormedField B] (k : ℕ) : BoundedSeriesCancellation.Bd (PowerSeries.X ^ k : PowerSeries B) :=
  ⟨1, fun n => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> simp⟩

variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1))

theorem hasPolarOrderLe_pow {x : K} {a : ℕ} (hx : LaurentSeriesAtDisc.HasPolarOrderLe L j x a) (n : ℕ) : LaurentSeriesAtDisc.HasPolarOrderLe L j (x ^ n) (n * a) := by
  induction n with
  | zero => simpa using LaurentSeriesAtDisc.hasPolarOrderLe_one L j
  | succ n ih => rw [pow_succ, show (n + 1) * a = n * a + a by ring]; exact LaurentSeriesAtDisc.hasPolarOrderLe_mul L j ih hx

theorem lam_pow {x : K} {a : ℕ} (hx : LaurentSeriesAtDisc.HasPolarOrderLe L j x a) (n : ℕ) : LaurentSeriesAtDisc.Lam L j (n * a) (x ^ n) = LaurentSeriesAtDisc.Lam L j a x ^ n := by
  induction n with
  | zero => simpa using LaurentSeriesAtDisc.lam_zero_one L j
  | succ n ih =>
    rw [pow_succ, show (n + 1) * a = n * a + a by ring, LaurentSeriesAtDisc.lam_mul L j (hasPolarOrderLe_pow L j hx n) hx, ih, pow_succ]

theorem hasPolarOrderLe_prod {ι : Type} (s : Finset ι) (g : ι → K) (a : ι → ℕ) (h : ∀ i, LaurentSeriesAtDisc.HasPolarOrderLe L j (g i) (a i)) :
    LaurentSeriesAtDisc.HasPolarOrderLe L j (∏ i ∈ s, g i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using LaurentSeriesAtDisc.hasPolarOrderLe_one L j
  | insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb]; exact LaurentSeriesAtDisc.hasPolarOrderLe_mul L j (h b) ih

theorem lam_prod {ι : Type} (s : Finset ι) (g : ι → K) (a : ι → ℕ) (h : ∀ i, LaurentSeriesAtDisc.HasPolarOrderLe L j (g i) (a i)) :
    LaurentSeriesAtDisc.Lam L j (∑ i ∈ s, a i) (∏ i ∈ s, g i) = ∏ i ∈ s, LaurentSeriesAtDisc.Lam L j (a i) (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using LaurentSeriesAtDisc.lam_zero_one L j
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb, LaurentSeriesAtDisc.lam_mul L j (h b) (hasPolarOrderLe_prod L j s g a h), ih, Finset.prod_insert hb]
end DiscPolarProducts
end PadicSections.G.LocalCurveModels
