import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem finite_places_notMem_deg_dvd (hF : DivisorPlaceFiniteness ka K) (S : Finset (B.HPlace ka K)) (m : ℕ) (hm : 1 ≤ m) :
    {x : B.HPlace ka K | x ∉ S ∧ x.deg ∣ m}.Finite := by
  obtain ⟨-, -, C, hC⟩ := hF
  refine (Set.Finite.biUnion (Finset.range (m + 1)).finite_toSet
    (t := fun n => {v : B.HPlace ka K | v.deg = n}) fun n _ => (hC n).1).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio, exists_prop]
  exact ⟨x.deg, Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hx.2), rfl⟩

theorem tS_eq_sum_toFinset {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (y : HE.GK K → R) (ch : Ide ka K →* Rˣ) (m : ℕ)
    (hs : {x : B.HPlace ka K | x ∉ S ∧ x.deg ∣ m}.Finite) :
    tS pi S y ch m = ∑ x ∈ hs.toFinset,
      (x.deg : R) * (ch (piE pi (Finsupp.single x 1)) : R) ^ (m / x.deg) * y (frX x ^ (m / x.deg)) :=
  finsum_mem_eq_finite_toFinset_sum _ hs

theorem tS_sum_mul {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (ch : Ide ka K →* Rˣ) (m : ℕ) (hs : {x : B.HPlace ka K | x ∉ S ∧ x.deg ∣ m}.Finite)
    {n : ℕ} (c : Fin n → R) (Y : Fin n → HE.GK K → R) :
    tS pi S (fun g => ∑ i, c i * Y i g) ch m = ∑ i, c i * tS pi S (Y i) ch m := by
  simp only [tS_eq_sum_toFinset pi S _ ch m hs, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

theorem tS_sub {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (ch : Ide ka K →* Rˣ) (m : ℕ) (hs : {x : B.HPlace ka K | x ∉ S ∧ x.deg ∣ m}.Finite)
    (y1 y2 : HE.GK K → R) :
    tS pi S y1 ch m - tS pi S y2 ch m = tS pi S (fun g => y1 g - y2 g) ch m := by
  simp only [tS_eq_sum_toFinset pi S _ ch m hs, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem norm_sum_le_of_forall_le_ultrametric {F : Type} [NormedField F] [IsUltrametricDist F] {ι : Type} (s : Finset ι)
    (f : ι → F) (e : ℝ) (he : 0 ≤ e) (h : ∀ i ∈ s, ‖f i‖ ≤ e) : ‖∑ i ∈ s, f i‖ ≤ e := by
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_units_eq_one_of_pow_eq_one {F : Type} [NormedField F] (u : Fˣ) (n : ℕ) (hn : 0 < n) (h : u ^ n = 1) :
    ‖(u : F)‖ = 1 := by
  have : ‖(u : F)‖ ^ n = 1 := by rw [← norm_pow, ← Units.val_pow_eq_pow_val, h]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp this

theorem norm_tS_le₂ {F : Type} [NormedField F] [IsUltrametricDist F] (pi : B.HPlace ka K → Kˣ)
    (S : Finset (B.HPlace ka K)) (ch : Ide ka K →* Fˣ) (hch : ∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1)
    (m : ℕ) (hs : {x : B.HPlace ka K | x ∉ S ∧ x.deg ∣ m}.Finite)
    (y : HE.GK K → F) (e : ℝ) (he : 0 ≤ e) (hy : ∀ g, ‖y g‖ ≤ e) : ‖tS pi S y ch m‖ ≤ e := by
  rw [tS_eq_sum_toFinset pi S y ch m hs]
  obtain ⟨n, hn, hchn⟩ := hch
  refine norm_sum_le_of_forall_le_ultrametric _ _ e he fun x _ => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_units_eq_one_of_pow_eq_one _ n hn (hchn _), one_pow, mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F _)).trans
    (hy _)

end FunctionFieldLFunctionRoots
end G
end PadicSections
