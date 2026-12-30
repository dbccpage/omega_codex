import Mathlib

namespace PadicSections
namespace G
namespace PermPowerOrbits

theorem stable_pow {X : Type} (ph : Equiv.Perm X) (S : Set X) (hS : ∀ x, ph x ∈ S ↔ x ∈ S)
    {x : X} (hx : x ∈ S) : ∀ i : ℕ, (ph ^ i) x ∈ S := by
  intro i
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hS _).2 ih

theorem pow_apply_pow {X : Type} (ph : Equiv.Perm X) (i j : ℕ) (y : X) :
    (ph ^ i) ((ph ^ j) y) = (ph ^ (i + j)) y := by
  rw [← Equiv.Perm.mul_apply, ← pow_add]

theorem period_pos {X : Type} (ph : Equiv.Perm X) (Y : Set X) (hY : Y.Finite)
    (hS : ∀ x, ph x ∈ Y ↔ x ∈ Y) {y : X} (hy : y ∈ Y) : 0 < Function.minimalPeriod ph y := by
  obtain ⟨m, n, hmn, he⟩ := hY.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (ph ^ n) y)
    (stable_pow ph Y hS hy)
  have h1 : (ph ^ m) ((ph ^ (n - m)) y) = (ph ^ m) y := by
    rw [pow_apply_pow, Nat.add_sub_cancel' hmn.le]; exact he.symm
  have h2 : (ph ^ (n - m)) y = y := (ph ^ m).injective h1
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  refine ⟨n - m, Nat.sub_pos_of_lt hmn, ?_⟩
  show (⇑ph)^[n - m] y = y
  rw [← Equiv.Perm.coe_pow]; exact h2

theorem pow_mod {X : Type} (ph : Equiv.Perm X) (n : ℕ) (y : X) :
    (ph ^ n) y = (ph ^ (n % Function.minimalPeriod ph y)) y := by
  rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq]

theorem period_pow {X : Type} (ph : Equiv.Perm X) (j : ℕ) (y : X)
    (hy : 0 < Function.minimalPeriod ph y) :
    Function.minimalPeriod ph ((ph ^ j) y) = Function.minimalPeriod ph y := by
  rw [Equiv.Perm.coe_pow,
    Function.minimalPeriod_apply_iterate (Function.minimalPeriod_pos_iff_mem_periodicPts.mp hy)]

theorem fixed_iff {X : Type} (ph : Equiv.Perm X) (e : ℕ) (y : X) :
    (ph ^ e) y = y ↔ Function.minimalPeriod ph y ∣ e := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Equiv.Perm.coe_pow]; rfl

theorem pow_mul_fixed {X : Type} (ph : Equiv.Perm X) (f : ℕ) (y : X) (hf : (ph ^ f) y = y) :
    ∀ k : ℕ, (ph ^ (f * k)) y = y := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hf, ih]

theorem prod_periodic_mul {X M : Type} [CommMonoid M] (ph : Equiv.Perm X) (w : X → M) (f : ℕ)
    (y : X) (hf : (ph ^ f) y = y) (k : ℕ) :
    ∏ i ∈ Finset.range (f * k), w ((ph ^ i) y) = (∏ i ∈ Finset.range f, w ((ph ^ i) y)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_comm, ← pow_apply_pow, pow_mul_fixed ph f y hf k]

theorem prod_shift {X K : Type} [Field K] (ph : Equiv.Perm X) (w : X → K) (f : ℕ) (y : X)
    (hf : (ph ^ f) y = y) (hw : ∀ n : ℕ, w ((ph ^ n) y) ≠ 0) (j : ℕ) :
    ∏ i ∈ Finset.range f, w ((ph ^ i) ((ph ^ j) y)) = ∏ i ∈ Finset.range f, w ((ph ^ i) y) := by
  simp only [pow_apply_pow]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have hG : w ((ph ^ (f + j)) y) = w ((ph ^ j) y) := by
      rw [add_comm, ← pow_apply_pow, hf]
    apply mul_right_cancel₀ (hw j)
    have e1 := Finset.prod_range_succ (fun i => w ((ph ^ (i + j)) y)) f
    have e2 := Finset.prod_range_succ' (fun i => w ((ph ^ (i + j)) y)) f
    simp only [zero_add] at e2
    rw [hG] at e1
    rw [← e1, e2]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    exact congrArg (fun n => w ((ph ^ n) y)) (by omega)

noncomputable def orb {X : Type} (ph : Equiv.Perm X) (y : X) : Finset X := by
  classical exact (Finset.range (Function.minimalPeriod ph y)).image (fun i => (ph ^ i) y)

theorem mem_orb {X : Type} (ph : Equiv.Perm X) (y : X) (hy : 0 < Function.minimalPeriod ph y)
    (x : X) : x ∈ orb ph y ↔ ∃ i : ℕ, (ph ^ i) y = x := by
  classical
  unfold orb
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i % Function.minimalPeriod ph y, Finset.mem_range.mpr (Nat.mod_lt _ hy),
      (pow_mod ph i y).symm⟩

theorem orb_stable {X : Type} (ph : Equiv.Perm X) (y : X) (hy : 0 < Function.minimalPeriod ph y)
    (x : X) : ph x ∈ (orb ph y : Set X) ↔ x ∈ (orb ph y : Set X) := by
  simp only [Finset.mem_coe, mem_orb ph y hy]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + Function.minimalPeriod ph y - 1, ph.injective ?_⟩
    have hyf : (ph ^ Function.minimalPeriod ph y) y = y := by
      rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod ph y
    calc ph ((ph ^ (i + Function.minimalPeriod ph y - 1)) y)
        = (ph ^ (i + Function.minimalPeriod ph y - 1 + 1)) y := by
          rw [pow_succ', Equiv.Perm.mul_apply]
      _ = (ph ^ (i + Function.minimalPeriod ph y)) y := by rw [Nat.sub_add_cancel (by omega)]
      _ = (ph ^ i) ((ph ^ Function.minimalPeriod ph y) y) := (pow_apply_pow ph _ _ y).symm
      _ = ph x := by rw [hyf, hi]
  · rintro ⟨i, rfl⟩
    exact ⟨i + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩

theorem orb_injOn {X : Type} (ph : Equiv.Perm X) (y : X) :
    Set.InjOn (fun i : ℕ => (ph ^ i) y) (Finset.range (Function.minimalPeriod ph y) : Set ℕ) := by
  intro i hi j hj h
  have := Function.iterate_injOn_Iio_minimalPeriod (f := ph) (x := y)
    (by simpa using hi : i ∈ Set.Iio _) (by simpa using hj : j ∈ Set.Iio _)
  simp only [Equiv.Perm.coe_pow] at h
  exact this h

theorem card_orb {X : Type} (ph : Equiv.Perm X) (y : X) :
    (orb ph y).card = Function.minimalPeriod ph y := by
  classical
  unfold orb
  rw [Finset.card_image_of_injOn (orb_injOn ph y), Finset.card_range]

theorem prod_orb {X M : Type} [CommMonoid M] (ph : Equiv.Perm X) (y : X) (g : X → M) :
    ∏ x ∈ orb ph y, g x = ∏ i ∈ Finset.range (Function.minimalPeriod ph y), g ((ph ^ i) y) := by
  classical
  unfold orb
  rw [Finset.prod_image (orb_injOn ph y)]

theorem sum_orb {X M : Type} [AddCommMonoid M] (ph : Equiv.Perm X) (y : X) (g : X → M) :
    ∑ x ∈ orb ph y, g x = ∑ i ∈ Finset.range (Function.minimalPeriod ph y), g ((ph ^ i) y) := by
  classical
  unfold orb
  rw [Finset.sum_image (orb_injOn ph y)]

end PermPowerOrbits
end G
end PadicSections
