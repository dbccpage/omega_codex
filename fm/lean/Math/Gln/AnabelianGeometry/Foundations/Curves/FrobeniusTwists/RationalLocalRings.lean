import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G
namespace RatFuncLocalRingPlace

open Polynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def locSet (u : K) (a : k) : Set K :=
  {f | ∃ g h : k[X], h.eval a ≠ 0 ∧ f = aeval u g / aeval u h}

def inM (V : ValuationSubring K) (x : K) : Prop := x ∈ V ∧ (x ≠ 0 → x⁻¹ ∉ V)

theorem aeval_ne {u : K} (hu : Transcendental k u) {h : k[X]} (hh : h ≠ 0) : aeval u h ≠ 0 :=
  fun h0 => hu ⟨h, hh, h0⟩

theorem ne_of_eval {h : k[X]} {a : k} (hh : h.eval a ≠ 0) : h ≠ 0 := by
  rintro rfl; simp at hh

theorem sub_ne {u : K} (hu : Transcendental k u) (a : k) : u - algebraMap k K a ≠ 0 := by
  have := aeval_ne hu (X_sub_C_ne_zero a)
  simpa using this

theorem aeval_X_sub (u : K) (a : k) : aeval u (X - C a) = u - algebraMap k K a := by simp

theorem decomp (u : K) (a : k) {g h : k[X]} (hg : g ≠ 0) (hh : h ≠ 0) :
    ∃ (m n : ℕ) (g1 h1 : k[X]), g1.eval a ≠ 0 ∧ h1.eval a ≠ 0 ∧
      aeval u g / aeval u h = (u - algebraMap k K a) ^ m * aeval u g1 /
        ((u - algebraMap k K a) ^ n * aeval u h1) := by
  obtain ⟨g1, hg1, hg2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg a
  obtain ⟨h1, hh1, hh2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h hh a
  refine ⟨g.rootMultiplicity a, h.rootMultiplicity a, g1, h1, ?_, ?_, ?_⟩
  · intro e; exact hg2 (dvd_iff_isRoot.2 e)
  · intro e; exact hh2 (dvd_iff_isRoot.2 e)
  · conv_lhs => rw [hg1, hh1]
    simp only [map_mul, map_pow, aeval_X_sub]

theorem mem_of_le {u : K} (hu : Transcendental k u) (a : k) {m n : ℕ} (hnm : n ≤ m) {g1 h1 : k[X]}
    (hh1 : h1.eval a ≠ 0) :
    (u - algebraMap k K a) ^ m * aeval u g1 / ((u - algebraMap k K a) ^ n * aeval u h1) ∈
      locSet u a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine ⟨(X - C a) ^ d * g1, h1, hh1, ?_⟩
  have h0 := sub_ne hu a
  have h1' := aeval_ne hu (ne_of_eval hh1)
  simp only [map_mul, map_pow, aeval_X_sub]
  field_simp
  ring

theorem locSet_add {u : K} (hu : Transcendental k u) {a : k} {x y : K} (hx : x ∈ locSet u a)
    (hy : y ∈ locSet u a) : x + y ∈ locSet u a := by
  obtain ⟨g, h, hh, rfl⟩ := hx
  obtain ⟨g', h', hh', rfl⟩ := hy
  refine ⟨g * h' + g' * h, h * h', by simp [hh, hh'], ?_⟩
  have e1 := aeval_ne hu (ne_of_eval hh)
  have e2 := aeval_ne hu (ne_of_eval hh')
  simp only [map_mul, map_add]
  field_simp

theorem locSet_mul {u : K} {a : k} {x y : K} (hx : x ∈ locSet u a)
    (hy : y ∈ locSet u a) : x * y ∈ locSet u a := by
  obtain ⟨g, h, hh, rfl⟩ := hx
  obtain ⟨g', h', hh', rfl⟩ := hy
  refine ⟨g * g', h * h', by simp [hh, hh'], ?_⟩
  simp only [map_mul]
  rw [div_mul_div_comm]

theorem locSet_neg {u : K} {a : k} {x : K} (hx : x ∈ locSet u a) : -x ∈ locSet u a := by
  obtain ⟨g, h, hh, rfl⟩ := hx
  exact ⟨-g, h, hh, by simp [neg_div]⟩

theorem locSet_const (u : K) (a c : k) : algebraMap k K c ∈ locSet u a :=
  ⟨C c, 1, by simp, by simp⟩

theorem locSet_self (u : K) (a : k) : u ∈ locSet u a :=
  ⟨X, 1, by simp, by simp⟩

theorem locSet_or_inv {u : K} (hu : Transcendental k u) (a : k)
    (hgen : ∀ f : K, ∃ g h : k[X], f = aeval u g / aeval u h) (f : K) :
    f ∈ locSet u a ∨ f⁻¹ ∈ locSet u a := by
  by_cases hf : f = 0
  · left; subst hf; simpa using locSet_const u a 0
  obtain ⟨g, h, rfl⟩ := hgen f
  have hg : g ≠ 0 := by rintro rfl; simp at hf
  have hh : h ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨m, n, g1, h1, hg1, hh1, e⟩ := decomp u a hg hh
  rw [e]
  rcases le_total n m with hnm | hmn
  · exact Or.inl (mem_of_le hu a hnm hh1)
  · right
    rw [inv_div]
    exact mem_of_le hu a hmn hg1

theorem inv_not_mem {u : K} (hu : Transcendental k u) (a : k) :
    (u - algebraMap k K a)⁻¹ ∉ locSet u a := by
  rintro ⟨g, h, hh, e⟩
  have h0 := sub_ne hu a
  have e1 := aeval_ne hu (ne_of_eval hh)
  have e2 : aeval u (h - (X - C a) * g) = 0 := by
    rw [map_sub, map_mul, aeval_X_sub]
    field_simp at e
    linear_combination e
  have e3 : h - (X - C a) * g = 0 := by
    by_contra hne; exact hu ⟨_, hne, e2⟩
  have e4 : h = (X - C a) * g := sub_eq_zero.1 e3
  apply hh; rw [e4]; simp

def loc {u : K} (hu : Transcendental k u) (a : k)
    (hgen : ∀ f : K, ∃ g h : k[X], f = aeval u g / aeval u h) : ValuationSubring K where
  carrier := locSet u a
  mul_mem' := locSet_mul
  one_mem' := by simpa using locSet_const u a 1
  add_mem' := locSet_add hu
  zero_mem' := by simpa using locSet_const u a 0
  neg_mem' := locSet_neg
  mem_or_inv_mem' := locSet_or_inv hu a hgen

def place {u : K} (hu : Transcendental k u) (a : k)
    (hgen : ∀ f : K, ∃ g h : k[X], f = aeval u g / aeval u h) : B.HPlace k K :=
  ⟨loc hu a hgen, fun c => locSet_const u a c, fun htop => inv_not_mem hu a (by
    change _ ∈ loc hu a hgen; rw [htop]; exact ValuationSubring.mem_top _)⟩

theorem mem_place {u : K} (hu : Transcendental k u) (a : k)
    (hgen : ∀ f : K, ∃ g h : k[X], f = aeval u g / aeval u h) (f : K) :
    f ∈ (place hu a hgen).1 ↔ f ∈ locSet u a := Iff.rfl

theorem sub_algebraMap_mem_maximalIdeal_place {u : K} (hu : Transcendental k u) (a : k)
    (hgen : ∀ f : K, ∃ g h : k[X], f = aeval u g / aeval u h) :
    inM (place hu a hgen).1 (u - algebraMap k K a) :=
  ⟨⟨X - C a, 1, by simp, by simp⟩, fun _ => inv_not_mem hu a⟩

end RatFuncLocalRingPlace
end G
end PadicSections
