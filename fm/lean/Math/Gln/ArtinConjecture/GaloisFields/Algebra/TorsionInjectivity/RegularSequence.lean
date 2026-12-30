import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.AlgebraMap

set_option autoImplicit false
open Polynomial

namespace ArtinGaloisProofs.TorsionRegularSequence

instance neZeroPow (p : ℕ) [Fact p.Prime] (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [CommRing Q] [Algebra (Polynomial ℤ_[p]) Q]

theorem L1 (H2 : ∀ q : Q, (p : Q) * q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q) →
      q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q)) :
    ∀ (j : ℕ) (q : Q), (p : Q) ^ j * q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q) →
      q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q) := by
  intro j
  induction j with
  | zero => intro q h; simpa using h
  | succ j ih =>
    intro q h
    apply ih q
    apply H2
    rw [show (p : Q) * ((p : Q) ^ j * q) = (p : Q) ^ (j + 1) * q by ring]
    exact h

theorem L2a (H3 : ∀ q : Q, (∃ (a : Q) (r : Polynomial ℤ_[p]),
        algebraMap (Polynomial ℤ_[p]) Q Polynomial.X * q = (p : Q) * a + algebraMap _ Q r) →
      ∃ (a : Q) (r : Polynomial ℤ_[p]), q = (p : Q) * a + algebraMap _ Q r) :
    ∀ (j : ℕ) (q : Q), (∃ (a : Q) (r : Polynomial ℤ_[p]),
        algebraMap (Polynomial ℤ_[p]) Q X ^ j * q = (p : Q) * a + algebraMap _ Q r) →
      ∃ (a : Q) (r : Polynomial ℤ_[p]), q = (p : Q) * a + algebraMap _ Q r := by
  intro j
  induction j with
  | zero => intro q h; simpa using h
  | succ j ih =>
    intro q h
    apply H3
    apply ih
    obtain ⟨a, r, h⟩ := h
    exact ⟨a, r, by rw [← h]; ring⟩

theorem L2 (H2 : ∀ q : Q, (p : Q) * q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q) →
      q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q))
    (H3 : ∀ q : Q, (∃ (a : Q) (r : Polynomial ℤ_[p]),
        algebraMap (Polynomial ℤ_[p]) Q Polynomial.X * q = (p : Q) * a + algebraMap _ Q r) →
      ∃ (a : Q) (r : Polynomial ℤ_[p]), q = (p : Q) * a + algebraMap _ Q r) :
    ∀ (i j : ℕ) (q : Q), (∃ (a : Q) (r : Polynomial ℤ_[p]),
        algebraMap (Polynomial ℤ_[p]) Q X ^ j * q = (p : Q) ^ i * a + algebraMap _ Q r) →
      ∃ (a : Q) (r : Polynomial ℤ_[p]), q = (p : Q) ^ i * a + algebraMap _ Q r := by
  intro i
  induction i with
  | zero => intro j q _; exact ⟨q, 0, by simp⟩
  | succ i ih =>
    intro j q h
    obtain ⟨a, r, h⟩ := h
    obtain ⟨b, s, hb⟩ := L2a H3 j q ⟨(p : Q) ^ i * a, r, by rw [h]; ring⟩
    rw [hb] at h
    obtain ⟨t, ht⟩ := H2 (algebraMap (Polynomial ℤ_[p]) Q X ^ j * b - (p : Q) ^ i * a)
      ⟨r - Polynomial.X ^ j * s, by
        rw [map_sub, map_mul, map_pow]; linear_combination -h⟩
    obtain ⟨c, u, hc⟩ := ih j b ⟨a, t, by rw [ht]; ring⟩
    refine ⟨c, (p : Polynomial ℤ_[p]) * u + s, ?_⟩
    rw [hb, hc, map_add, map_mul, map_natCast]; ring

theorem exists_poly_decomp_of_mem_pow (hinj : Function.Injective (algebraMap (Polynomial ℤ_[p]) Q))
    (H2 : ∀ q : Q, (p : Q) * q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q) →
      q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q))
    (H3 : ∀ q : Q, (∃ (a : Q) (r : Polynomial ℤ_[p]),
        algebraMap (Polynomial ℤ_[p]) Q Polynomial.X * q = (p : Q) * a + algebraMap _ Q r) →
      ∃ (a : Q) (r : Polynomial ℤ_[p]), q = (p : Q) * a + algebraMap _ Q r)
    (k : ℕ) (a : Polynomial ℤ_[p]) (q₁ q₂ : Q)
    (h : algebraMap _ Q a = (p : Q) ^ k * q₁ + algebraMap (Polynomial ℤ_[p]) Q X ^ k * q₂) :
    ∃ r₁ r₂ : Polynomial ℤ_[p], a = (p : Polynomial ℤ_[p]) ^ k * r₁ + X ^ k * r₂ := by
  obtain ⟨s, r, hs⟩ := L2 H2 H3 k k q₂ ⟨-q₁, a, by rw [h]; ring⟩
  obtain ⟨r', hr'⟩ := L1 H2 k (q₁ + algebraMap (Polynomial ℤ_[p]) Q X ^ k * s)
    ⟨a - X ^ k * r, by rw [map_sub, map_mul, map_pow, h, hs]; ring⟩
  refine ⟨r', r, hinj ?_⟩
  simp only [map_add, map_mul, map_pow, map_natCast]
  rw [hr', h, hs]; ring

theorem tors (N : ℕ) [NeZero N] (u : UnitAddCircle) (hu : N • u = 0) :
    ∃ c : ZMod N, ZMod.toAddCircle c = u := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
  have h1 : ((N • r : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_nsmul]; exact hu
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h1
  have hn' : (n : ℝ) = N * r := by simpa [zsmul_eq_mul, nsmul_eq_mul] using hn
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hr : (n : ℝ) / N = r := by rw [hn']; field_simp
  refine ⟨(n : ZMod N), ?_⟩
  rw [ZMod.toAddCircle_intCast, hr]

end
end ArtinGaloisProofs.TorsionRegularSequence
