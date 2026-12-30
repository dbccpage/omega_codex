import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.GaussRingLemmas

noncomputable section

namespace PadicSections
namespace Z

open Polynomial

theorem exists_eq_sum_mul_kummerRoot_pow {F F' : Type*} [Field F] [Field F'] [Algebra F F'] (N : ℕ) (hN : 0 < N)
    (y : F') (f : F) (hy : y ^ N = algebraMap F F' f) (hgen : Algebra.adjoin F {y} = ⊤)
    (z : F') : ∃ a : ℕ → F, z = ∑ t ∈ Finset.range N, algebraMap F F' (a t) * y ^ t := by
  have hz : z ∈ Algebra.adjoin F {y} := hgen ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have hm : (X ^ N - C f).Monic := monic_X_pow_sub_C f hN.ne'
  have hr : aeval y (X ^ N - C f) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]; rw [hy]; exact sub_self _
  have h1 : X ^ N - C f ≠ 1 := by
    intro h; have := congrArg natDegree h; rw [natDegree_X_pow_sub_C, natDegree_one] at this
    omega
  have hd := natDegree_modByMonic_lt p hm h1
  rw [natDegree_X_pow_sub_C] at hd
  refine ⟨fun t => (p %ₘ (X ^ N - C f)).coeff t, ?_⟩
  show aeval y p = _
  rw [← aeval_modByMonic_eq_self_of_root hr, aeval_eq_sum_range' hd]
  simp only [Algebra.smul_def]

theorem valuation_kummer_sum_eq {F F' Fb : Type*} [Field F] [Field F'] [Field Fb] [Algebra F F']
    (A : ValuationSubring F) (res : A →+* Fb) (B : ValuationSubring F')
    (hB : ∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A) (ι : Fb →+* IsLocalRing.ResidueField B)
    (hι : ∀ (a : F) (ha : a ∈ A) (ha' : algebraMap F F' a ∈ B),
      ι (res ⟨a, ha⟩) = IsLocalRing.residue B ⟨algebraMap F F' a, ha'⟩)
    (N : ℕ) (hN : 0 < N) (y : F') (f : F) (hy : y ^ N = algebraMap F F' f) (hf : f ∈ A)
    (hv : A.valuation f = 1) (hirr : Irreducible (X ^ N - C (res ⟨f, hf⟩)))
    (a : ℕ → F) (s : ℕ) (hs : s < N) (has : a s ≠ 0)
    (hmax : ∀ t < N, B.valuation (algebraMap F F' (a t)) ≤ B.valuation (algebraMap F F' (a s))) :
    B.valuation (∑ t ∈ Finset.range N, algebraMap F F' (a t) * y ^ t) =
      B.valuation (algebraMap F F' (a s)) := by
  have hc : algebraMap F F' (a s) ≠ 0 := by simpa using has
  have hcv : B.valuation (algebraMap F F' (a s)) ≠ 0 := by simpa using hc
  have hbA : ∀ t < N, a t / a s ∈ A := fun t ht => by
    rw [← hB, ← B.valuation_le_one_iff, map_div₀, map_div₀]
    exact div_le_one_of_le₀ (hmax t ht) zero_le
  let b : ℕ → A := fun t => if h : t < N then ⟨a t / a s, hbA t h⟩ else 0
  have hb : ∀ t < N, ((b t : A) : F) = a t / a s := fun t ht => by simp [b, ht]
  have hsum : ∑ t ∈ Finset.range N, algebraMap F F' (a t) * y ^ t =
      algebraMap F F' (a s) * ∑ t ∈ Finset.range N, algebraMap F F' (b t) * y ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hb t (Finset.mem_range.1 ht), ← mul_assoc, ← map_mul, mul_div_cancel₀ _ has]
  have hbs : res (b s) ≠ 0 := by
    have : b s = 1 := Subtype.ext (by rw [hb s hs, div_self has]; rfl)
    rw [this, map_one]; exact one_ne_zero
  rw [hsum, map_mul, valuation_sum_mul_pow_eq_one A res B hB ι hι N hN y f hy hf hv hirr b s hs hbs, mul_one]

theorem mem_gaussRing_iff_exists_sum {F F' Fb : Type*} [Field F] [Field F'] [Field Fb] [Algebra F F']
    (A : ValuationSubring F) (res : A →+* Fb) (B : ValuationSubring F')
    (hB : ∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A) (ι : Fb →+* IsLocalRing.ResidueField B)
    (hι : ∀ (a : F) (ha : a ∈ A) (ha' : algebraMap F F' a ∈ B),
      ι (res ⟨a, ha⟩) = IsLocalRing.residue B ⟨algebraMap F F' a, ha'⟩)
    (N : ℕ) (hN : 0 < N) (y : F') (f : F) (hy : y ^ N = algebraMap F F' f) (hf : f ∈ A)
    (hv : A.valuation f = 1) (hirr : Irreducible (X ^ N - C (res ⟨f, hf⟩)))
    (hgen : Algebra.adjoin F {y} = ⊤) (z : F') :
    z ∈ B ↔ ∃ a : ℕ → F, (∀ t, a t ∈ A) ∧
      z = ∑ t ∈ Finset.range N, algebraMap F F' (a t) * y ^ t := by
  have hyB : y ∈ B := (B.valuation_le_one_iff _).1 (valuation_kummerRoot_eq_one A B hB N hN y f hy hf hv).le
  constructor
  · intro hz
    obtain ⟨a, rfl⟩ := exists_eq_sum_mul_kummerRoot_pow N hN y f hy hgen z
    by_cases h0 : ∀ t < N, a t = 0
    · refine ⟨fun _ => 0, fun _ => A.zero_mem, ?_⟩
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [h0 t (Finset.mem_range.1 ht)]
    · push_neg at h0
      obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.range N)
        (fun t => B.valuation (algebraMap F F' (a t))) ⟨0, Finset.mem_range.2 hN⟩
      have hs' := Finset.mem_range.1 hs
      have has : a s ≠ 0 := by
        intro has
        obtain ⟨t, ht, hat⟩ := h0
        have := hmax t (Finset.mem_range.2 ht)
        rw [has, map_zero, map_zero] at this
        exact hat (by simpa using le_antisymm this zero_le)
      have hmax' : ∀ t < N, B.valuation (algebraMap F F' (a t)) ≤
          B.valuation (algebraMap F F' (a s)) := fun t ht => hmax t (Finset.mem_range.2 ht)
      have hc := valuation_kummer_sum_eq A res B hB ι hι N hN y f hy hf hv hirr a s hs' has hmax'
      have hz1 := (B.valuation_le_one_iff _).2 hz
      rw [hc] at hz1
      refine ⟨fun t => if t < N then a t else 0, fun t => ?_, ?_⟩
      · by_cases ht : t < N
        · dsimp only; rw [if_pos ht, ← hB, ← B.valuation_le_one_iff]; exact (hmax' t ht).trans hz1
        · dsimp only; rw [if_neg ht]; exact A.zero_mem
      · refine Finset.sum_congr rfl fun t ht => ?_
        dsimp only; rw [if_pos (Finset.mem_range.1 ht)]
  · rintro ⟨a, ha, rfl⟩
    exact sum_mem fun t _ => mul_mem ((hB _).2 (ha t)) (pow_mem hyB t)

end Z
end PadicSections
