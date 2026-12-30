import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Polynomial
def realSquareRootsField (k : Type) [Field k] [Algebra k ℝ] : IntermediateField k ℝ := IntermediateField.adjoin k {x | ∃ c : k, x ^ 2 = algebraMap k ℝ c}
theorem ms2_gal (k : Type) [Field k] [CharZero k] [Algebra k ℝ] : IsGalois k (realSquareRootsField k) := by
  have key : ∀ x ∈ {x | ∃ c : k, x ^ 2 = algebraMap k ℝ c}, IsIntegral k x ∧ ((minpoly k x).map (algebraMap k (realSquareRootsField k))).Splits := by
    rintro x ⟨c, hc⟩
    have m := monic_X_pow_sub_C c two_ne_zero
    have r : aeval x (X ^ 2 - C c) = 0 := by simp [hc]
    let y : realSquareRootsField k := ⟨x, IntermediateField.subset_adjoin _ _ ⟨c, hc⟩⟩
    have e : (X ^ 2 - C c).map (algebraMap k (realSquareRootsField k)) = (X - C y) * (X - C (-y)) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, show algebraMap k (realSquareRootsField k) c = y ^ 2 from Subtype.ext hc.symm, C_neg, C_pow]; ring
    exact ⟨⟨_, m, r⟩, Splits.of_dvd (e ▸ (Splits.X_sub_C _).mul (Splits.X_sub_C _)) (m.map _).ne_zero (Polynomial.map_dvd _ (minpoly.dvd k x r))⟩
  have : Algebra.IsAlgebraic k (realSquareRootsField k) := IntermediateField.isAlgebraic_adjoin fun x h => (key x h).1
  have : Normal k (realSquareRootsField k) := ⟨fun x => by
    rw [IntermediateField.minpoly_eq]
    exact IntermediateField.splits_of_mem_adjoin k ℝ key x.2⟩
  exact ⟨⟩
theorem ms2_inf : ¬ FiniteDimensional ℚ (realSquareRootsField ℚ) := fun _ => by
  have : IsGalois ℚ (realSquareRootsField ℚ) := ms2_gal ℚ
  let r (n : ℕ) : realSquareRootsField ℚ := ⟨√n, IntermediateField.subset_adjoin _ _ ⟨n, by simp⟩⟩
  have r2 : ∀ n, r n ^ 2 = n := fun n => Subtype.ext (by simp [r])
  have sg : ∀ (σ : Gal(realSquareRootsField ℚ/ℚ)) n, σ (r n) = r n ∨ σ (r n) = -r n := fun σ n => sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, r2, map_natCast])
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, n, e⟩ := Finite.exists_ne_map_eq_of_infinite fun (p : Nat.Primes) (σ : Gal(realSquareRootsField ℚ/ℚ)) => σ (r p) = r p
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (r p * r q)).2 fun σ => by
    have : σ (r p) = r p ↔ σ (r q) = r q := iff_of_eq (congrFun e σ)
    by_cases h : σ (r p) = r p
    · rw [map_mul, h, this.1 h]
    · rw [map_mul, (sg σ p).resolve_left h, (sg σ q).resolve_left (mt this.2 h), neg_mul_neg]
  refine irrational_sqrt_natCast_iff.2 (fun ⟨t, ht⟩ => n (Subtype.ext ?_) : ¬ IsSquare (p * q)) ⟨c, by simpa [r] using congrArg Subtype.val hc⟩
  have := (or_self_iff.1 ((Nat.Prime.dvd_mul hp).1 (ht ▸ dvd_mul_right p q)))
  exact (Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.dvd_of_mul_dvd_mul_left hp.pos (ht ▸ mul_dvd_mul this this))
theorem ms2_holds : MS2 := fun p hp p2 => by
  refine ⟨fun h => (subPadicGaloisExamples_holds p hp.out p2).1 fun q _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C A e _ _ _ _ φ j a b c d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 u _ _ =>
    h q P K Ω Ω' E L L' C A e φ j a b ⟨K, _, _, inferInstance, c⟩ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 u,
    realSquareRootsField ℚ, realSquareRootsField (realSquareRootsField ℚ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ms2_gal ℚ, ms2_gal _, ⟨X ^ 2 + C 1, by simp only [natDegree_X_pow_add_C]; decide, fun s => ?_⟩, fun F hF g => ms2_inf ?_⟩
  · rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C] at s
    obtain ⟨x, hx⟩ := s.exists_eval_eq_zero (by rw [degree_X_pow_add_C two_pos]; decide)
    have : x.1 ^ 2 + 1 = 0 := by simpa using congrArg Subtype.val hx
    nlinarith [sq_nonneg x.1]
  let i := algebraMap (realSquareRootsField ℚ) (realSquareRootsField (realSquareRootsField ℚ))
  have le : ∀ (σ : Gal(realSquareRootsField (realSquareRootsField ℚ)/F)) a, (i a).1 ≤ (σ (i a)).1 := fun σ a => not_lt.1 fun h => by
    obtain ⟨t, u, v⟩ := exists_rat_btwn h
    have e : √((i a).1 - t) ^ 2 = (i a).1 - t := Real.sq_sqrt (sub_pos.2 v).le
    let y : realSquareRootsField (realSquareRootsField ℚ) := ⟨_, IntermediateField.subset_adjoin _ _ ⟨a - t, e.trans (by rw [map_sub, map_ratCast]; rfl)⟩⟩
    have : σ y ^ 2 = σ (i a) - t := by rw [← map_pow, show y ^ 2 = i a - t from Subtype.ext (by simpa using e), map_sub, map_ratCast]
    have : (σ y).1 ^ 2 = (σ (i a)).1 - t := by simpa using congrArg Subtype.val this
    nlinarith [sq_nonneg (σ y).1]
  have m : ∀ a, i a ∈ F := fun a => by
    obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (i a)).2 fun σ =>
      Subtype.ext (le_antisymm (by simpa using le σ (-a)) (le σ a))
    exact hc ▸ c.2
  exact FiniteDimensional.of_injective (i.codRestrict F m).toRatAlgHom.toLinearMap (i.codRestrict F m).injective
end ProPGrothendieck.HyperbolicCurves
