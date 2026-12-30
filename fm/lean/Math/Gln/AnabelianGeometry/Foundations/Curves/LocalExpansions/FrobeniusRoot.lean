import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.EvaluationRingHom
import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.Uniqueness
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace FrobeniusRoot

open FunctionFieldLFunctionRoots EvaluationRingHom

theorem nn_iff {R : Type} [CommRing R] (x : HahnSeries ℚ R) : (∀ r : ℚ, r < 0 → x.coeff r = 0) ↔ 0 ≤ x.orderTop := by
  constructor
  · intro hneg
    by_cases hx : x = 0
    · simp [hx]
    rw [HahnSeries.orderTop_of_ne_zero hx]
    exact WithTop.coe_le_coe.2 (not_lt.1 fun h => (x.isWF_support.min_mem (HahnSeries.support_nonempty_iff.2 hx)) (hneg _ h))
  · intro h r hr
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hr) h)

theorem nn_pow {R : Type} [CommRing R] (x : HahnSeries ℚ R) (n : ℕ) (hx : ∀ r : ℚ, r < 0 → x.coeff r = 0) :
    ∀ r : ℚ, r < 0 → (x ^ n).coeff r = 0 := by
  rw [nn_iff] at hx ⊢
  exact le_trans (nsmul_nonneg hx n) HahnSeries.orderTop_nsmul_le_orderTop_pow

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

theorem thR_single {a : ℚ} (ha : 0 < a) : thR (R := R) ha (HahnSeries.single (1 : ℚ) (1 : k)) = HahnSeries.single a⁻¹ 1 := by
  ext r
  rw [thR_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  have : a * r = 1 ↔ r = a⁻¹ := by
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp
  by_cases h : r = a⁻¹
  · rw [if_pos (this.2 h), if_pos h, map_one]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, map_zero]

theorem thR_C {a : ℚ} (ha : 0 < a) (x : k) : thR (R := R) ha (HahnSeries.C x) = HahnSeries.C (algebraMap k R x) := by
  ext r
  rw [thR_coeff, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_single]
  have : a * r = 0 ↔ r = 0 := by
    constructor
    · intro h; rcases mul_eq_zero.1 h with h | h
      · exact absurd h ha.ne'
      · exact h
    · intro h; rw [h, mul_zero]
  by_cases h : r = 0
  · rw [if_pos (this.2 h), if_pos h]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, map_zero]

theorem thR_coeff_of_neg {a : ℚ} (ha : 0 < a) (x : HahnSeries ℚ k) (hx : ∀ r : ℚ, r < 0 → x.coeff r = 0) :
    ∀ r : ℚ, r < 0 → (thR (R := R) ha x).coeff r = 0 := by
  intro r hr
  rw [thR_coeff, hx _ (mul_neg_of_pos_of_neg ha hr), map_zero]

theorem th_frob {ka K : Type} [Field ka] [Fintype ka] [Field K] [Algebra ka K] [Algebra ka k]
    (p f : ℕ) [Fact p.Prime] [CharP k p] (hq : Fintype.card ka = p ^ f)
    (T : UnitRootTestData ka K k) (p' b : ℕ) (hT : T.IsBoundedTestData p' b) (l : ℕ) (ha : 0 < ((p : ℚ) ^ f) ^ l) (w : K) :
    (thR (R := R) ha (T.θ w)) ^ (p ^ (f * l)) = thR (R := R) one_pos (T.θ w) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim (α := HahnSeries ℚ R) _ _
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP (HahnSeries ℚ R) p := charP_of_injective_ringHom (f := (HahnSeries.C : R →+* HahnSeries ℚ R)) HahnSeries.C_injective p
  let _ : Algebra ka R := ((algebraMap k R).comp (algebraMap ka k)).toAlgebra
  have halg : ∀ c : ka, algebraMap ka R c = algebraMap k R (algebraMap ka k c) := fun c => rfl
  have hF := hT.1
  have hdeg := (hT.2.2.2.2.2.1 T.z (Finset.mem_insert_of_mem hT.2.2.2.1)).1
  have hθπ := hT.2.2.2.2.2.2.1
  have hθc := hT.2.2.2.2.2.2.2.1
  have hord := hT.2.2.2.2.2.2.2.2.1
  have hπ := hT.2.2.1 T.z
  have hπ0 : (T.pi T.z : K) ≠ 0 := Units.ne_zero _
  have hd : ∀ w : K, w ≠ 0 → ∃ m : ℤ, T.z.1.valuation w = T.z.1.valuation (T.pi T.z : K) ^ m := fun w hw => by
    obtain ⟨D, hD⟩ := (base_holds ka K hF).2.2.2.2.1 w hw
    exact ⟨D T.z, hD T.z _ hπ⟩
  let ψ₁ : K →+* HahnSeries ℚ R := (iterateFrobenius (HahnSeries ℚ R) p (f * l)).comp ((thR ha).comp T.θ)
  let ψ₂ : K →+* HahnSeries ℚ R := (thR one_pos).comp T.θ
  have hnn : ∀ w ∈ T.z.1, ∀ r : ℚ, r < 0 → (T.θ w).coeff r = 0 := fun w hw => (nn_iff _).2 (hord w hw)
  have hapow : (((p : ℚ) ^ f) ^ l) = ((p ^ (f * l) : ℕ) : ℚ) := by push_cast; rw [pow_mul]
  have heq := Uniqueness₃.eq_all (S := R) T.z hdeg _ hπ hπ0 hd ψ₁ ψ₂ ?_ ?_ ?_ ?_ ?_ ?_
  · exact congrArg (fun φ => φ w) heq
  · change (thR ha (T.θ _)) ^ (p ^ (f * l)) = _
    rw [hθπ, thR_single, HahnSeries.single_pow, one_pow]
    congr 1
    rw [nsmul_eq_mul, ← hapow, mul_inv_cancel₀ ha.ne']
  · change thR one_pos (T.θ _) = _
    rw [hθπ, thR_single, inv_one]
  · intro c
    change (thR ha (T.θ _)) ^ (p ^ (f * l)) = _
    rw [hθc, thR_C, ← map_pow, ← map_pow, halg]
    congr 2
    rw [pow_mul, ← hq, ← map_pow, FiniteField.pow_card_pow]
  · intro c
    change thR one_pos (T.θ _) = _
    rw [hθc, thR_C, halg]
  · intro w hw
    exact nn_pow _ _ (thR_coeff_of_neg ha _ (hnn w hw))
  · intro w hw
    exact thR_coeff_of_neg one_pos _ (hnn w hw)

end FrobeniusRoot
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
