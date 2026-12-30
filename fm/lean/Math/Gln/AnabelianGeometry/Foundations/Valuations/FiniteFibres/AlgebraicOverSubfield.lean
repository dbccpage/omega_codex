import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.CoordinateStatements

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem map_ratFunc_mem_of_X_mem_of_C_mem {F' A : Type} [Field F'] [Field A] (f : RatFunc F' →+* A)
    (T : Subfield A) (hX : f RatFunc.X ∈ T) (hc : ∀ c : F', f (RatFunc.C c) ∈ T) (x : RatFunc F') :
    f x ∈ T := by
  have polarization_condition : ∀ q : F'[X], f (algebraMap F'[X] (RatFunc F') q) ∈ T := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [RatFunc.algebraMap_C]; exact hc a
    | add q r hq hr => rw [map_add, map_add]; exact T.add_mem hq hr
    | monomial n a _ =>
      rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow]
      exact T.mul_mem (hc a) (T.pow_mem hX _)
  rw [← RatFunc.num_div_denom x, map_div₀]
  exact T.div_mem (polarization_condition _) (polarization_condition _)

theorem isAlgebraic_of_pow_eq_self {R A : Type} [Field R] [Field A] [Algebra R A] {m : ℕ} (hm : 1 < m)
    {y : A} (hy : y ^ m = y) : IsAlgebraic R y :=
  ⟨X ^ m - X, FiniteField.X_pow_card_sub_X_ne_zero R hm, by simp [hy]⟩

theorem mem_subfield_of_moebius_image_mem {A : Type} [Field A] (T : Subfield A) {a b c d z w : A}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (hw : w ∈ T) (had : a * d ≠ b * c)
    (hz : w = (a * z + b) / (c * z + d)) : z ∈ T := by
  by_cases h1 : c * z + d = 0
  · have hc0 : c ≠ 0 := by
      rintro rfl
      apply had
      have : d = 0 := by simpa using h1
      simp [this]
    have : z = -d / c := by field_simp; linear_combination h1
    rw [this]; exact T.div_mem (T.neg_mem hd) hc
  · have h2 : w * (c * z + d) = a * z + b := by rw [hz]; exact div_mul_cancel₀ _ h1
    by_cases h3 : c * w - a = 0
    · exfalso; apply had
      have hb' : b = d * w := by linear_combination -h2 + z * h3
      have ha' : a = c * w := by linear_combination -h3
      rw [ha', hb']; ring
    · have : z = (b - d * w) / (c * w - a) := by
        rw [eq_div_iff h3]; linear_combination h2
      rw [this]
      exact T.div_mem (T.sub_mem hb (T.mul_mem hd hw)) (T.sub_mem (T.mul_mem hc hw) ha)

theorem isAlgebraic_of_coeff_mem_intermediateField {R A : Type} [Field R] [Field A] [Algebra R A]
    (L : IntermediateField R A) (q : A[X]) (hq : q ≠ 0) (hc : ∀ n, q.coeff n ∈ L) (y : A)
    (hy : q.eval y = 0) : IsAlgebraic L y := by
  obtain ⟨r, hr⟩ := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap L A) q).2
    (fun n => ⟨⟨_, hc n⟩, rfl⟩)
  refine ⟨r, ?_, ?_⟩
  · rintro rfl; apply hq; rw [← hr]; simp
  · rw [aeval_def, eval₂_eq_eval_map, ← coe_mapRingHom, hr]; exact hy

end G
end PadicSections
