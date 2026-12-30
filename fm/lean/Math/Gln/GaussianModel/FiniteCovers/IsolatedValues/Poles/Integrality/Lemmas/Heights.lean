import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Lemmas.DenominatorCharacters
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

noncomputable section
namespace FiniteCoverTheory.Isolation
open Set Real Filter NumberField Chars

variable (E : Subfield ℝ) [NumberField E]

open Classical in
def height (g : ℝ) : ℝ := if h : g ∈ E then log (den g * max 1 (⨆ i, |((NumberField.integralBasis E).repr ⟨g, h⟩ i : ℝ)|)) else 0

theorem den_pos {E : Subfield ℝ} [NumberField E] {g : ℝ} (h : g ∈ E) : 0 < den g :=
  den_pos_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨g, h⟩ : E)).algHom E.subtype.toRatAlgHom)

theorem log_den_le {E : Subfield ℝ} [NumberField E] {g : ℝ} (h : g ∈ E) : log (den g) ≤ height E g := by
  rw [height, dite_eq_left h]
  exact log_le_log (mod_cast den_pos h) (le_mul_of_one_le_right (by positivity) (le_max_left ..))

namespace Chars

abbrev Index := Module.Free.ChooseBasisIndex ℤ (𝓞 E)

def base (i : Index E) : ℝ := integralBasis E i

variable {E} {g : ℝ}

theorem exp_height (h : g ∈ E) : exp (height E g) = den g * max 1 (⨆ i, |((integralBasis E).repr ⟨g, h⟩ i : ℝ)|) := by
  have := den_pos h
  rw [height, dite_eq_left h, exp_log (by positivity)]

theorem den_le (h : g ∈ E) : den g ≤ exp (height E g) := le_exp_of_log_le (log_den_le h)

theorem height_nonneg (h : g ∈ E) : 0 ≤ height E g := (log_natCast_nonneg _).trans (log_den_le h)

theorem exp_height_le (h : g ∈ E) {M : ℝ} (one : 1 ≤ M) (l : ∀ i, |((integralBasis E).repr ⟨g, h⟩ i : ℝ)| ≤ M) : exp (height E g) ≤ den g * M := by
  grw [exp_height h, max_le one (Real.iSup_le l (by linarith))]

theorem exists_coords (h : g ∈ E) : ∃ c : Index E → ℤ, den g * g = ∑ i, c i * base E i ∧ ∀ i, |(c i : ℝ)| ≤ exp (height E g) := by
  let y : E := den g • ⟨g, h⟩
  let x : 𝓞 E := ⟨y, (isIntegral_algHom_iff E.subtype.toIntAlgHom Subtype.val_injective).1 (by simpa [y] using isIntegral_den g)⟩
  have k (j) : (integralBasis E).repr y j = (RingOfIntegers.basis E).repr x j := integralBasis_repr_apply E x j
  refine ⟨(RingOfIntegers.basis E).repr x, Eq.trans (b := y.1) (by simp [y]) ?_, fun i => ?_⟩
  · simpa [k, Rat.smul_def, base] using congrArg E.subtype ((integralBasis E).sum_repr y).symm
  · rw [← Rat.cast_intCast, ← k, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, exp_height h, Rat.cast_mul, Rat.cast_natCast, abs_mul, Nat.abs_cast]
    gcongr
    exact le_max_of_le_right (Finite.le_ciSup_of_le i le_rfl)

theorem repr_eq {x : E} {c : Index E → ℚ} (h : x = ∑ i, c i * base E i) : (integralBasis E).repr x = c := by
  rw [show x = ∑ i, c i • integralBasis E i from E.subtype.injective (by simpa [Rat.smul_def, base] using h), Module.Basis.repr_sum_self]

theorem isIntegral_sum (c : Index E → ℤ) : IsIntegral ℤ (∑ i, c i * base E i) := .sum _ fun i _ => (isIntegral_int _).mul <| by
  rw [base, integralBasis_apply]
  exact (RingOfIntegers.isIntegral_coe _).map E.subtype.toIntAlgHom

theorem height_le_of_relation (h : g ∈ E) {q : ℤ} {c : Index E → ℤ} {M : ℝ} (z : q ≠ 0) (e : q * g = ∑ i, c i * base E i)
    (a : |(q : ℝ)| ≤ M) (b : ∀ i, |(c i : ℝ)| ≤ M) : exp (height E g) ≤ M := by
  have p : 0 < |(q : ℝ)| := by positivity
  have r := repr_eq (x := ⟨g, h⟩) (c := fun i => c i / q) (by
    simp only [Rat.cast_div, Rat.cast_intCast, div_mul_eq_mul_div, ← Finset.sum_div, ← e]; field_simp)
  have i : IsIntegral ℤ (q * g) := e ▸ isIntegral_sum c
  have d : den g ≤ q.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 z) <| den_dvd_iff.2 <| by
    rcases abs_choice (q : ℝ) with e | e
    · simpa [e] using i
    · simpa [e] using i.neg
  have d : (den g : ℝ) ≤ |(q : ℝ)| := by simpa using (Nat.cast_le (α := ℝ)).2 d
  have := p.trans_le a
  refine (exp_height_le h ((one_le_div p).2 a) fun i => ?_).trans (by grw [d, mul_div_cancel₀ _ p.ne'])
  rw [r]; push_cast; grw [abs_div, b]

theorem height_mul_le (h : g ∈ E) {d : ℕ} (p : 0 < d) : height E (d * g) ≤ log d + height E g := by
  obtain ⟨c, e, l⟩ := exists_coords h
  rw [← exp_le_exp, exp_add, exp_log (by positivity)]
  refine height_le_of_relation (E.mul_mem (natCast_mem E d) h) (q := den g) (c := fun i => d * c i) (mod_cast (den_pos h).ne') ?_ ?_ fun i => ?_ <;> push_cast
  · simp only [mul_assoc, ← Finset.mul_sum, ← e]; ring
  · grw [Nat.abs_cast, den_le h]
    exact le_mul_of_one_le_left (exp_pos _).le (mod_cast p)
  · grw [abs_mul, l, Nat.abs_cast]

variable (E) in
theorem liouville : ∃ C : ℕ, ∀ X ≥ (1 : ℝ), ∀ c : Index E → ℤ, c ≠ 0 → (∀ i, |(c i : ℝ)| ≤ exp X) → exp (-(C * X)) ≤ |∑ i, c i * base E i| := by
  obtain ⟨K, k⟩ := exists_nat_ge (log (∑ i, house (integralBasis E i)))
  refine ⟨(Module.finrank ℚ E - 1) * (1 + K), fun X one c z l => ?_⟩
  let x : 𝓞 E := (RingOfIntegers.basis E).equivFun.symm c
  have e : (x : E) = ∑ i, c i * integralBasis E i := by simp [x, RingOfIntegers.coe_eq_algebraMap]
  have small : house (x : E) ≤ exp (X + K * X) := by
    grw [e, house_sum_le_sum_house, exp_add, ← le_exp_of_log_le (k.trans (le_mul_of_one_le_right K.cast_nonneg one)), Finset.mul_sum]
    gcongr with i
    have := house_nonneg (integralBasis E i)
    grw [house_mul_le, house_intCast, Int.cast_abs, l]
  have big : 1 ≤ ‖Algebra.norm ℚ (x : E)‖ := by
    rw [← Algebra.coe_norm_int, Int.norm_cast_rat, Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 z))
  have := house_nonneg (x : E)
  grw [norm_norm_le_norm_mul_house_pow (x : E) (Complex.ofRealHom.comp E.subtype), small, ← exp_nat_mul] at big
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine big.trans_eq (congrArg₂ _ ((Complex.norm_real _).trans ?_) (by push_cast; ring_nf))
  simp [e, base]

end Chars

theorem norm_conj_le : ∃ C : ℝ, ∀ g ∈ E, ∀ σ : ℂ →+* ℂ, ‖σ (g : ℝ)‖ ≤ exp (height E g + C) := by
  refine ⟨log (∑ i, house (integralBasis E i)), fun g h σ => ?_⟩
  obtain ⟨c, e, l⟩ := exists_coords h
  have : ‖σ g‖ ≤ ‖σ (den g * g : ℝ)‖ := by simpa using le_mul_of_one_le_left (norm_nonneg (σ g)) (Nat.one_le_cast.2 (den_pos h))
  grw [this, e, exp_add, ← le_exp_log, Finset.mul_sum, Complex.ofReal_sum, map_sum, norm_sum_le]
  gcongr with i
  rw [Complex.ofReal_mul, map_mul, norm_mul]
  gcongr
  exacts [by simpa using l i, norm_embedding_le_house _ (σ.comp (Complex.ofRealHom.comp E.subtype))]

theorem height_le : ∃ C : ℝ, ∀ g ∈ E, ∀ H ≥ (0 : ℝ), (∀ σ : ℂ →+* ℂ, ‖σ (g : ℝ)‖ ≤ exp H) → height E g ≤ log (den g) + H + C := by
  let e := (canonicalEmbedding.latticeBasis E).equivFunL.toContinuousLinearMap
  refine ⟨‖e‖, fun g h H p l => ?_⟩
  have small : ‖canonicalEmbedding E ⟨g, h⟩‖ ≤ exp H := (canonicalEmbedding.norm_le_iff _ _).2 fun φ => by
    let f := (Complex.ofRealHom.comp E.subtype).rangeRestrictFieldEquiv
    have := NumberField.of_ringEquiv _ _ f
    obtain ⟨τ, t⟩ := GaussianFoundations.SlidingFunctions.Relations.exists_automorphism (φ.comp f.symm.toRingHom)
    have : τ g = φ ⟨g, h⟩ := (t (f ⟨g, h⟩)).trans (by simp)
    exact this ▸ l τ
  rw [← exp_le_exp, add_assoc, exp_add, exp_log (mod_cast den_pos h)]
  refine exp_height_le h (one_le_exp (by positivity)) fun i => ?_
  refine le_trans (le_of_eq ?_) (((norm_le_pi_norm _ i).trans (e.le_opNorm_of_le small)).trans ?_)
  · simp [e, canonicalEmbedding.integralBasis_repr_apply]
  · rw [exp_add, mul_comm]
    gcongr
    linarith [add_one_le_exp ‖e‖]

def Low (H : ℝ) (V : Set ℝ) : Prop := ∃ D : ℕ, 0 < D ∧ log D ≤ H ∧ ∀ g ∈ V, g ∈ E ∧ den g ∣ D ∧ height E g ≤ H

theorem low_finset {V : Finset ℝ} {H H' : ℝ} (h : ∀ g ∈ V, g ∈ E ∧ height E g ≤ H) (l : V.card * H ≤ H') : Low E H' V := by
  have s : ∑ g ∈ V, height E g ≤ H' := (Finset.sum_le_sum fun g m => (h g m).2).trans (by simpa using l)
  refine ⟨∏ g ∈ V, den g, Finset.prod_pos fun g m => den_pos (h g m).1, le_trans ?_ s, fun g m =>
    ⟨(h g m).1, Finset.dvd_prod_of_mem _ m, (Finset.single_le_sum (fun g m => height_nonneg (h g m).1) m).trans s⟩⟩
  rw [Nat.cast_prod, log_prod fun g m => Nat.cast_ne_zero.2 (den_pos (h g m).1).ne']
  exact Finset.sum_le_sum fun g m => log_den_le (h g m).1

end FiniteCoverTheory.Isolation
