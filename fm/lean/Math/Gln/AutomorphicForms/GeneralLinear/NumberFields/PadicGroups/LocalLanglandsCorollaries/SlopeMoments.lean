import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.SpecialUnitaryMean

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t} {n m m' : ℕ}
namespace WeightLc
variable {φ φ' f : CompletionLanglandsSubgroup t → ℂ} {θ θ' : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)} {σ σ' : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)} {s s' : ℝ}
omit [AdeleTopologyProperties K] in
theorem graded_add (h : Graded φ θ) (h' : Graded φ' θ') : Graded (φ + φ') (θ + θ') :=
  ⟨fun x => (h.1 x).add (h'.1 x), by rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add]), ← h.2, ← h'.2]⟩
theorem graded_unique (hp : PlaceOf t v) (h : Graded φ θ) (h' : Graded φ θ') : θ = θ' := (s_slopes hp).2 h.1 h'.1 (h.2.symm.trans h'.2)
omit [AdeleTopologyProperties K]
theorem graded_single (h : Eff f) (x : ℝ) : Graded (nu x * f) (.single x f) :=
  ⟨fun y => by rw [Finsupp.single_apply]; split_ifs; exacts [h, Cuspidal.eff_zero], by simp⟩
open BoundedParameterInverseRoots (nu_one)
def IsSlopeSquareSum (φ : CompletionLanglandsSubgroup t → ℂ) (s : ℝ) : Prop := ∃ θ, Graded φ θ ∧ spread θ = s
theorem sq_zero : IsSlopeSquareSum (0 : CompletionLanglandsSubgroup t → ℂ) 0 := ⟨0, ⟨fun _ => Cuspidal.eff_zero, by simp⟩, by simp [spread]⟩
theorem sq_add : IsSlopeSquareSum φ s → IsSlopeSquareSum φ' s' → IsSlopeSquareSum (φ + φ') (s + s') := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ =>
  ⟨_, graded_add a a', by rw [← b, ← b']; exact Finsupp.sum_add_index' (by simp) (by simp [mul_add])⟩
theorem sq_single (h : Eff f) (x : ℝ) : IsSlopeSquareSum (nu x * f) (x ^ 2 * (f 1).re) := ⟨_, graded_single h x, by simp [spread]⟩
theorem sq_sum (h : Eff f) (y : ℕ → ℝ) (k : ℕ) : IsSlopeSquareSum (∑ j ∈ Finset.range k, nu (y j) * f) ((∑ j ∈ Finset.range k, y j ^ 2) * (f 1).re) := by
  induction k with
  | zero => simpa using sq_zero
  | succ k i => simpa only [Finset.sum_range_succ, add_mul] using sq_add i (sq_single h _)
theorem squares (y : ℝ) (k : ℕ) : ∑ j ∈ Finset.range k, (y - j) ^ 2 = k * y ^ 2 - y * k * (k - 1) + k * (k - 1) * (2 * k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k i => rw [Finset.sum_range_succ, i]; push_cast; ring
theorem sym_one (k : ℕ) : sym k (1 : CompletionLanglandsSubgroup t) = k + 1 := by simpa using (PartsLc.isChar_sym (t := t) k).map_one
theorem flat_add : flat (σ + σ') = flat σ + flat σ' := Finsupp.sum_add_index' (by simp) (by simp [add_mul])
theorem weight_add : weight (σ + σ') = weight σ + weight σ' := Finsupp.sum_add_index' (by simp) (by simp [mul_add])
theorem flat_one : flat σ 1 = σ.sum fun k f => f 1 * (k + 1) := by simp [flat, Finsupp.sum, nu_one]
theorem parts_one (h : Parts φ σ) : φ 1 = flat σ 1 := by simp [flat_one, h.2, Finsupp.sum, sym_one]
theorem balance (h : Parts φ σ) (g : Graded φ θ) : ∃ s s', IsSlopeSquareSum φ s ∧ IsSlopeSquareSum (flat σ) s' ∧ 12 * s + weight σ = 12 * s' + (flat σ 1).re := by
  obtain ⟨σ', a, b⟩ := PartsLc.induction (M := fun φ σ => ∃ s s', IsSlopeSquareSum φ s ∧ IsSlopeSquareSum (flat σ) s' ∧ 12 * s + weight σ = 12 * s' + (flat σ 1).re) (S := Set.univ) ⟨θ, Set.subset_univ _, g⟩
    ⟨0, 0, sq_zero, sq_zero, by simp [weight, flat]⟩
    (fun _ _ _ _ ⟨_, _, a, b, c⟩ ⟨_, _, a', b', c'⟩ => ⟨_, _, sq_add a a', (congrArg (IsSlopeSquareSum · _) flat_add).mpr (sq_add b b'), by rw [weight_add, flat_add, Pi.add_apply, add_re]; linarith⟩)
    fun x k τ i _ => ⟨_, _, mul_assoc (nu x) τ _ ▸ sq_single (i.1.mul (PartsLc.eff_sym k)) x, by
      convert sq_sum i.1 (fun j => x + k / 2 - j) (k + 1) using 1
      rw [flat, Finsupp.sum_single_index (by simp), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => funext fun g => by
        simp only [Pi.mul_apply, nu]
        rw [mul_right_comm, ← Complex.exp_add]
        push_cast; ring_nf, by
      obtain ⟨d, e⟩ := i.1
      rw [flat_one, weight, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp [squares, sym_one, nu_one, e.map_one]
      ring⟩
  exact PartsLc.unique a h ▸ b
theorem slopes_mul {S} (e : Eff f) : Slopes φ S → Slopes (φ * f) S := by
  rintro ⟨a, b, c, rfl⟩
  rw [Finsupp.sum_mul]
  exact Finset.sum_induction _ (Slopes · S) (fun _ _ => ParameterSlopeDecomposition.slopes_add) ParameterSlopeDecomposition.slopes_zero fun x m => (congrArg (Slopes · S) (mul_assoc (nu x) (a x) f)).mpr <| ParameterSlopeDecomposition.slopes_single (b m) ((c x).mul e)
theorem bound (h : Parts φ σ) (e : flat σ 1 = n) : ∃ w ≤ n ^ 3, weight σ = (w : ℕ) := by
  choose d c using fun k => (h.1 k).2
  replace c := fun k => ParameterSlopeDecomposition.param_one (c k)
  have e' : ∑ k ∈ σ.support, d k * (k + 1) = n := by
    rw [flat_one, Finsupp.sum] at e
    simp only [c] at e
    exact_mod_cast e
  refine ⟨∑ k ∈ σ.support, (k + 1) ^ 3 * d k, ?_, by simp [weight, Finsupp.sum, c]⟩
  rw [pow_succ n, ← congrArg (n ^ 2 * ·) e', Finset.mul_sum]
  refine Finset.sum_le_sum fun k m => (d k).eq_zero_or_pos.elim (fun z => by simp [z]) fun z => ?_
  have : k + 1 ≤ n := (Nat.le_mul_of_pos_left _ z).trans (e' ▸ Finset.single_le_sum (f := fun k => d k * (k + 1)) (fun _ _ => Nat.zero_le _) m)
  rw [pow_succ, mul_assoc, mul_comm (d k)]
  gcongr
end WeightLc
end GeneralLinearForms.LocalBijection
