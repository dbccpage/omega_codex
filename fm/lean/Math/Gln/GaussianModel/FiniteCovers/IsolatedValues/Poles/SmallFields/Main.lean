import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.SmallFields.Scales
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Liouville
import Mathlib.Algebra.Polynomial.OfFn

namespace FiniteCoverTheory.Isolation
namespace Small
open Filter Polynomial GaussianFoundations.SlidingFunctions.Relations

theorem pow_le_bound {C Λ : ℕ} (l : C ≤ Λ) : (2 ^ Λ) ^ C ≤ bound 2 Λ := by
  rw [← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by rw [sq]; gcongr)

theorem abs_le_of_sq {c : ℤ} {Λ : ℕ} (h : |c| ^ 2 ≤ 2 ^ Λ) : |(c : ℝ)| ≤ 2 ^ Λ := mod_cast pow_one |c| ▸ pow_le_of_le one_le_two h

theorem liouville {ι : Type} [Fintype ι] {e : ι → ℝ} (a : ∀ i, IsAlgebraic ℚ (e i)) (h : LinearIndependent ℚ e) : ∀ᶠ Λ in atTop, Apart 2 Λ e := by
  obtain ⟨C, s⟩ := normalised_complex.liouville (w := fun i => (e i : ℂ)) fun i => (a i).algebraMap
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually s, eventually_ge_atTop C] with Λ s l c n b
  grw [← pow_le_bound l]
  refine not_lt.1 fun t => n (funext (Fintype.linearIndependent_iff.1 (h.restrict_scalars' ℤ) c ?_))
  have := s c (fun i => abs_le_of_sq (b i)) (mod_cast t)
  simp only [zsmul_eq_mul]
  exact_mod_cast this

theorem powers {x : ℝ} (h : ¬ IsAlgebraic ℚ x) (d : ℕ) : ∃ᶠ Λ in atTop, ∀ n ≤ d, Apart 2 Λ fun i : Fin n => x ^ i.1 := by
  obtain ⟨C, s⟩ := not_forall.1 (mt (gelfond (s := d) (x := x) le_rfl) (mt (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).1 h))
  refine ((not_eventually.1 s).and_eventually (eventually_ge_atTop C)).mono fun Λ ⟨s, l⟩ n k c z b => ?_
  grw [← pow_le_bound l]
  refine not_lt.1 fun t => s ⟨ofFn n c, ⟨(map_ne_zero_iff _ (injective_ofFn n)).2 z, ?_, fun i => ?_⟩, ?_⟩
  · exact natDegree_le_iff_coeff_eq_zero.2 fun i g => ofFn_coeff_eq_zero_of_ge _ (by omega)
  · rcases lt_or_ge i n with g | g
    · rw [ofFn_coeff_eq_val_of_lt _ g]; exact abs_le_of_sq (b _)
    · simp [g]
  · have : aeval (x : ℂ) (ofFn n c) = (∑ i, c i * x ^ i.1 : ℝ) := by simp [ofFn_eq_sum_monomial]
    rwa [this, Complex.norm_real]

theorem exists_far (x : ℝ) : ∃ F : Far, IsAlgebraic F.k (algebraMap ℝ F.L x) → IsAlgebraic ℚ x := by
  by_cases h : IsAlgebraic ℚ x
  · exact ⟨⟨_, Ultrafilter.of_le _⟩, fun _ => h⟩
  obtain ⟨Λ, m, s⟩ := extraction_forall_of_frequently (powers h)
  have le := Ultrafilter.of_le (map Λ atTop)
  let F : Far := ⟨_, le.trans m.tendsto_atTop⟩
  refine ⟨F, fun ⟨P, z, r⟩ => absurd (leadingCoeff_eq_zero.1 ?_) z⟩
  have := F.independent (κ := 2) (f := fun i : Fin (P.natDegree + 1) => algebraMap ℝ _ (x ^ i.1))
    (le ((eventually_ge_atTop (P.natDegree + 1)).mono fun d => s d _))
  refine Fintype.linearIndependent_iff.1 this (P.coeff ·) ?_ (.last _)
  simpa [aeval_eq_sum_range, Finset.sum_range] using r

end Small

theorem exists_scales (x : ℝ) : ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (k : Subfield K), Uncountable k ∧ (∃ l, HasScales k l) ∧
    (IsAlgebraic k (algebraMap ℝ K x) → IsAlgebraic ℚ x) ∧
    ∀ (ι : Type) [Fintype ι] (e : ι → ℝ), (∀ i, IsAlgebraic ℚ (e i)) → LinearIndependent ℚ e → LinearIndependent k fun i => algebraMap ℝ K (e i) := by
  obtain ⟨F, h⟩ := Small.exists_far x
  refine ⟨F.L, inferInstance, inferInstance, F.k, inferInstance, ⟨_, F.hasScales⟩, h, fun ι _ e a l => ?_⟩
  simpa using F.independent (f := fun i => algebraMap ℝ _ (e i)) (F.le (Small.liouville a l))

end FiniteCoverTheory.Isolation
