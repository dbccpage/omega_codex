import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.PowerSums
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.FieldTheory.AlgebraicClosure

namespace FiniteCoverTheory.Isolation
open Filter

namespace Sums
open NumberField IsDedekindDomain Polynomial GaussianFoundations.SlidingFunctions.Traces
variable {E : Type*} [Field E] [NumberField E]

theorem algebraic {s : Multiset ℂ} (h : ∀ᶠ r : ℕ in atTop, (s.map (· ^ r)).sum ∈ algebraicClosure ℚ ℂ) {α : ℂ} (m : α ∈ s) : IsIntegral ℚ α := by
  obtain ⟨n, h⟩ := eventually_atTop.1 h
  let t := s.map (· ^ (n + 1))
  have e := esymm_mem (F := (algebraicClosure ℚ ℂ).toSubfield) (s := t) fun k => by
    rcases k with _ | k
    · simp
    · simpa [t, ← pow_mul] using h ((n + 1) * (k + 1)) (by nlinarith)
  have mo := monic_multisetProd_X_sub_C t
  have c := coeff_mem (F := (algebraicClosure ℚ ℂ).toSubfield.toSubring) mo (by rwa [roots_multiset_prod_X_sub_C])
  have mem : α ^ (n + 1) ∈ t := Multiset.mem_map_of_mem _ m
  refine .of_pow n.succ_pos (.of_aeval_monic_of_isIntegral_coeff mo ?_ ?_ fun i => mem_algebraicClosure_iff'.1 (c i))
  · rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact (Multiset.card_pos_iff_exists_mem.2 ⟨_, mem⟩).ne'
  · rw [isRoot_of_mem_roots (by rwa [roots_multiset_prod_X_sub_C])]; exact isIntegral_zero

theorem one_le_norm (v : HeightOneSpectrum (𝓞 E)) {d : ℕ} (h : 0 < d) : 1 ≤ ‖FinitePlace.embedding v (d : E)‖ * d ^ Module.finrank ℤ (𝓞 E) := by
  have n : (d : 𝓞 E) ≠ 0 := by simpa using h.ne'
  rw [← NumberField.HeightOneSpectrum.embedding_mul_absNorm E v n, map_natCast (algebraMap _ _)]
  gcongr
  norm_cast
  refine Nat.le_of_dvd (by positivity) ?_
  rw [← Ideal.absNorm_span_natCast, HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity (by simpa using n)]
  exact _root_.map_dvd _ (pow_multiplicity_dvd ..)

theorem integral {s : Multiset E} (h : ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∃ d : ℕ, 0 < d ∧ Real.log d ≤ ε * r ∧ IsIntegral ℤ (d * (s.map (· ^ r)).sum))
    {α : E} (m : α ∈ s) : IsIntegral ℤ α := by
  suffices ∀ v : HeightOneSpectrum (𝓞 E), ‖FinitePlace.embedding v α‖ ≤ 1 by
    obtain ⟨x, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 E) E α fun v => by
      have := this v
      rwa [FinitePlace.norm_embedding', NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)] at this
    exact x.2
  intro v
  have := charZero_of_injective_algebraMap (algebraMap E (v.adicCompletion E)).injective
  refine norm_le_of_sums' one_pos (fun c l => ?_) (Multiset.mem_map_of_mem (FinitePlace.embedding v) m)
  have c0 : 0 < c := one_pos.trans l
  have n : 0 < Module.finrank ℤ (𝓞 E) := Module.finrank_pos
  suffices (fun r : ℕ => FinitePlace.embedding v (s.map (· ^ r)).sum) =O[atTop] (c ^ ·) by
    simpa [map_multiset_sum, abs_of_pos c0] using (Asymptotics.isBigO_nat_atTop_iff (by simp [c0.ne'])).1 this
  refine .of_norm_eventuallyLE ?_
  filter_upwards [h (Real.log c / Module.finrank ℤ (𝓞 E)) (div_pos (Real.log_pos l) (mod_cast n))] with r ⟨d, d0, le, i⟩
  have a : ‖FinitePlace.embedding v (d * (s.map (· ^ r)).sum)‖ ≤ 1 := FinitePlace.norm_le_one E v ⟨_, i⟩
  have b : (d : ℝ) ^ Module.finrank ℤ (𝓞 E) ≤ c ^ r := by
    grw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow, le]
    apply le_of_eq; field_simp
  rw [map_mul, norm_mul, mul_comm] at a
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_norm v d0)).trans ?_
  grw [← mul_assoc, a, one_mul, b]

end Sums

theorem isIntegral_of_sums {s : Multiset ℂ} (h : ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∃ d : ℕ, 0 < d ∧ Real.log d ≤ ε * r ∧ IsIntegral ℤ (d * (s.map (· ^ r)).sum))
    {α : ℂ} (m : α ∈ s) : IsIntegral ℤ α := by
  obtain ⟨E, _, mem⟩ : ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ ∀ x ∈ s, x ∈ E := by
    have := s.finite_toSet.to_subtype
    refine ⟨.adjoin ℚ {x | x ∈ s}, IntermediateField.finiteDimensional_adjoin fun x => Sums.algebraic ?_, fun x m => IntermediateField.subset_adjoin _ _ m⟩
    filter_upwards [h 1 one_pos] with r ⟨d, d0, _, i⟩
    simpa [d0.ne'] using div_mem (mem_algebraicClosure_iff'.2 (i.tower_top (A := ℚ))) (natCast_mem _ d)
  have : NumberField E := {}
  lift s to Multiset E using mem
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 m
  refine (Sums.integral (E := E) (s := s) (α := a) (fun ε p => (h ε p).mono fun r ⟨d, d0, l, i⟩ => ⟨d, d0, l, ?_⟩) ha).algebraMap (B := ℂ)
  rw [← isIntegral_algebraMap_iff (B := ℂ)]
  simpa [map_multiset_sum] using i

end FiniteCoverTheory.Isolation
