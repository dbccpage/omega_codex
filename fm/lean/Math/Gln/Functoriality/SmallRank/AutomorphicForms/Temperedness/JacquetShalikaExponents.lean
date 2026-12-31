import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open NumberField Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace JacquetShalikaExponentZero
variable {K : Type} [Field K] [NumberField K]
theorem eq_zero_of_abs_lt_half_of_two_mul_eq_int {x : ℝ} (hx : |x| < 1 / 2) {m : ℤ} (h : 2 * x = m) : x = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have a : (-1 : ℤ) < m := by
    have : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
    exact_mod_cast this
  have b : m < 1 := by
    have : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have c : m = 0 := by omega
  subst c
  simpa using h
theorem expR (π : UC K) (H : ∀ τ, ∀ z ∈ inf π τ, ∃ m : ℤ, 2 * z.re = m) (w : RP K)
    (a) (ha : a ∈ π.1.2.parR w) : a.2 = 0 := by
  have b := (RankinSelbergTheory.Main.ms K _ π.1.2 π.2.1 π.2.2).1 w _ ((LocalHarmonicAnalysis.parR_iff π.1.2 w _).2 rfl) a ha
  have hr : (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [InfinitePlace.mk_embedding]; exact w.2
  have e : (⟨_, hr⟩ : RP K) = w := Subtype.ext (InfinitePlace.mk_embedding _)
  have hi : inf π w.1.embedding = pz (restrictRealParameterToComplex (π.1.2.parR w)) := by
    show π.1.2.inf _ = _
    rw [Cusp.inf, dif_pos hr, e]
  have H' := H w.1.embedding
  rw [hi] at H'
  obtain ⟨c, x⟩ := a
  rcases c with c | c
  · have hm : ((0 : ℤ), (x : ℂ) + c.2 * I) ∈ restrictRealParameterToComplex (π.1.2.parR w) :=
      Multiset.mem_bind.2 ⟨(.inl c, x), ha, by simp⟩
    obtain ⟨m, hm'⟩ := H' _ (Multiset.mem_map_of_mem _ hm)
    simp at hm'
    exact eq_zero_of_abs_lt_half_of_two_mul_eq_int b hm'
  · have hm : ((((c.1 : ℕ) : ℤ)), (x : ℂ) + c.2 * I) ∈ restrictRealParameterToComplex (π.1.2.parR w) :=
      Multiset.mem_bind.2 ⟨(.inr c, x), ha, by simp⟩
    obtain ⟨m, hm'⟩ := H' _ (Multiset.mem_map_of_mem _ hm)
    simp at hm'
    refine eq_zero_of_abs_lt_half_of_two_mul_eq_int (m := m - ((c.1 : ℕ) : ℤ)) b ?_
    push_cast
    linarith
theorem expC (π : UC K) (H : ∀ τ, ∀ z ∈ inf π τ, ∃ m : ℤ, 2 * z.re = m) (w : CP K)
    (a) (ha : a ∈ π.1.2.parC w) : a.2.re = 0 := by
  have b := (RankinSelbergTheory.Main.ms K _ π.1.2 π.2.1 π.2.2).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π.1.2 w _).2 rfl) a ha
  have hr : ¬ (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [InfinitePlace.mk_embedding]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have e : (⟨_, InfinitePlace.not_isReal_iff_isComplex.1 hr⟩ : CP K) = w :=
    Subtype.ext (InfinitePlace.mk_embedding _)
  have hi : inf π w.1.embedding = pz (π.1.2.parC w) := by
    show π.1.2.inf _ = _
    rw [Cusp.inf, dif_neg hr, if_pos (by rw [InfinitePlace.mk_embedding]), e]
  have H' := H w.1.embedding
  rw [hi] at H'
  obtain ⟨m, hm⟩ := H' _ (Multiset.mem_map_of_mem _ ha)
  simp at hm
  refine eq_zero_of_abs_lt_half_of_two_mul_eq_int (m := m - a.1) b ?_
  push_cast
  linarith
end JacquetShalikaExponentZero
theorem halfIntegralExponentsVanish_holds : HalfIntegralExponentsVanish := fun K _ _ π H => ⟨fun w a ha => JacquetShalikaExponentZero.expR π H w a ha, fun w a ha => JacquetShalikaExponentZero.expC π H w a ha⟩
end RamanujanSelberg
