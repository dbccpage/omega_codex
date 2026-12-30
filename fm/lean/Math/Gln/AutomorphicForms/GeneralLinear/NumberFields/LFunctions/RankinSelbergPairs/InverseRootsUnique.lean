import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.InjectivityStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.WeilMeasureMass
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.UnramifiedParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.CharacterRestriction

open Complex MeasureTheory RamanujanSelberg
open GaussianFoundations QuaternionForms
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.EpsilonFactors₂.Mass

theorem RootsUnique.power {Q : ℝ} (p1 : 1 < Q) {β : Multiset ℂ} (h : HasHalfIntegralWeights Q β) (k : ℕ) : ∫ c, (β.map (sp Q k c)).sum ∂ν (Q ^ (-(k : ℝ) / 2)) = (β.map (· ^ k)).sum := by
  have e : ∀ f : ℂ → ℂ, (β.map f).sum = ∑ z : β, f z := fun f => by rw [← Multiset.map_univ]; rfl
  have := continuous_spinChar
  simp only [e, sp]
  rw [integral_finsetSum _ fun _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨n, hn⟩ := h z Multiset.coe_mem
  have z0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by rw [hn]; exact ofReal_ne_zero.2 (by positivity)
  rw [integral_const_mul, integral_complex_ofReal, spin (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos p1.le (by linarith [k.cast_nonneg (α := ℝ)])),
    div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ z0), hn, Real.logb_rpow (by linarith) p1.ne', show -2 * (-(n : ℝ) / 2) = n by ring, Nat.floor_natCast,
    ← ofReal_pow, ← Real.rpow_mul_natCast (by linarith), ← Real.rpow_mul_natCast (by linarith)]
  congr 3; ring

theorem s_rootsUnique (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_rootsUnique K := by
  intro dg p t v F F' β β' pl e h h'
  obtain ⟨g, hg, d₀⟩ := (dg p t v pl).2
  lift g to CompletionLanglandsSubgroup t using hg
  have q1 : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
  have key (j : ℕ+) (c) : (β.map (sp (q v) j c)).sum = (β'.map (sp (q v) j c)).sum := by
    have m : ((g ^ (j : ℕ)).1.1, c) ∈ CompletionLanglandsSubgroup t := (g ^ (j : ℕ)).2
    rw [← h.2 _ m j (Good.deg_pow d₀ j), ← h'.2 _ m j (Good.deg_pow d₀ j), setAverage_eq, setAverage_eq]
    exact congrArg _ (setIntegral_congr_fun ((Uniq.isOpen_embeddingStabilizer t).preimage (continuous_subtype_val.prodMk continuous_const)).measurableSet fun τ hτ => e _ (mul_mem m hτ))
  have z {β} (h : HasHalfIntegralWeights (q v) β) (k) : (β + Multiset.replicate k 0).filter (· ≠ 0) = β := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.2, Multiset.filter_eq_nil.2, add_zero]
    · exact fun a ha => by simp [Multiset.eq_of_mem_replicate ha]
    · rintro a ha rfl
      obtain ⟨n, hn⟩ := h _ ha
      exact absurd hn (by rw [norm_zero]; positivity)
  refine (z h.1 β'.card).symm.trans ((congrArg _ (Rules.ps_inj fun j => ?_)).trans (z h'.1 β.card))
  obtain rfl | hj := j.eq_zero_or_pos
  · simp [FunctorialLifts₂.ps, add_comm]
  · have := RootsUnique.power q1 h.1 j
    rw [show (fun c => (β.map (sp (q v) j c)).sum) = fun c => (β'.map (sp (q v) j c)).sum from funext (key ⟨j, hj⟩), RootsUnique.power q1 h'.1 j] at this
    simp [FunctorialLifts₂.ps, hj.ne', this]

end GeneralLinearForms.Pairs
