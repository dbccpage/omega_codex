import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Covers
import Gln.GaussianModel.Foundations.Motives.Averages.Defs

noncomputable section
namespace FiniteCoverTheory.Square.Build
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction GaussianFoundations.Integers GaussianFoundations.Places Filter MeasureTheory Set

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z : Flow} {D : PrimeDivisors L Nat.Primes}
  {p : Nat.Primes} {V V' : L.Div}

theorem ae_over {Q : L.Place → Prop} : (∀ᵐ v ∂placesOver D p, Q v) ↔ ∀ᵐ v, 0 < order (D.div p) v → Q v := by
  simp [placesOver, ae_withDensity_iff (measurable_order (D.div p)).ennreal_ofReal]

theorem order_split (n : 0 ≤ V) (l : V ≤ V') : ∀ᵐ v : L.Place, order V' v = order V v + order (V' - V) v := by
  simpa using order_add n (sub_nonneg.2 l)

theorem ae_part {Q : L.Place → Prop} (n : 0 ≤ V) (l : V ≤ D.div p) (h : ∀ᵐ v ∂placesOver D p, Q v) : ∀ᵐ v, 0 < order V v → Q v := by
  filter_upwards [ae_over.1 h, order_split n l] with v h e q using h (by linarith [order_nonneg (D.div p - V) v])

theorem ae_over_smul {Q : L.Place → Prop} {c : ℝ} (n : 0 ≤ V) (q : 0 < c) (e : D.div p = c • V) :
    (∀ᵐ v ∂placesOver D p, Q v) ↔ ∀ᵐ v, 0 < order V v → Q v := by
  rw [ae_over, e]
  exact eventually_congr ((order_smul n q.le).mono fun v h => by rw [h, mul_pos_iff_of_pos_left q])

theorem exists_primes (n : 0 ≤ V) (l : V ≤ D.div p) (q : 0 < ddeg V) : ∃ E : PrimeDivisors L Nat.Primes, E.div p = (ddeg V)⁻¹ • V := by
  classical
  have pos : 0 ≤ (ddeg V)⁻¹ • V := fun x => mul_nonneg (inv_pos.2 q).le (n x)
  have dis {r} (ne : p ≠ r) : (ddeg V)⁻¹ • V ⊓ D.div r = 0 := by
    ext x
    have h : min ((D.div p).1 x) ((D.div r).1 x) = 0 := congrArg (·.1 x) (D.div_inf ne)
    obtain ⟨h, -⟩ | ⟨h, -⟩ := min_eq_iff.1 h
    · have z : V.1 x = 0 := le_antisymm (h ▸ l x) (n x)
      exact show min (_ * V.1 x) _ = 0 by rw [z, mul_zero]; exact min_eq_left (D.div_nonneg r x)
    · exact show min _ ((D.div r).1 x) = 0 by rw [h]; exact min_eq_right (pos x)
  refine ⟨⟨fun r => if r = p then (ddeg V)⁻¹ • V else D.div r, fun r => ?_, fun r => ?_, fun {r s} ne => ?_⟩, by simp⟩
  · split_ifs; exacts [pos, D.div_nonneg r]
  · split_ifs <;> simp [q.ne', D.divisorDegree_div]
  · split_ifs with a b b
    exacts [(ne (a.trans b.symm)).elim, dis (Ne.symm b), (inf_comm ..).trans (dis (Ne.symm a)), D.div_inf ne]

theorem div_mono (φ : Ext L L') (l : V ≤ V') : φ.div V ≤ φ.div V' := by rw [← sup_eq_right, ← φ.div_sup, sup_eq_right.2 l]

theorem div_nonneg (φ : Ext L L') (n : 0 ≤ V) : 0 ≤ φ.div V := by simpa using div_mono φ n

variable [HasCopies L] {Θ : Integers.Theta L} {N : Cover Θ Z} (R : Realisation N L') {θ : L.Place → Z} {θ' : L'.Place → Z} {t : ℝ}
  (m : Measurable θ) (m' : Measurable θ') (pos : ∀ v, Z.pos (θ' v) = t)
  (h : ∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = t → u = θ v)
  (h' : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, θ' v ∈ R.curve.stab v) {U : Set Z}
include m m' pos h h'

theorem map_eq : (placesOver (R.ext.weak.primes D) p).map θ' = (placesOver D p).map θ := by
  have := SlidingFunctions.Curves.isProbability_map (placesOver D p) m
  have := SlidingFunctions.Curves.isProbability_map (placesOver (R.ext.weak.primes D) p) m'
  refine measure_eq_of_le fun S c => ?_
  have k := c.measurableSet.compl
  rw [← compl_compl S, prob_compl_eq_one_sub k, prob_compl_eq_one_sub k, Measure.map_apply m k, Measure.map_apply m' k]
  refine tsub_le_tsub_left (le_trans (measure_mono_ae ?_)
    ((measure_periods_le R D p ((Crossings.isCompact_level t).inter_right c)).trans (measure_mono_ae ?_))) _
  · exact h.mono fun v h n ⟨u, i, per⟩ => n (h u per i.1 ▸ i.2)
  · exact h'.mono fun v h n i => n ⟨_, ⟨pos v, i⟩, h⟩

theorem ae_mem (u : MeasurableSet U) (a : ∀ᵐ v ∂placesOver D p, θ v ∈ U) : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, θ' v ∈ U :=
  ae_of_ae_map m'.aemeasurable (map_eq R m m' pos h h' ▸ (ae_map_iff m.aemeasurable u).2 a)

theorem ae_mem_part (u : MeasurableSet U) (n : 0 ≤ V) (l : V ≤ D.div p) (a : ∀ᵐ v, 0 < order V v → θ v ∈ U) :
    ∀ᵐ v, 0 < order (R.ext.div V) v → θ' v ∈ U := by
  have n' := div_nonneg R.ext n
  obtain z | q := (show 0 ≤ ddeg V from Divisors.degree_nonneg _ _ n).eq_or_lt'
  · rw [← R.ext.divisorDegree_div, ← integral_order n', integral_eq_zero_iff_of_nonneg (order_nonneg _) (integrable_order _)] at z
    exact z.mono fun v z q => (q.ne' z).elim
  obtain ⟨E, e⟩ := exists_primes n l q
  have e' : (R.ext.weak.primes E).div p = (ddeg V)⁻¹ • R.ext.div V := (congrArg R.ext.div e).trans (map_smul ..)
  replace q := inv_pos.2 q
  exact (ae_over_smul n' q e').1 (ae_mem R m m' pos ((ae_over_smul n q e).2 (ae_part n l h))
    ((ae_over_smul n' q e').2 (ae_part n' (div_mono R.ext l) h')) u ((ae_over_smul n q e).2 a))

theorem isPart (u : MeasurableSet U) (part : IsPart D p {v | θ v ∈ U}) : IsPart (R.ext.weak.primes D) p {v | θ' v ∈ U} := by
  obtain ⟨V, n, l, e⟩ : ∃ V, 0 ≤ V ∧ V ≤ D.div p ∧ ∀ᵐ v, order V v = {v | θ v ∈ U}.indicator (D.ord p) v := by
    obtain ⟨V, n, e⟩ := part.exists_div
    refine ⟨V ⊓ D.div p, le_inf n (D.div_nonneg p), inf_le_right, ?_⟩
    filter_upwards [e, order_inf n (D.div_nonneg p)] with v e i
    rw [i, e]; exact min_eq_left (indicator_le_self' (fun v _ => order_nonneg _ v) v)
  have a := ae_mem_part R m m' pos h h' u n l (e.mono fun v e q => mem_of_indicator_ne_zero (s := {v | θ v ∈ U}) (e ▸ q.ne'))
  have b := ae_mem_part R m m' pos h h' u.compl (sub_nonneg.2 l) (sub_le_self _ n) <| by
    filter_upwards [e, order_split n l] with v e s q i
    rw [indicator_of_mem (by exact i)] at e; linarith
  refine ⟨m' u, _, div_nonneg R.ext n, ?_⟩
  rw [map_sub] at b
  filter_upwards [a, b, order_split (div_nonneg R.ext n) (div_mono R.ext l)] with v a b s
  by_cases i : θ' v ∈ U
  · rw [indicator_of_mem (by exact i)]
    exact .symm (s.trans (add_eq_left.2 (le_antisymm (not_lt.1 (b · i)) (order_nonneg ..))))
  · rw [indicator_of_notMem (by exact i)]; exact le_antisymm (not_lt.1 (mt a i)) (order_nonneg ..)

end FiniteCoverTheory.Square.Build
