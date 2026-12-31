import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeriesEvaluation.UniformizerSeries

noncomputable section

namespace PadicSections
namespace G
namespace UniformizerSeriesValues
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ser_zero {V : HPlace k F} {T : F} (hT : IsUnif V T) {a : ℕ → k} (h : IsSer V T 0 a) :
    ∀ n, a n = 0 := by
  have h0 : 0 < V.1.valuation T := zero_lt_iff.2 (Voc_unif_ne_zero V hT)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_contra hne
    have hn := h (n + 1)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
      rw [ih i (Finset.mem_range.1 hi), map_zero, zero_mul]), zero_add, zero_sub,
      Valuation.map_neg, map_mul, degreeOnePlace_const V.1 V.2.1 hne, one_mul, map_pow] at hn
    have : V.1.valuation T ^ (n + 1) < V.1.valuation T ^ n :=
      pow_lt_pow_right_of_lt_one₀ h0 hT.1 (Nat.lt_succ_self n)
    exact absurd hn (not_le.2 this)

def ev (V : HPlace k F) (f : F) : k := by
  classical exact if h : ∃ c, HValAt V f c then h.choose else 0

theorem val_unique {V : HPlace k F} {f : F} {c d : k} (hc : HValAt V f c) (hd : HValAt V f d) :
    c = d := by
  by_contra hne
  have e : algebraMap k F (d - c) = (f - algebraMap k F c) - (f - algebraMap k F d) := by
    rw [map_sub]; ring
  have h1 : V.1.valuation (algebraMap k F (d - c)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt hc hd)
  rw [degreeOnePlace_const V.1 V.2.1 (sub_ne_zero.2 (Ne.symm hne))] at h1
  exact lt_irrefl _ h1

theorem ev_eq {V : HPlace k F} {f : F} {c : k} (hc : HValAt V f c) : ev V f = c := by
  have h : ∃ c, HValAt V f c := ⟨c, hc⟩
  unfold ev; rw [dif_pos h]; exact val_unique h.choose_spec hc

theorem ev_spec {V : HPlace k F} (hd : V.deg = 1) {f : F} (hf : V.1.valuation f ≤ 1) :
    HValAt V f (ev V f) := by
  obtain ⟨c, hc⟩ := degreeOnePlace_res V hd f ((V.1.valuation_le_one_iff f).1 hf)
  rw [ev_eq hc]; exact hc

theorem val_le {V : HPlace k F} {f : F} {c : k} (hc : HValAt V f c) : V.1.valuation f ≤ 1 := by
  have e : f = (f - algebraMap k F c) + algebraMap k F c := by ring
  rw [e]
  exact (V.1.valuation.map_add _ _).trans (max_le hc.le (TwistSeriesSums.vc V c))

theorem val_const (V : HPlace k F) (c : k) : HValAt V (algebraMap k F c) c := by
  unfold HValAt; simp

theorem val_add {V : HPlace k F} {f g : F} {a b : k} (ha : HValAt V f a) (hb : HValAt V g b) :
    HValAt V (f + g) (a + b) := by
  unfold HValAt at *
  have e : f + g - algebraMap k F (a + b) = (f - algebraMap k F a) + (g - algebraMap k F b) := by
    rw [map_add]; ring
  rw [e]; exact lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ha hb)

theorem val_mul {V : HPlace k F} {f g : F} {a b : k} (ha : HValAt V f a) (hb : HValAt V g b) :
    HValAt V (f * g) (a * b) := by
  have hf := val_le ha
  unfold HValAt at *
  have e : f * g - algebraMap k F (a * b) =
      f * (g - algebraMap k F b) + algebraMap k F b * (f - algebraMap k F a) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hf) hb
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (TwistSeriesSums.vc V b)) ha

theorem val_sub {V : HPlace k F} {f g : F} {a b : k} (ha : HValAt V f a) (hb : HValAt V g b) :
    HValAt V (f - g) (a - b) := by
  unfold HValAt at *
  have e : f - g - algebraMap k F (a - b) = (f - algebraMap k F a) - (g - algebraMap k F b) := by
    rw [map_sub]; ring
  rw [e]; exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt ha hb)

theorem val_sum {ι : Type} (s : Finset ι) {V : HPlace k F} (f : ι → F) (a : ι → k)
    (h : ∀ i ∈ s, HValAt V (f i) (a i)) : HValAt V (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_const V (0 : k)
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact val_add (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem val_prod {ι : Type} (s : Finset ι) {V : HPlace k F} (f : ι → F) (a : ι → k)
    (h : ∀ i ∈ s, HValAt V (f i) (a i)) : HValAt V (∏ i ∈ s, f i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_const V (1 : k)
  | @insert x s hx ih =>
    simp only [Finset.prod_insert hx]
    exact val_mul (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ser_prod {ι : Type} (s : Finset ι) {V : HPlace k F} {T : F} (hT : V.1.valuation T ≤ 1)
    (f : ι → F) (a : ι → ℕ → k) (h : ∀ i ∈ s, IsSer V T (f i) (a i)) :
    IsSer V T (∏ i ∈ s, f i) (fun n => PowerSeries.coeff n (∏ i ∈ s, PowerSeries.mk (a i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_range_succ']
      simp only [PowerSeries.coeff_one]
      rw [Finset.sum_eq_zero (fun i _ => by simp), zero_add]
      simp
  | @insert x s hx ih =>
    simp only [Finset.prod_insert hx]
    have := UniformizerSeriesProduct.ser_mul hT (h x (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    have e : (PowerSeries.mk fun n => PowerSeries.coeff n (∏ i ∈ s, PowerSeries.mk (a i))) =
        ∏ i ∈ s, PowerSeries.mk (a i) := PowerSeries.ext fun n => PowerSeries.coeff_mk _ _
    rw [e] at this
    exact this

end UniformizerSeriesValues
end G
end PadicSections

end
