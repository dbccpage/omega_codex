import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements

noncomputable section

namespace PadicSections
namespace G
namespace K



open PadicSections.B PadicSections.V

section RDiscExpAux

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]

theorem const_eq_zero_of_place_valuation_lt_one (V : HPlace E F) (c : E)
    (h : V.1.valuation (algebraMap E F c) < 1) : c = 0 := by
  by_contra hc
  have h1 : V.1.valuation (algebraMap E F c⁻¹) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h2 : V.1.valuation (algebraMap E F c) * V.1.valuation (algebraMap E F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h3 : V.1.valuation (algebraMap E F c) * V.1.valuation (algebraMap E F c⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
  exact (ne_of_lt h3) h2

theorem ne_zero_of_isUnif₄ (V : HPlace E F) (t : F) (hut : IsUnif V t) : t ≠ 0 := fun h =>
  Voc_unif_ne_zero V hut (by rw [h, map_zero])

theorem taylor_coeff_eq_zero_of_sum_eq_pow_mul (V : HPlace E F) (R : Subring F) (t : F) (ht : t ∈ R) (hut : IsUnif V t)
    (hc : ∀ c : O, algebraMap E F (c : E) ∈ R) (hR : ∀ f ∈ R, f ∈ V.1) :
    ∀ (n : ℕ) (b : ℕ → O) (g : F), g ∈ R →
      ∑ i ∈ Finset.range n, algebraMap E F (b i : E) * t ^ i = t ^ n * g → ∀ i < n, b i = 0 := by
  intro n
  induction n with
  | zero => intro b g _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro b g hg h i hi
    have ht0 := ne_zero_of_isUnif₄ V t hut
    have hSR : (∑ i ∈ Finset.range n, algebraMap E F (b (i + 1) : E) * t ^ i) ∈ R :=
      Subring.sum_mem _ fun i _ => R.mul_mem (hc _) (R.pow_mem ht _)
    have hsplit : ∑ i ∈ Finset.range (n + 1), algebraMap E F (b i : E) * t ^ i =
        algebraMap E F (b 0 : E) + t * ∑ i ∈ Finset.range n, algebraMap E F (b (i + 1) : E) * t ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit] at h
    have hb0 : b 0 = 0 := by
      have h1 : algebraMap E F (b 0 : E) = t * (t ^ n * g -
          ∑ i ∈ Finset.range n, algebraMap E F (b (i + 1) : E) * t ^ i) := by
        linear_combination h
      have h2 : V.1.valuation (algebraMap E F (b 0 : E)) < 1 := by
        rw [h1, map_mul]
        have h3 : V.1.valuation (t ^ n * g -
            ∑ i ∈ Finset.range n, algebraMap E F (b (i + 1) : E) * t ^ i) ≤ 1 :=
          (V.1.valuation_le_one_iff _).2 (hR _ (R.sub_mem (R.mul_mem (R.pow_mem ht _) hg) hSR))
        exact lt_of_le_of_lt (mul_le_of_le_one_right' h3) hut.1
      have h4 := const_eq_zero_of_place_valuation_lt_one V _ h2
      exact_mod_cast h4
    have h4 : ∑ i ∈ Finset.range n, algebraMap E F (b (i + 1) : E) * t ^ i = t ^ n * g := by
      rw [hb0, ZeroMemClass.coe_zero, map_zero, zero_add] at h
      apply mul_left_cancel₀ ht0
      linear_combination h
    cases i with
    | zero => exact hb0
    | succ i => exact ih (fun j => b (j + 1)) g hg h4 i (by omega)

theorem polynomial_eval_mem_subring_of_constants_mem (R : Subring F) (t : F) (ht : t ∈ R)
    (hc : ∀ c : O, algebraMap E F (c : E) ∈ R) (p : Polynomial O) :
    p.eval₂ ((algebraMap E F).comp O.subtype) t ∈ R := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => R.mul_mem (hc _) (R.pow_mem ht _)

theorem sum_coeff_mul_pow_eq_trunc_eval (t : F) (s : PowerSeries O) (n : ℕ) :
    ∑ i ∈ Finset.range n, algebraMap E F ((PowerSeries.coeff i s : O) : E) * t ^ i =
      (PowerSeries.trunc n s).eval₂ ((algebraMap E F).comp O.subtype) t := by
  rw [PowerSeries.eval₂_trunc_eq_sum_range]
  rfl

end RDiscExpAux


theorem uniformizerExpansionIntegral_holds : UniformizerExpansionIntegral := by
  intro E _ O F _ _ V R t ht hc hR hut hQ
  have ht0 := ne_zero_of_isUnif₄ V t hut
  choose cc _ hcc2 using hQ
  let ι : O →+* F := (algebraMap E F).comp O.subtype
  let D : R → R := fun f => ⟨_, hcc2 f f.2⟩
  have hD : ∀ f : R, (f : F) = algebraMap E F (cc f f.2 : E) + t * (D f : F) := by
    intro f
    show (f : F) = _ + t * (((f : F) - _) / t)
    rw [mul_div_cancel₀ _ ht0]
    ring
  let io : R → PowerSeries O := fun f => PowerSeries.mk fun n => cc (D^[n] f) (D^[n] f).2
  have hTay : ∀ (f : R) (n : ℕ), (f : F) = (PowerSeries.trunc n (io f)).eval₂ ι t +
      t ^ n * (D^[n] f : F) := by
    intro f n
    rw [← sum_coeff_mul_pow_eq_trunc_eval]
    simp only [io, PowerSeries.coeff_mk]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Function.iterate_succ_apply', ih]
      have hn := hD (D^[n] f)
      linear_combination t ^ n * hn
  have hchar : ∀ (f : R) (s : PowerSeries O), (∀ k : ℕ, ∃ n > k, ∃ g ∈ R,
      (f : F) = (PowerSeries.trunc n s).eval₂ ι t + t ^ n * g) → io f = s := by
    intro f s H
    ext k
    obtain ⟨n, hn, g, hg, h⟩ := H k
    have h2 := hTay f n
    rw [← sum_coeff_mul_pow_eq_trunc_eval] at h h2
    have e : ∑ i ∈ Finset.range n, algebraMap E F
        (((PowerSeries.coeff i s - PowerSeries.coeff i (io f) : O)) : E) * t ^ i =
        t ^ n * ((D^[n] f : F) - g) := by
      simp only [AddSubgroupClass.coe_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
      linear_combination h2 - h
    have := taylor_coeff_eq_zero_of_sum_eq_pow_mul V R t ht hut hc hR n _ _ (R.sub_mem (D^[n] f).2 hg) e k hn
    exact congrArg Subtype.val (sub_eq_zero.1 this).symm
  have hev := fun p => polynomial_eval_mem_subring_of_constants_mem R t ht hc p
  refine ⟨{ toFun := io, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    ?_, ?_, ?_⟩
  · refine hchar 1 1 fun k => ⟨k + 1, by omega, 0, R.zero_mem, ?_⟩
    rw [PowerSeries.trunc_one, Polynomial.eval₂_one]
    simp
  · intro f f'
    refine hchar (f * f') _ fun k => ?_
    refine ⟨k + 1, by omega, ?_⟩
    set n := k + 1
    obtain ⟨q, hq⟩ : (Polynomial.X : Polynomial O) ^ n ∣
        PowerSeries.trunc n (io f) * PowerSeries.trunc n (io f') -
          PowerSeries.trunc n (io f * io f') := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd,
        PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ hd, ← Polynomial.coe_mul,
        Polynomial.coeff_coe, sub_self]
    have hP : PowerSeries.trunc n (io f) * PowerSeries.trunc n (io f') =
        PowerSeries.trunc n (io f * io f') + Polynomial.X ^ n * q := by
      rw [← hq]; ring
    have e1 := hTay f n
    have e2 := hTay f' n
    have eP := congrArg (fun p => p.eval₂ ι t) hP
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_X_pow] at eP
    refine ⟨q.eval₂ ι t + (PowerSeries.trunc n (io f)).eval₂ ι t * (D^[n] f' : F) +
      (D^[n] f : F) * (PowerSeries.trunc n (io f')).eval₂ ι t +
      t ^ n * ((D^[n] f : F) * (D^[n] f' : F)), ?_, ?_⟩
    · exact R.add_mem (R.add_mem (R.add_mem (hev q) (R.mul_mem (hev _) (D^[n] f').2))
        (R.mul_mem (D^[n] f).2 (hev _))) (R.mul_mem (R.pow_mem ht _) (R.mul_mem (D^[n] f).2 (D^[n] f').2))
    · rw [Subring.coe_mul, e1, e2]
      linear_combination eP
  · refine hchar 0 0 fun k => ⟨k + 1, by omega, 0, R.zero_mem, ?_⟩
    simp
  · intro f f'
    refine hchar (f + f') _ fun k => ⟨k + 1, by omega, _, R.add_mem (D^[k + 1] f).2 (D^[k + 1] f').2, ?_⟩
    rw [map_add, Polynomial.eval₂_add, Subring.coe_add, hTay f (k + 1), hTay f' (k + 1)]
    ring
  · refine hchar _ _ fun k => ⟨k + 2, by omega, 0, R.zero_mem, ?_⟩
    rw [PowerSeries.trunc_X, Polynomial.eval₂_X]
    simp
  · intro c
    refine hchar _ _ fun k => ⟨k + 1, by omega, 0, R.zero_mem, ?_⟩
    rw [PowerSeries.trunc_C, Polynomial.eval₂_C]
    simp [ι]
  · intro f n
    refine ⟨D^[n] f, ?_⟩
    rw [sum_coeff_mul_pow_eq_trunc_eval]
    exact hTay f n

end K
end G
end PadicSections
