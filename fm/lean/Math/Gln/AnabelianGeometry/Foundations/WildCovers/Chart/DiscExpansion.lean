import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.ReductionStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.Constants
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.DifferenceQuotient
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Spaces

noncomputable section

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

private theorem powerSeries_eq_zero_of_truncations_small {E : Type} [Field E] (O : ValuationSubring E)
    (hE : V.ClosedRk1 E O) (d : PowerSeries O)
    (hd : ∀ ta : E, ta ∈ O → O.valuation ta < 1 → ∀ n : ℕ, 1 ≤ n →
      O.valuation (∑ i ∈ Finset.range n, ((PowerSeries.coeff i d : O) : E) * ta ^ i) ≤
        O.valuation ta ^ n) : d = 0 := by
  classical
  by_contra hne
  have hex : ∃ j, PowerSeries.coeff j d ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (PowerSeries.ext fun n => by simpa using h n)
  set j := Nat.find hex with hj
  have hxj : PowerSeries.coeff j d ≠ 0 := Nat.find_spec hex
  have hlt : ∀ i < j, PowerSeries.coeff i d = 0 := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this
  set x := PowerSeries.coeff j d with hx
  obtain ⟨e, he⟩ : ∃ e : E, e ∉ O := by
    by_contra h
    push Not at h
    exact hE.2.2.1 (eq_top_iff.2 fun a _ => h a)
  have he0 : e ≠ 0 := fun h0 => he (h0 ▸ O.zero_mem)
  have hei : e⁻¹ ∈ O := (O.mem_or_inv_mem e).resolve_left he
  have hve : O.valuation e⁻¹ < 1 := by
    have h1 : ¬ O.valuation e ≤ 1 := fun h => he ((O.valuation_le_one_iff e).1 h)
    push Not at h1
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  set y : O := ⟨e⁻¹, hei⟩ with hy
  have hy0 : (y : E) ≠ 0 := inv_ne_zero he0
  have hym : y ∈ IsLocalRing.maximalIdeal O := (O.valuation_lt_one_iff y).2 hve
  have hx0 : x ≠ 0 := hxj
  obtain ⟨N, hN⟩ := hE.2.2.2.2 x hx0 y hym
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hN
  have hvz : O.valuation (z : E) ≤ 1 := O.valuation_le_one z
  have hyN : O.valuation (y : E) ^ N ≤ O.valuation (x : E) := by
    have : ((y ^ N : O) : E) = (z : E) * (x : E) := by rw [← hz]; push_cast; ring
    rw [← map_pow, ← show ((y ^ N : O) : E) = (y : E) ^ N by push_cast; rfl, this, map_mul]
    exact mul_le_of_le_one_left' hvz
  set ta : E := (y : E) ^ (N + 1) with hta
  have htaO : ta ∈ O := O.pow_mem y.2 _
  have hvy : O.valuation (y : E) < 1 := hve
  have hvy0 : O.valuation (y : E) ≠ 0 := by simpa using hy0
  have hvta : O.valuation ta < 1 := by
    rw [hta, map_pow]; exact pow_lt_one₀ zero_le hvy (Nat.succ_ne_zero N)
  have h1 := hd ta htaO hvta (j + 1) (Nat.succ_le_succ (Nat.zero_le _))
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
    rw [hlt i (Finset.mem_range.1 hi)]; simp), zero_add, map_mul, map_pow, pow_succ] at h1
  have hvta0 : O.valuation ta ^ j ≠ 0 := pow_ne_zero _ (by rw [hta, map_pow]; exact pow_ne_zero _ hvy0)
  have h2 : O.valuation (x : E) ≤ O.valuation ta := by
    have hp : 0 < O.valuation ta ^ j := lt_of_le_of_ne zero_le (Ne.symm hvta0)
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_left h1 hp
  have h3 : O.valuation ta < O.valuation (y : E) ^ N := by
    rw [hta, map_pow, pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hvy0)) N) hvy
  exact absurd (lt_of_le_of_lt h2 (lt_of_lt_of_le h3 hyN)) (lt_irrefl _)

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

private theorem discExpansion_ser_cst (G : V.GoodRed E O F Fb) (hE : V.ClosedRk1 E O)
    {W : HPlace (IsLocalRing.ResidueField O) Fb} {t : F} {ex : G.discRing2 W →+* PowerSeries O}
    (hex : G.IsDiscExp2 W t ex) (c : O) :
    ex ⟨algebraMap E F (c : E), PadicSections.K.RDiscConst_main E O F Fb G W c⟩ = PowerSeries.C c := by
  rw [← sub_eq_zero]
  refine powerSeries_eq_zero_of_truncations_small O hE _ fun ta hta hv n hn => ?_
  obtain ⟨⟨V', hVd, hVW, hVt⟩, -⟩ := hex.2.2.2.2 ta hta hv
  have h := (hex.2.2.2.1 V' hVd hVW ta hVt).2.2
    ⟨algebraMap E F (c : E), PadicSections.K.RDiscConst_main E O F Fb G W c⟩ (c : E) (by simp) n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∑ i ∈ Finset.range (m + 1), ((PowerSeries.coeff i
      (ex ⟨algebraMap E F (c : E), PadicSections.K.RDiscConst_main E O F Fb G W c⟩ - PowerSeries.C c) : O) : E)
        * ta ^ i = -((c : E) - ∑ i ∈ Finset.range (m + 1), ((PowerSeries.coeff i
      (ex ⟨algebraMap E F (c : E), PadicSections.K.RDiscConst_main E O F Fb G W c⟩) : O) : E) * ta ^ i) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
    ring
  rw [key, Valuation.map_neg]
  exact h

private theorem valuation_parameter_eq_one_of_discExpansion (G : V.GoodRed E O F Fb)
    {W : HPlace (IsLocalRing.ResidueField O) Fb} {t : F} {ex : G.discRing2 W →+* PowerSeries O}
    (hex : G.IsDiscExp2 W t ex) (ht0 : t ≠ 0) : G.A.valuation t = 1 := by
  obtain ⟨ht, hX⟩ := hex.1
  have htA : t ∈ G.A := ht.1
  have h1 : G.A.valuation t ≤ 1 := (G.A.valuation_le_one_iff _).2 htA
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  obtain ⟨c, hc⟩ := G.val_surj t
  have hcA : algebraMap E F c ∈ G.A := (G.A.valuation_le_one_iff _).1 (by rw [← hc]; exact h1)
  have hcO : c ∈ O := (G.int_iff c).1 hcA
  have hvt0 : G.A.valuation t ≠ 0 := by simpa using ht0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact hvt0 hc
  have hb : t / algebraMap E F c ∈ G.A := by
    apply (G.A.valuation_le_one_iff _).1
    rw [map_div₀, ← hc, div_self hvt0]
  have hc0' : (⟨c, hcO⟩ : O) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
  obtain ⟨q, hq⟩ := (hex.2.1 ⟨t, ht⟩ ⟨c, hcO⟩ hc0').1
    ⟨_, hb, by
      have : algebraMap E F c ≠ 0 := by simpa using hc0
      field_simp⟩
  rw [hX] at hq
  have h1' := congrArg (PowerSeries.coeff 1) hq
  rw [PowerSeries.coeff_X, if_pos rfl, PowerSeries.coeff_smul, smul_eq_mul] at h1'
  have hunit : IsUnit (⟨c, hcO⟩ : O) := isUnit_iff_exists_inv.2 ⟨_, h1'.symm⟩
  have hv1 : O.valuation c = 1 := (O.valuation_eq_one_iff ⟨c, hcO⟩).1 hunit
  have hci : c⁻¹ ∈ O := by
    apply (O.valuation_le_one_iff _).1
    rw [map_inv₀, hv1, inv_one]
  have hle := (G.A.valuation_le_one_iff _).2 ((G.int_iff _).2 hci)
  have hmul : G.A.valuation (algebraMap E F c) * G.A.valuation (algebraMap E F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
  have hlt' : G.A.valuation (algebraMap E F c) * G.A.valuation (algebraMap E F c⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' hle) (by rw [← hc]; exact hlt)
  exact absurd hmul (ne_of_lt hlt')

private theorem ser_quot (G : V.GoodRed E O F Fb) (hE : V.ClosedRk1 E O)
    {W : HPlace (IsLocalRing.ResidueField O) Fb} {t : F} {ex : G.discRing2 W →+* PowerSeries O}
    (hex : G.IsDiscExp2 W t ex) (P : HPlace E F) (hPd : P.deg = 1) (hPW : G.RedAt P W)
    (hPt : IsUnif P t) (htv : G.A.valuation t = 1)
    (g : G.discRing2 W) (hg0 : PowerSeries.coeff 0 (ex g) = 0) :
    ∃ g' : G.discRing2 W, (g : F) = t * g' := by
  have : IsAlgClosed E := hE.1
  obtain ⟨ht, -⟩ := hex.1
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero P hPt (by rw [h, map_zero])
  have hgmem := g.2
  obtain ⟨hgA, hgW, hgV⟩ := hgmem
  obtain ⟨c, hc⟩ := PadicSections.K.RiemannRochSubspace₂.resid P hPd (g : F) (hgV P hPW)
  have hPt0 : P.1.valuation (t - algebraMap E F 0) < 1 := by simpa using hPt.1
  have h4 := (hex.2.2.2.1 P hPd hPW 0 hPt0).2.2 g c hc 1
  simp [hg0] at h4
  subst h4
  have hgP : P.1.valuation (g : F) < 1 := by simpa using hc
  have hgt : P.1.valuation (g : F) ≤ P.1.valuation t := hPt.2 _ hgP
  have hqA : (g : F) / t ∈ G.A := by
    apply (G.A.valuation_le_one_iff _).1
    rw [map_div₀, htv, div_one]
    exact (G.A.valuation_le_one_iff _).2 hgA
  have htA : t ∈ G.A := ht.1
  have hredt : G.red t ≠ 0 := by
    rw [V.Defs_red_mem G htA]
    intro h0
    have := (G.res_eq_zero ⟨t, htA⟩).1 h0
    rw [htv] at this
    exact lt_irrefl _ this
  have hvrt : W.1.valuation (G.red t) ≠ 0 := by simpa using hredt
  have h3 := hex.2.2.1 g 1
  simp [hg0] at h3
  have hmul : G.red (g : F) = G.red t * G.red ((g : F) / t) := by
    rw [← PadicSections.K.RDiscQuot_red_mul G htA hqA, mul_div_cancel₀ _ ht0]
  have hW1 : G.red ((g : F) / t) ∈ W.1 := by
    apply (W.1.valuation_le_one_iff _).1
    have hp : 0 < W.1.valuation (G.red t) := lt_of_le_of_ne zero_le (Ne.symm hvrt)
    rw [hmul, map_mul] at h3
    exact le_of_mul_le_mul_left (by simpa using h3) hp
  refine ⟨⟨(g : F) / t, hqA, hW1, fun V' hV' => ?_⟩, ?_⟩
  · by_cases hVP : V' = P
    · subst hVP
      apply (V'.1.valuation_le_one_iff _).1
      rw [map_div₀]
      exact div_le_one_of_le₀ hgt zero_le
    · have hVd := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ G.fun_F V'
      have hvt : V'.1.valuation t = 1 := by
        have hle : V'.1.valuation t ≤ 1 := (V'.1.valuation_le_one_iff _).2 (ht.2.2 V' hV')
        refine le_antisymm hle (not_lt.1 fun hlt => hVP ?_)
        exact (hex.2.2.2.2 0 O.zero_mem (by simp)).2 V' P hVd hPd hV' hPW (by simpa using hlt) hPt0
      apply (V'.1.valuation_le_one_iff _).1
      rw [map_div₀, hvt, div_one]
      exact (V'.1.valuation_le_one_iff _).2 (hgV V' hV')
  · show (g : F) = t * ((g : F) / t)
    rw [mul_div_cancel₀ _ ht0]

private theorem exists_eq_truncation_add_pow_mul (G : V.GoodRed E O F Fb) (hE : V.ClosedRk1 E O)
    {W : HPlace (IsLocalRing.ResidueField O) Fb} {t : F} {ex : G.discRing2 W →+* PowerSeries O}
    (hex : G.IsDiscExp2 W t ex) (P : HPlace E F) (hPd : P.deg = 1) (hPW : G.RedAt P W)
    (hPt : IsUnif P t) (htv : G.A.valuation t = 1) (n : ℕ) :
    ∀ g : G.discRing2 W, ∃ h : G.discRing2 W, (g : F) = (∑ i ∈ Finset.range n,
      algebraMap E F ((PowerSeries.coeff i (ex g) : O) : E) * t ^ i) + t ^ n * h := by
  obtain ⟨ht, hX⟩ := hex.1
  induction n with
  | zero => intro g; exact ⟨g, by simp⟩
  | succ n ih =>
    intro g
    set c : O := PowerSeries.coeff 0 (ex g) with hcdef
    set k : G.discRing2 W := ⟨algebraMap E F (c : E), PadicSections.K.RDiscConst_main E O F Fb G W c⟩ with hkdef
    have hk : ex k = PowerSeries.C c := discExpansion_ser_cst G hE hex c
    have h0 : PowerSeries.coeff 0 (ex (g - k)) = 0 := by
      rw [map_sub, hk, map_sub, PowerSeries.coeff_zero_C, ← hcdef, sub_self]
    obtain ⟨g', hg'⟩ := ser_quot G hE hex P hPd hPW hPt htv (g - k) h0
    have hgk : g - k = ⟨t, ht⟩ * g' := Subtype.ext (by simpa using hg')
    have hexg : ex g = PowerSeries.C c + PowerSeries.X * ex g' := by
      have h1 := congrArg ex hgk
      rw [map_sub, map_mul, hk, hX] at h1
      rw [← h1]
      ring
    have hcoef : ∀ i, PowerSeries.coeff (i + 1) (ex g) = PowerSeries.coeff i (ex g') := by
      intro i
      rw [hexg, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
      simp
    obtain ⟨h, hh⟩ := ih g'
    refine ⟨h, ?_⟩
    have hg : (g : F) = algebraMap E F (c : E) + t * g' := by
      have h1 : (g : F) - (k : F) = t * g' := by rw [← hg']; rfl
      have hkv : (k : F) = algebraMap E F (c : E) := rfl
      rw [← h1, hkv]
      ring
    have hs : t * ∑ i ∈ Finset.range n,
        algebraMap E F ((PowerSeries.coeff i (ex g') : O) : E) * t ^ i =
        ∑ i ∈ Finset.range n,
        algebraMap E F ((PowerSeries.coeff (i + 1) (ex g) : O) : E) * t ^ (i + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoef i]
      ring
    rw [hg, hh, Finset.sum_range_succ', ← hs, ← hcdef]
    ring

theorem discExpansionEqAdicExpansion_holds : DiscExpansionEqAdicExpansion := by
  intro E _ O F _ _ Fb _ _ G hE _hND W _hW t ex hex P hPd hPW hPt f n
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero P hPt (by rw [h, map_zero])
  have htv := valuation_parameter_eq_one_of_discExpansion G hex ht0
  obtain ⟨h, hh⟩ := exists_eq_truncation_add_pow_mul G hE hex P hPd hPW hPt htv n f
  rw [hh, add_sub_cancel_left, map_mul, map_pow]
  exact mul_le_of_le_one_right' ((P.1.valuation_le_one_iff _).2 (h.2.2.2 P hPW))

end Y
end PadicSections
