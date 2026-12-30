import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.GramEntryBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.Pigeonhole
set_option autoImplicit false
open Complex Filter Topology Metric
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4e

theorem gram_sub (f : Fin 3 → Fin 3 → ℝ) (R : Finset (Fin 3)) :
    ∑ i, ∑ j, (if i ∈ R then (1 : ℝ) else 0) * (if j ∈ R then (1 : ℝ) else 0) * f i j = ∑ i ∈ R, ∑ j ∈ R, f i j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
  have h1 : Finset.univ.filter (· ∈ R) = R := by ext; simp
  rw [h1]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ R), ∑ j, (if i ∈ R then (1 : ℝ) else 0) *
      (if j ∈ R then (1 : ℝ) else 0) * f i j = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_filter] at hi
      simp [hi.2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R), h1]
  have h3 : ∑ j ∈ Finset.univ.filter (fun j => ¬ j ∈ R), (if i ∈ R then (1 : ℝ) else 0) *
      (if j ∈ R then (1 : ℝ) else 0) * f i j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [Finset.mem_filter] at hj
      simp [hj.2]
  rw [h3, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [hi, hj]

def hh {Fm : Type} (gf : Fm → Fm → ℂ → ℂ) (p : Fin 3 → Fm) (t : Fin 3 → ℝ) (i j : Fin 3) (w : ℂ) : ℂ :=
  gf (p i) (p j) (w + ((t i - t j : ℝ) : ℂ) * I)

def ShiftedGramFunction {Fm : Type} (gf : Fm → Fm → ℂ → ℂ) (p : Fin 3 → Fm) (t : Fin 3 → ℝ) (i j : Fin 3) (w : ℂ) : ℂ :=
  hh gf p t i j w / (if p i = p j then w + ((t i - t j : ℝ) : ℂ) * I else 1)

theorem core {Fm : Type} (gf : Fm → Fm → ℂ → ℂ) (p : Fin 3 → Fm) (t : Fin 3 → ℝ) (z₁ z₂ : ℂ)
    (C a B x δ ε lam r₀ : ℝ) (hC : 0 < C) (hPB : GramEntryBoundWith C)
    (hent : ∀ i j, Differentiable ℂ (gf (p i) (p j)))
    (hnz : ∀ i j (z : ℂ), 0 < z.re → gf (p i) (p j) z ≠ 0)
    (hconj : ∀ i j (z : ℂ), gf (p j) (p i) (conj z) = conj (gf (p i) (p j) z))
    (ha : 0 < a) (hgr : ∀ i j, ∀ w ∈ closedBall (a : ℂ) (4 * a), ‖hh gf p t i j w‖ ≤ Real.exp B * ‖hh gf p t i j a‖)
    (hx : 0 < x) (hxa : x ≤ a) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hgram : ∀ c : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * (-(logDeriv (ShiftedGramFunction gf p t i j) x)).re)
    (hz1 : gf (p 0) (p 1) z₁ = 0) (hz2 : gf (p 0) (p 2) z₂ = 0)
    (ht0 : t 0 = 0) (ht1 : t 1 = -z₁.im) (ht2 : t 2 = -z₂.im)
    (hr1 : -r₀ ≤ z₁.re) (hr2 : -r₀ ≤ z₂.re)
    (hε : 0 ≤ ε) (hrad : r₀ + 2 * ε < δ * x) (hlam : 2 * ε < lam)
    (hwin : ∀ i j, ¬ (ε < |t i - t j| ∧ |t i - t j| < lam))
    (hB : 0 ≤ B)
    (hnum : 12 * δ + 9 * (x ^ 2 / lam ^ 2) + 9 * (C * x * B / a) < 1) :
    p 1 = p 2 ∧ z₁ = z₂ ∧ deriv (gf (p 0) (p 1)) z₁ ≠ 0 := by
  by_contra hfail
  have hre1 : z₁.re ≤ 0 := by
    by_contra h
    exact hnz 0 1 z₁ (lt_of_not_ge h) hz1
  have hre2 : z₂.re ≤ 0 := by
    by_contra h
    exact hnz 0 2 z₂ (lt_of_not_ge h) hz2
  have key : ∀ i j, ∃ ρs : Multiset ℂ, (∀ ρ ∈ ρs, ‖ρ‖ ≤ δ * x) ∧
      (∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 (δ * x)) ∧
        ∀ z ∈ closedBall (0 : ℂ) (δ * x), g z ≠ 0 ∧ hh gf p t i j z = (ρs.map fun ρ => z - ρ).prod * g z) ∧
      -(x * (logDeriv (ShiftedGramFunction gf p t i j) x).re) ≤
        (if p i = p j then x ^ 2 / (x ^ 2 + (t i - t j) ^ 2) else 0) - (ρs.card : ℝ) * (1 - δ) / (1 + δ) ^ 2 +
          C * x * B / a := fun i j =>
    hPB (hh gf p t i j) a B x δ (t i - t j) (p i = p j) ((hent i j).comp (differentiable_id.add_const _))
      (fun z hz => hnz i j _ (by simpa [hh] using hz)) ha (hgr i j) hx hxa hδ hδ2
  choose ρs _ hfac hG using key
  choose g hga hgfac using hfac
  have hmem : ∀ i j (w : ℂ), hh gf p t i j w = 0 → ‖w‖ ≤ δ * x → w ∈ ρs i j := fun i j w h0 hw =>
    zero_mem (hgfac i j) (by simpa using hw) h0
  have hpos : ∀ i j (w : ℂ), hh gf p t i j w = 0 → ‖w‖ ≤ δ * x → 1 ≤ (ρs i j).card := fun i j w h0 hw =>
    Multiset.card_pos_iff_exists_mem.2 ⟨w, hmem i j w h0 hw⟩
  have htwo : ∀ i j (w : ℂ), hh gf p t i j w = 0 → ‖w‖ < δ * x → deriv (hh gf p t i j) w = 0 →
      2 ≤ (ρs i j).card := by
    intro i j w h0 hw hd
    have hin := hmem i j w h0 hw.le
    have hc : ¬ (ρs i j).count w ≤ 1 := fun hc =>
      deriv_ne_zero (hga i j) (hgfac i j) (by simpa using hw) hin hc hd
    have := Multiset.count_le_card w (ρs i j)
    omega
  have hderiv : ∀ i j (w : ℂ), deriv (hh gf p t i j) w = deriv (gf (p i) (p j)) (w + ((t i - t j : ℝ) : ℂ) * I) :=
    fun i j w => deriv_comp_add_const _ _ _
  set eqv : Fin 3 → Fin 3 → Prop := fun i j => p i = p j ∧ |t i - t j| ≤ ε with heqv
  have hsymm : ∀ i j, eqv i j → eqv j i := fun i j h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩
  have htrans : ∀ i j k, eqv i j → eqv j k → eqv i k := by
    intro i j k h1 h2
    refine ⟨h1.1.trans h2.1, ?_⟩
    have h3 : |t i - t k| ≤ 2 * ε := by
      calc |t i - t k| = |(t i - t j) + (t j - t k)| := by ring_nf
        _ ≤ |t i - t j| + |t j - t k| := abs_add_le _ _
        _ ≤ 2 * ε := by linarith [h1.2, h2.2]
    by_contra hc
    exact hwin i k ⟨lt_of_not_ge hc, by linarith⟩
  set κ : ℝ := (1 - δ) / (1 + δ) ^ 2 with hκdef
  have hκ : 1 - 3 * δ ≤ κ := by
    rw [hκdef, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg δ, mul_pos hδ hδ]
  have hlam0 : 0 < lam := by linarith
  have hE : 0 ≤ C * x * B / a := by positivity
  have happ : ∀ R : Finset (Fin 3), (∀ i ∈ R, ∀ j ∈ R, i ≠ j → ¬ eqv i j) →
      R.card + 1 ≤ ∑ i ∈ R, ∑ j ∈ R, (ρs i j).card → False := by
    intro R hR hN
    refine count_core R (fun i j => -(x * (logDeriv (ShiftedGramFunction gf p t i j) x).re))
      (fun i j => if p i = p j then x ^ 2 / (x ^ 2 + (t i - t j) ^ 2) else 0) (fun i j => (ρs i j).card)
      κ (C * x * B / a) (x ^ 2 / lam ^ 2) ?_ ?_ ?_ hN ?_ (by positivity) hE ?_
    · have h := hgram (fun i => if i ∈ R then 1 else 0)
      rw [gram_sub] at h
      have : ∑ i ∈ R, ∑ j ∈ R, -(x * (logDeriv (ShiftedGramFunction gf p t i j) x).re) =
          x * ∑ i ∈ R, ∑ j ∈ R, (-(logDeriv (ShiftedGramFunction gf p t i j) x)).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.neg_re]
        ring
      rw [this]
      exact mul_nonneg hx.le h
    · intro i _ j _
      have := hG i j
      have e : ((ρs i j).card : ℝ) * (1 - δ) / (1 + δ) ^ 2 = ((ρs i j).card : ℝ) * κ := by rw [hκdef]; ring
      linarith
    · intro i hi j hj
      by_cases hij : i = j
      · subst hij
        have : x ^ 2 / (x ^ 2 + (t i - t i) ^ 2) = 1 := by
          rw [sub_self, zero_pow two_ne_zero, add_zero, div_self (by positivity)]
        rw [if_pos rfl, if_pos rfl, this]
      · rw [if_neg hij]
        have hne := hR i hi j hj hij
        by_cases hp : p i = p j
        · rw [if_pos hp]
          have hfar : lam ≤ |t i - t j| := by
            by_contra hc
            have hnear : ¬ |t i - t j| ≤ ε := fun h => hne ⟨hp, h⟩
            exact hwin i j ⟨lt_of_not_ge hnear, lt_of_not_ge hc⟩
          have hsq : lam ^ 2 ≤ (t i - t j) ^ 2 := by
            rw [← sq_abs (t i - t j)]
            exact pow_le_pow_left₀ hlam0.le hfar 2
          apply div_le_div₀ (by positivity) le_rfl (by positivity)
          nlinarith [sq_nonneg x]
        · rw [if_neg hp]
          positivity
    · rw [hκdef]; exact div_nonneg (by linarith) (by positivity)
    · have hc : (R.card : ℝ) ≤ 3 := by
        have : R.card ≤ 3 := (Finset.card_le_univ R).trans (by simp)
        exact_mod_cast this
      have hc0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
      nlinarith
  have hw1 : (z₁.re : ℂ) + ((t 0 - t 1 : ℝ) : ℂ) * I = z₁ := by
    apply Complex.ext <;> simp [ht0, ht1]
  have hw1' : (z₁.re : ℂ) + ((t 1 - t 0 : ℝ) : ℂ) * I = conj z₁ := by
    apply Complex.ext <;> simp [ht0, ht1]
  have hw2 : (z₂.re : ℂ) + ((t 0 - t 2 : ℝ) : ℂ) * I = z₂ := by
    apply Complex.ext <;> simp [ht0, ht2]
  have hw2' : (z₂.re : ℂ) + ((t 2 - t 0 : ℝ) : ℂ) * I = conj z₂ := by
    apply Complex.ext <;> simp [ht0, ht2]
  have h01 : hh gf p t 0 1 (z₁.re : ℂ) = 0 := by simp only [hh]; rw [hw1, hz1]
  have h10 : hh gf p t 1 0 (z₁.re : ℂ) = 0 := by simp only [hh]; rw [hw1', hconj 0 1, hz1, map_zero]
  have h02 : hh gf p t 0 2 (z₂.re : ℂ) = 0 := by simp only [hh]; rw [hw2, hz2]
  have h20 : hh gf p t 2 0 (z₂.re : ℂ) = 0 := by simp only [hh]; rw [hw2', hconj 0 2, hz2, map_zero]
  have hn1 : ‖(z₁.re : ℂ)‖ ≤ r₀ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre1]; linarith
  have hn2 : ‖(z₂.re : ℂ)‖ ≤ r₀ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre2]; linarith
  have hsmall : r₀ + ε < δ * x := by linarith
  have hb1 : ‖(z₁.re : ℂ)‖ ≤ δ * x := by linarith
  have hb2 : ‖(z₂.re : ℂ)‖ ≤ δ * x := by linarith
  have hz1n : ‖z₁‖ ≤ r₀ + |t 0 - t 1| := by
    calc ‖z₁‖ ≤ |z₁.re| + |z₁.im| := Complex.norm_le_abs_re_add_abs_im z₁
      _ ≤ r₀ + |t 0 - t 1| := by
        rw [abs_of_nonpos hre1, ht0, ht1]; simp; linarith
  have hz2n : ‖z₂‖ ≤ r₀ + |t 0 - t 2| := by
    calc ‖z₂‖ ≤ |z₂.re| + |z₂.im| := Complex.norm_le_abs_re_add_abs_im z₂
      _ ≤ r₀ + |t 0 - t 2| := by
        rw [abs_of_nonpos hre2, ht0, ht2]; simp; linarith
  have hself : ∀ (z : ℂ), hh gf p t 0 0 z = gf (p 0) (p 0) z := fun z => by simp [hh]
  by_cases e01 : eqv 0 1 <;> by_cases e02 : eqv 0 2 <;> by_cases e12 : eqv 1 2
  ·
    have hz1' : hh gf p t 0 0 z₁ = 0 := by rw [hself, ← hz1, ← e01.1]
    have hz2' : hh gf p t 0 0 z₂ = 0 := by rw [hself, ← hz2, ← e02.1]
    have hb1' : ‖z₁‖ < δ * x := by linarith [e01.2]
    have hb2' : ‖z₂‖ ≤ δ * x := by linarith [e02.2]
    have h2 : 2 ≤ (ρs 0 0).card := by
      by_cases hzz : z₁ = z₂
      · have hd : deriv (gf (p 0) (p 1)) z₁ = 0 := by
          by_contra hd
          exact hfail ⟨e01.1.symm.trans e02.1, hzz, hd⟩
        refine htwo 0 0 z₁ hz1' hb1' ?_
        rw [hderiv, sub_self, Complex.ofReal_zero, zero_mul, add_zero, ← hd, ← e01.1]
      · exact two_le_card (hmem 0 0 z₁ hz1' hb1'.le) (hmem 0 0 z₂ hz2' hb2') hzz
    refine happ {0} (by intro i hi j hj hij; simp at hi hj; rw [hi, hj] at hij; exact absurd rfl hij) ?_
    simp
    omega
  · exact e12 (htrans 1 0 2 (hsymm 0 1 e01) e02)
  · exact e02 (htrans 0 1 2 e01 e12)
  ·
    have hz1' : hh gf p t 0 0 z₁ = 0 := by rw [hself, ← hz1, ← e01.1]
    have hb1' : ‖z₁‖ ≤ δ * x := by linarith [e01.2]
    refine happ {0, 2} ?_ ?_
    · intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact e02
      · exact fun h => e02 (hsymm _ _ h)
      · exact absurd rfl hij
    · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      have := hpos 0 0 z₁ hz1' hb1'
      have := hpos 0 2 _ h02 hb2
      have := hpos 2 0 _ h20 hb2
      simp
      omega
  · exact e01 (htrans 0 2 1 e02 (hsymm 1 2 e12))
  ·
    have hz2' : hh gf p t 0 0 z₂ = 0 := by rw [hself, ← hz2, ← e02.1]
    have hb2' : ‖z₂‖ ≤ δ * x := by linarith [e02.2]
    refine happ {0, 1} ?_ ?_
    · intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact e01
      · exact fun h => e01 (hsymm _ _ h)
      · exact absurd rfl hij
    · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      have := hpos 0 0 z₂ hz2' hb2'
      have := hpos 0 1 _ h01 hb1
      have := hpos 1 0 _ h10 hb1
      simp
      omega
  ·
    set w₂ : ℂ := z₂ - ((t 0 - t 1 : ℝ) : ℂ) * I with hw₂
    have hw₂z : w₂ + ((t 0 - t 1 : ℝ) : ℂ) * I = z₂ := by rw [hw₂]; ring
    have h01' : hh gf p t 0 1 w₂ = 0 := by simp only [hh]; rw [hw₂z, ← hz2, ← e12.1]
    have hbw : ‖w₂‖ ≤ δ * x := by
      have : ‖w₂‖ ≤ |w₂.re| + |w₂.im| := Complex.norm_le_abs_re_add_abs_im w₂
      have hre : w₂.re = z₂.re := by simp [hw₂]
      have him : w₂.im = t 1 - t 2 := by simp [hw₂, ht0, ht1, ht2]; ring
      rw [hre, him, abs_of_nonpos hre2] at this
      linarith [e12.2]
    have h2 : 2 ≤ (ρs 0 1).card := by
      by_cases hzz : (z₁.re : ℂ) = w₂
      · have hz12 : z₁ = z₂ := by rw [← hw1, ← hw₂z, hzz]
        have hd : deriv (gf (p 0) (p 1)) z₁ = 0 := by
          by_contra hd
          exact hfail ⟨e12.1, hz12, hd⟩
        refine htwo 0 1 _ h01 (by linarith) ?_
        rw [hderiv, hw1, hd]
      · exact two_le_card (hmem 0 1 _ h01 hb1) (hmem 0 1 w₂ h01' hbw) hzz
    refine happ {0, 1} ?_ ?_
    · intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact e01
      · exact fun h => e01 (hsymm _ _ h)
      · exact absurd rfl hij
    · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      have := hpos 1 0 _ h10 hb1
      simp
      omega
  ·
    refine happ Finset.univ ?_ ?_
    · intro i _ j _ hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | exact e01 | exact e02 | exact e12
        | exact fun h => e01 (hsymm _ _ h) | exact fun h => e02 (hsymm _ _ h) | exact fun h => e12 (hsymm _ _ h)
    · have := hpos 0 1 _ h01 hb1
      have := hpos 1 0 _ h10 hb1
      have := hpos 0 2 _ h02 hb2
      have := hpos 2 0 _ h20 hb2
      simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three]
      omega
end ArtinGaloisProofs.a4e
