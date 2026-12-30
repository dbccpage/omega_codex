import Gln.ForMathlib.Height.Absolute
import Gln.ForMathlib.Polynomial.Multivariate.TaylorMatrix
import Gln.ForMathlib.NumberField.Presentation.Bezoutian
import Gln.GaussianModel.AbcAndZeta.WittVanishing.CriticalValue.Defs
import Gln.GaussianModel.AbcAndZeta.WittVanishing.CriticalValue.SeparatingPolynomial
import Gln.GaussianModel.AbcAndZeta.WittVanishing.CriticalValue.ShortRelations
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module Finset MvPolynomial WittVanishing.IntegerVarPolynomial

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem BoundsDegreeDiscr.boundsHouses {X : ℝ} (h : BoundsDegreeDiscr F X) {S : Finset (𝓞 F)}
    {j : ℕ}
    (card_lt : #S < j) (house_le : ∀ x ∈ S, house (x : F) ≤ X ^ j) : BoundsHouses S (X ^ j) where
  __ := h.mono (le_self_pow₀ h.one_le (by omega))
  house_le := house_le
  card_lt := by
    grw [← h.two_le]
    exact_mod_cast card_lt.trans Nat.lt_two_pow_self

theorem BoundsHouses.exists_int_approx_near_rat_approx {S₀ : Finset (𝓞 F)} {Y : ℝ}
    {Γ : IntegerVarPolynomial F} {j k K r : ℕ} (hS₀ : BoundsHouses S₀ Y)
    (Γ_short : IsShort (𝓞 F) S₀ Y j Γ) (separates : SeparatesConjugates Γ) (value_ne : value Γ ≠ 0)
    (hn : 0 < n) (hr : 2 * finrank ℚ F ≤ 2 ^ r) (level_lt : n * j < k)
    (card_lt : #S₀ + (r + 3) ^ 2 < k) (le_K : 8 * n * k ≤ K) :
    ∃ S : Finset (𝓞 F), #S < k ∧ BoundsHouses S (Y ^ k) ∧ ∀ x : 𝓞 F, IsCriticalValue n x →
      ∀ p ∈ ofDegreeLE ℚ S₀ k, p - C (x : F) ∈ vanishingIdealAt ^ n →
        ∃ c ∈ ofDegreeLE ℤ S K, c - C (x : F) ∈ vanishingIdealAt ^ n ∧
          houseNorm (c - p) ≤ (Y ^ k) ^ (2 * K) := by
  classical
  obtain ⟨a, value_eq⟩ : ∃ a : 𝓞 F, a = value (Γ ^ n) := exists_coe_eq_value (Γ_short.pow n).mem
  have one_le := hS₀.one_le
  have le_pow : Y ≤ Y ^ k := le_self_pow₀ one_le level_lt.ne_bot
  have ha : BoundsResidues (Y ^ k) a :=
    { ne_zero := fun zero => pow_ne_zero n value_ne (by simpa [zero] using value_eq.symm)
      mul_le := by
        grw [value_eq, (Γ_short.pow n).house_value_le, hS₀.field_le, ← pow_succ']
        exact pow_le_pow_right₀ one_le level_lt }
  obtain ⟨G, card_G, G_le, generates⟩ := ha.exists_eq_value_add_mul (l := r) (by omega)
  obtain ⟨U, card_U, U_le, small⟩ := ha.exists_one_mem_smallMultiples hr
  rw [value_eq, map_pow] at generates small
  let S := S₀ ∪ G ∪ U
  obtain ⟨S₀_subset, G_subset⟩ : S₀ ⊆ S ∧ G ⊆ S := union_subset_iff.1 subset_union_left
  have few : #S < k := by linarith [card_union_le S₀ G, card_union_le (S₀ ∪ G) U]
  have hS : BoundsHouses S (Y ^ k) := hS₀.boundsHouses few <| by
    simpa only [S, forall_mem_union] using
      ⟨⟨fun x hx => (hS₀.house_le x hx).trans le_pow, G_le⟩, U_le⟩
  obtain ⟨G_level, U_level⟩ : (r + 2) * r ≤ k ∧ (r + 3) * 2 + 2 * r + 1 ≤ k := by grind
  have short : IsShort (𝓞 F) S (Y ^ k) k (Γ ^ n) :=
    (Γ_short.pow n).mono one_le level_lt.le S₀_subset le_pow
  have one_mem : 1 ∈ smallMultiples S (Y ^ k) (value Γ ^ n) k :=
    smallMultiples_mono hS.one_le U_level subset_union_right small
  have values (y : 𝓞 F) : ∃ c ∈ ofDegreeLE ℤ S k, value c = y := by
    obtain ⟨c, hc, q, y_eq⟩ := generates y
    refine ⟨c + trace (q • Γ ^ n), add_mem (ofDegreeLE_mono G_level G_subset hc)
      (trace_mem_ofDegreeLE_int (Submodule.smul_mem _ q short.mem)), ?_⟩
    rw [map_add, separates.value_trace_smul_pow hn, y_eq, mul_comm]
  refine ⟨S, few, hS, fun x hx p hp p_near => ?_⟩
  obtain ⟨c, hc, c_near⟩ := hx.exists_mem_ofDegreeLE values
  have degree_le : p - c ∈ ofDegreeLE ℚ S (2 * n * k) :=
    sub_mem (ofDegreeLE_mono (by nlinarith) S₀_subset hp) (mem_ofDegreeLE_of_tower ℚ hc)
  have relation : p - c ∈ shortRelations S (Y ^ k) n K :=
    shortRelations_mono hS.one_le le_rfl (by nlinarith [level_lt.pos]) <|
      mem_shortRelations_of_one_mem_smallMultiples hS separates short hn one_mem
        (by simpa using sub_mem p_near c_near) degree_le
  obtain ⟨q, hq, vanishes, q_near⟩ := exists_near_of_mem_shortRelations hS relation
  exact ⟨c + q, add_mem (ofDegreeLE_mono (by linarith) subset_rfl hc) hq,
    by simpa [add_sub_right_comm] using add_mem c_near vanishes,
    by rwa [show c + q - p = q - (p - c) by ring]⟩

theorem BoundsDegreeDiscr.exists_small_interpolant_of_isCriticalValue {X : ℝ}
    (h : BoundsDegreeDiscr F X) (hn : 0 < n) {r : ℕ} (hr : 2 * finrank ℚ F ≤ 2 ^ r)
    (le_r : 1000 * n ≤ r) :
    ∃ S : Finset (𝓞 F), #S ≤ r ^ 3 ∧ BoundsHouses S (X ^ r ^ 5) ∧ ∀ x : 𝓞 F, IsCriticalValue n x →
      ∃ c ∈ ofDegreeLE ℤ S (r ^ 4), c - C (x : F) ∈ vanishingIdealAt ^ n ∧
        houseNorm c ≤ 3 ^ r ^ 3 * house (x : F) + X ^ (2 * r ^ 9) := by
  have le_sq : 1000 * r ≤ r ^ 2 := by nlinarith
  have le_cube : 1000 * n * r ^ 2 ≤ r ^ 3 := by grw [le_r, ← pow_succ']
  obtain ⟨S₀, card₀, house₀, frame⟩ := h.exists_finset_rat_approx_houseNorm_le (l := r) (by omega)
  have hS₀ : BoundsHouses S₀ (X ^ r ^ 2) := h.boundsHouses (by omega) fun x hx =>
    (house₀ x hx).trans (pow_le_pow_right₀ h.one_le (by omega))
  have rational (P) (hP : P ∈ ofDegreeLE F S₀ 1) :
      ∃ p ∈ ofDegreeLE ℚ S₀ (1 + 36 * r), p - P ∈ vanishingIdealAt ^ 2 :=
    (frame (by omega) P hP).imp fun _ => .imp_right And.left
  obtain ⟨Γ, Γ_short, separates, value_ne⟩ := exists_bezoutian hS₀ rational
  have level_lt : n * (#S₀ * (3 * (1 + 36 * r) + 5)) < r ^ 3 :=
    calc _ ≤ n * (2 * r * (116 * r)) := by gcongr; omega
      _ < r ^ 3 := by linarith [Nat.mul_pos hn (show 0 < r ^ 2 by omega)]
  have few : #S₀ + (r + 3) ^ 2 < r ^ 3 := by nlinarith
  have degree_le : 8 * n * r ^ 3 ≤ r ^ 4 := by grw [show 8 * n ≤ r by omega, ← pow_succ']
  obtain ⟨S, card_lt, hS, rounding⟩ :=
    hS₀.exists_int_approx_near_rat_approx Γ_short separates value_ne hn hr level_lt few degree_le
  rw [← pow_mul, ← pow_add] at hS
  refine ⟨S, card_lt.le, hS, fun x hx => ?_⟩
  have frame_le : (n + 1) ^ 2 * (2 * r + 2) ≤ r ^ 3 :=
    calc _ ≤ 2 * n * r * (3 * r) := by grw [sq]; gcongr <;> omega
      _ ≤ r ^ 3 := by linarith
  obtain ⟨p, hp, p_near, p_le⟩ := frame (j := 0) frame_le _ (C_mem_ofDegreeLE (x : F))
  obtain ⟨c, hc, c_near, close⟩ := rounding x hx p (by simpa using hp) p_near
  refine ⟨c, hc, c_near, ?_⟩
  calc houseNorm c = houseNorm (p + (c - p)) := by rw [add_sub_cancel]
    _ ≤ 3 ^ r ^ 3 * house (x : F) + ((X ^ r ^ 2) ^ r ^ 3) ^ (2 * r ^ 4) := by
        grw [map_add_le_add, p_le, close, houseNorm_C]
    _ = _ := by ring

theorem IntegerVarPolynomial.exists_taylorMatrix_mulVec_eq {S : Finset (𝓞 F)} {k d : ℕ}
    {g : Fin k ↪ 𝓞 F} (hg : ↑S ⊆ Set.range g)
    {P : IntegerVarPolynomial F} {x : 𝓞 F} (hP : P ∈ ofDegreeLE ℤ S d)
    (vanishes : P - C (x : F) ∈ vanishingIdealAt ^ n) :
    ∃ c : (Fin k → Fin (d + 1)) → ℤ,
      (∀ e, ∑ i, (e i : ℕ) < n →
        (taylorMatrix (g · : _ → F)).mulVec (c ·) e = if e = 0 then (x : F) else 0) ∧
      ∀ e, |(c e : ℝ)| * Real.exp (∑ i, (e i : ℕ) * logHouse (g i)) ≤ houseNorm P := by
  classical
  obtain ⟨subset, integral⟩ := mem_ofDegreeLE.1 hP
  choose c hc using integral
  refine ⟨c ∘ boxExponent g, fun e lt => ?_, fun e => ?_⟩
  ·
    have degree_eq : (boxExponent g e).degree = ∑ i, (e i : ℕ) :=
      sum_boxExponent g (f := fun _ a => a) fun _ => rfl
    have zero_iff : 0 = boxExponent g e ↔ e = 0 := by
      rw [eq_comm, ← Finsupp.degree_eq_zero_iff, degree_eq]
      simp [funext_iff]
    have inside (m) (hm : m ∈ P.support) : ↑m.support ⊆ Set.range g ∧ m.degree < d + 1 :=
      (support_subset_and_degree_le (subset hm)).imp (coe_subset.2 · |>.trans hg) Nat.lt_succ_of_le
    have low : (taylor (↑) P).coeff (boxExponent g e) = if e = 0 then (x : F) else 0 := by
      simpa [sub_eq_zero, coeff_C, zero_iff] using
        (mem_pow_idealOfVars_iff' ..).1 (mem_vanishingIdealAt_pow.1 vanishes) _
          (degree_eq.trans_lt lt)
    rw [← low, coeff_taylor_boxExponent g _ inside]
    simp [← hc, Function.comp_def]
  ·
    let term (m) := house (P.coeff m) * houseWeight m
    have nonneg (m) : 0 ≤ term m := mul_nonneg (house_nonneg _) (Real.exp_nonneg _)
    have term_le (m) : term m ≤ houseNorm P := by
      by_cases mem : m ∈ P.support
      · exact single_le_sum (fun m _ => nonneg m) mem
      · simp [term, notMem_support_iff.1 mem, house]
    simpa [term, houseWeight, ← hc, sum_boxExponent] using term_le (boxExponent g e)

end WittVanishing
