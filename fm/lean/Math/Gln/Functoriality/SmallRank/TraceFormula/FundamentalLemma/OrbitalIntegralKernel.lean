import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisInduction
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteFourierExpansion
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.OrbitalIntegralFormula

def Up (f : ℤ → ℂ) : ℂ := ∑ᶠ k : ℤ, if 0 ≤ k then f k else 0
def NegativeIndexSum (f : ℤ → ℂ) : ℂ := ∑ᶠ k : ℤ, if k < 0 then f k else 0

lemma fin_ite (P : ℤ → Prop) [DecidablePred P] {f : ℤ → ℂ} (hf : {k : ℤ | P k ∧ f k ≠ 0}.Finite) :
    (Function.support fun k => if P k then f k else 0).Finite := by
  refine hf.subset fun k hk => ?_
  simp only [Function.mem_support] at hk
  by_cases h : P k
  · simp only [h, if_true] at hk; exact ⟨h, hk⟩
  · simp [h] at hk

lemma finsum_shift (g : ℤ → ℂ) (i : ℤ) : ∑ᶠ k : ℤ, g (k + i) = ∑ᶠ k : ℤ, g k :=
  finsum_comp_equiv (Equiv.addRight i)

lemma shift_up (f : ℤ → ℂ) : Up (fun k => f (k + 1)) = ∑ᶠ k : ℤ, if 1 ≤ k then f k else 0 := by
  unfold Up
  rw [← finsum_shift (fun k : ℤ => if 1 ≤ k then f k else 0) 1]
  refine finsum_congr fun k => ?_
  by_cases h : 0 ≤ k
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

lemma shift_dn (f : ℤ → ℂ) : NegativeIndexSum (fun k => f (k + 1)) = ∑ᶠ k : ℤ, if k < 1 then f k else 0 := by
  unfold NegativeIndexSum
  rw [← finsum_shift (fun k : ℤ => if k < 1 then f k else 0) 1]
  refine finsum_congr fun k => ?_
  by_cases h : k < 0
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

lemma up_sub {f : ℤ → ℂ} (hf : {k : ℤ | 0 ≤ k ∧ f k ≠ 0}.Finite) : Up f - Up (fun k => f (k + 1)) = f 0 := by
  rw [shift_up]; unfold Up
  have h1 := fin_ite (fun k : ℤ => 0 ≤ k) hf
  have h2 : (Function.support fun k : ℤ => if 1 ≤ k then f k else 0).Finite :=
    fin_ite (fun k : ℤ => 1 ≤ k) (hf.subset fun k hk => ⟨by have := hk.1; omega, hk.2⟩)
  rw [← finsum_sub_distrib h1 h2, finsum_eq_single _ (0 : ℤ)]
  · simp
  · intro k hk
    by_cases h : 1 ≤ k
    · rw [if_pos h, if_pos (by omega)]; simp
    · rw [if_neg h, if_neg (by omega)]; simp

lemma dn_sub {f : ℤ → ℂ} (hf : {k : ℤ | k < 0 ∧ f k ≠ 0}.Finite) : NegativeIndexSum (fun k => f (k + 1)) - NegativeIndexSum f = f 0 := by
  rw [shift_dn]; unfold NegativeIndexSum
  have h1 := fin_ite (fun k : ℤ => k < 0) hf
  have h2 : (Function.support fun k : ℤ => if k < 1 then f k else 0).Finite := by
    refine fin_ite (fun k : ℤ => k < 1) ((hf.union (Set.finite_singleton (0 : ℤ))).subset fun k hk => ?_)
    by_cases h : k = 0
    · exact Or.inr h
    · exact Or.inl ⟨by have := hk.1; omega, hk.2⟩
  rw [← finsum_sub_distrib h2 h1, finsum_eq_single _ (0 : ℤ)]
  · simp
  · intro k hk
    by_cases h : k < 0
    · rw [if_pos h, if_pos (by omega)]; simp
    · rw [if_neg h, if_neg (by omega)]; simp

lemma up_add_dn {f : ℤ → ℂ} (hf : {k : ℤ | 0 ≤ k ∧ f k ≠ 0}.Finite) (hg : {k : ℤ | k < 0 ∧ f k ≠ 0}.Finite) :
    Up f + NegativeIndexSum f = ∑ᶠ k : ℤ, f k := by
  unfold Up NegativeIndexSum
  rw [← finsum_add_distrib (fin_ite (fun k : ℤ => 0 ≤ k) hf) (fin_ite (fun k : ℤ => k < 0) hg)]
  refine finsum_congr fun k => ?_
  by_cases h : 0 ≤ k
  · rw [if_pos h, if_neg (by omega)]; simp
  · rw [if_neg h, if_pos (by omega)]; simp

lemma up_smul (s : ℂ) (hs : s ≠ 0) (f : ℤ → ℂ) : Up (fun k => s * f k) = s * Up f := by
  unfold Up
  have := smul_finsum (M := ℂ) s (fun k : ℤ => if 0 ≤ k then f k else 0)
  simp only [smul_eq_mul] at this
  rw [this]; refine finsum_congr fun k => ?_
  split_ifs <;> simp

lemma dn_smul (s : ℂ) (hs : s ≠ 0) (f : ℤ → ℂ) : NegativeIndexSum (fun k => s * f k) = s * NegativeIndexSum f := by
  unfold NegativeIndexSum
  have := smul_finsum (M := ℂ) s (fun k : ℤ => if k < 0 then f k else 0)
  simp only [smul_eq_mul] at this
  rw [this]; refine finsum_congr fun k => ?_
  split_ifs <;> simp

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def tm (p : K) (s : ℂ) (Φ : K × K → ℂ) (x y : K) (k : ℤ) : ℂ := s ^ k * Φ (p ^ k * x, p ^ (-k) * y)

lemma far_up {p : K} (hp0 : p ≠ 0) (hp1 : ‖p‖ < 1) (R : ℝ) {y : K} (hy : y ≠ 0) :
    ∃ N : ℤ, ∀ k : ℤ, N ≤ k → R < ‖p ^ (-k) * y‖ := by
  have hq : 1 < ‖p‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.2 hp0)).2 hp1
  have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ‖y‖) hq
  refine ⟨n, fun k hk => ?_⟩
  rw [norm_mul, norm_zpow, zpow_neg, ← inv_zpow]
  have : ‖p‖⁻¹ ^ (n : ℤ) ≤ ‖p‖⁻¹ ^ k := zpow_le_zpow_right₀ hq.le hk
  rw [zpow_natCast] at this
  rw [div_lt_iff₀ hyp] at hn
  nlinarith

lemma far_dn {p : K} (hp0 : p ≠ 0) (hp1 : ‖p‖ < 1) (R : ℝ) {x : K} (hx : x ≠ 0) :
    ∃ N : ℤ, ∀ k : ℤ, k ≤ N → R < ‖p ^ k * x‖ := by
  obtain ⟨N, h⟩ := far_up hp0 hp1 R hx
  refine ⟨-N, fun k hk => ?_⟩
  have := h (-k) (by omega)
  simpa using this

section main
variable {p : K} {s : ℂ} {Φ : K × K → ℂ} {r R : ℝ}

lemma fin_up (hp0 : p ≠ 0) (hp1 : ‖p‖ < 1) (hsup : ∀ a b, Φ (a, b) ≠ 0 → ‖a‖ ≤ R ∧ ‖b‖ ≤ R) (x : K) {y : K} (hy : y ≠ 0) :
    {k : ℤ | 0 ≤ k ∧ tm p s Φ x y k ≠ 0}.Finite := by
  obtain ⟨N, h⟩ := far_up hp0 hp1 R hy
  refine (Set.finite_Ico (0 : ℤ) N).subset fun k hk => ⟨hk.1, ?_⟩
  by_contra hc
  have := (hsup _ _ (right_ne_zero_of_mul hk.2)).2
  linarith [h k (by omega)]

lemma fin_dn (hp0 : p ≠ 0) (hp1 : ‖p‖ < 1) (hsup : ∀ a b, Φ (a, b) ≠ 0 → ‖a‖ ≤ R ∧ ‖b‖ ≤ R) {x : K} (y : K) (hx : x ≠ 0) :
    {k : ℤ | k < 0 ∧ tm p s Φ x y k ≠ 0}.Finite := by
  obtain ⟨N, h⟩ := far_dn hp0 hp1 R hx
  refine (Set.finite_Ioo N (0 : ℤ)).subset fun k hk => ⟨?_, hk.1⟩
  by_contra hc
  have := (hsup _ _ (right_ne_zero_of_mul hk.2)).1
  linarith [h k (by omega)]

lemma orbitalTerm_shift (hp0 : p ≠ 0) (hs : s ≠ 0) (x y : K) (k : ℤ) :
    s * tm p s Φ (p * x) (p⁻¹ * y) k = tm p s Φ x y (k + 1) := by
  unfold tm
  have e1 : p ^ k * (p * x) = p ^ (k + 1) * x := by rw [zpow_add_one₀ hp0]; ring
  have e2 : p ^ (-k) * (p⁻¹ * y) = p ^ (-(k + 1)) * y := by
    rw [neg_add, zpow_add₀ hp0, zpow_neg_one]; ring
  rw [e1, e2, zpow_add_one₀ hs]; ring

lemma finsum_orbitalTerm_eq_zero (hp0 : p ≠ 0) (hs : s ≠ 0) (hinv : ∀ u : K, ‖u‖ = 1 → ∀ x y, Φ (u * x, u⁻¹ * y) = Φ (x, y))
    (hdisc : ∀ x : K, x ≠ 0 → ∃ (j : ℤ) (u : K), ‖u‖ = 1 ∧ x = p ^ j * u)
    (horb : ∀ c : K, c ≠ 0 → ∑ᶠ j : ℤ, s ^ j * Φ (p ^ j, c * p ^ (-j)) = 0) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∑ᶠ k : ℤ, tm p s Φ x y k = 0 := by
  obtain ⟨i, u, hu, rfl⟩ := hdisc x hx
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have key : ∀ k : ℤ, tm p s Φ (p ^ i * u) y k =
      s ^ (-i) * (s ^ (k + i) * Φ (p ^ (k + i), (p ^ i * u * y) * p ^ (-(k + i)))) := by
    intro k
    unfold tm
    have e1 : p ^ k * (p ^ i * u) = u * p ^ (k + i) := by rw [zpow_add₀ hp0]; ring
    have e2 : p ^ (-k) * y = u⁻¹ * ((p ^ i * u * y) * p ^ (-(k + i))) := by
      rw [neg_add, zpow_add₀ hp0, zpow_neg p i]
      field_simp
    rw [e1, e2, hinv u hu, ← mul_assoc (s ^ (-i)), ← zpow_add₀ hs]
    congr 2; ring
  rw [finsum_congr key]
  have := smul_finsum (M := ℂ) (s ^ (-i)) (fun k : ℤ => s ^ (k + i) * Φ (p ^ (k + i), (p ^ i * u * y) * p ^ (-(k + i))))
  simp only [smul_eq_mul] at this
  have e3 : ∑ᶠ k : ℤ, s ^ (k + i) * Φ (p ^ (k + i), (p ^ i * u * y) * p ^ (-(k + i))) =
      ∑ᶠ j : ℤ, s ^ j * Φ (p ^ j, (p ^ i * u * y) * p ^ (-j)) :=
    finsum_shift (fun j : ℤ => s ^ j * Φ (p ^ j, (p ^ i * u * y) * p ^ (-j))) i
  rw [← this, e3, horb _ (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hp0) hu0) hy), mul_zero]

end main
end UnitaryTraceFormula.OrbitalIntegralFormula
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.OrbitalIntegralFormula
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma norm_eq_of_close {a b : K} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖b‖ ≤ max ‖a‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max a (-(a - b))
    rwa [show a + -(a - b) = b by ring, norm_neg] at this
  have h2 : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max b (a - b)
    simpa using this
  rw [max_eq_left h.le] at h1
  rcases le_max_iff.1 h2 with h3 | h3
  · exact le_antisymm h1 h3
  · linarith

lemma up_congr {f g : ℤ → ℂ} (h : ∀ k, 0 ≤ k → f k = g k) : Up f = Up g := by
  unfold Up; refine finsum_congr fun k => ?_
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, if_pos hk, h k hk]
  · rw [if_neg hk, if_neg hk]

lemma dn_congr {f g : ℤ → ℂ} (h : ∀ k, k < 0 → f k = g k) : NegativeIndexSum f = NegativeIndexSum g := by
  unfold NegativeIndexSum; refine finsum_congr fun k => ?_
  by_cases hk : k < 0
  · rw [if_pos hk, if_pos hk, h k hk]
  · rw [if_neg hk, if_neg hk]

lemma up_ne {f : ℤ → ℂ} (h : Up f ≠ 0) : ∃ k, 0 ≤ k ∧ f k ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have : Up f = Up (fun _ => 0) := up_congr hc
  rw [this]; simp [Up]

lemma dn_ne {f : ℤ → ℂ} (h : NegativeIndexSum f ≠ 0) : ∃ k, k < 0 ∧ f k ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have : NegativeIndexSum f = NegativeIndexSum (fun _ => 0) := dn_congr hc
  rw [this]; simp [NegativeIndexSum]

structure InvariantKernelHypotheses (p : K) (s : ℂ) (Φ : K × K → ℂ) (r R : ℝ) : Prop where
  p0 : p ≠ 0
  p1 : ‖p‖ < 1
  s0 : s ≠ 0
  r0 : 0 < r
  r1 : r ≤ 1
  R1 : 1 ≤ R
  per : ∀ a a' b b', ‖a - a'‖ ≤ r → ‖b - b'‖ ≤ r → Φ (a, b) = Φ (a', b')
  sup : ∀ a b, Φ (a, b) ≠ 0 → ‖a‖ ≤ R ∧ ‖b‖ ≤ R
  inv : ∀ u : K, ‖u‖ = 1 → ∀ x y, Φ (u * x, u⁻¹ * y) = Φ (x, y)
  disc : ∀ x : K, x ≠ 0 → ∃ (j : ℤ) (u : K), ‖u‖ = 1 ∧ x = p ^ j * u
  orb : ∀ c : K, c ≠ 0 → ∑ᶠ j : ℤ, s ^ j * Φ (p ^ j, c * p ^ (-j)) = 0

open Classical in
def OrbitalKernelPrimitive (p : K) (s : ℂ) (Φ : K × K → ℂ) (c0 : ℂ) (z : K × K) : ℂ :=
  if z.2 ≠ 0 then Up (tm p s Φ z.1 z.2) else if z.1 ≠ 0 then -NegativeIndexSum (tm p s Φ z.1 z.2) else c0

section
variable {p : K} {s : ℂ} {Φ : K × K → ℂ} {r R : ℝ} (h : InvariantKernelHypotheses p s Φ r R) (c0 : ℂ)
include h

lemma agree {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : Up (tm p s Φ x y) = -NegativeIndexSum (tm p s Φ x y) := by
  have := up_add_dn (fin_up h.p0 h.p1 h.sup x hy (s := s)) (fin_dn h.p0 h.p1 h.sup y hx (s := s))
  rw [finsum_orbitalTerm_eq_zero h.p0 h.s0 h.inv h.disc h.orb hx hy] at this
  exact eq_neg_of_add_eq_zero_left this

lemma orbitalKernelPrimitive_of_snd_ne_zero (x : K) {y : K} (hy : y ≠ 0) : OrbitalKernelPrimitive p s Φ c0 (x, y) = Up (tm p s Φ x y) := by
  simp [OrbitalKernelPrimitive, hy]

lemma orbitalKernelPrimitive_of_fst_ne_zero {x : K} (y : K) (hx : x ≠ 0) : OrbitalKernelPrimitive p s Φ c0 (x, y) = -NegativeIndexSum (tm p s Φ x y) := by
  by_cases hy : y = 0
  · simp [OrbitalKernelPrimitive, hx, hy]
  · rw [orbitalKernelPrimitive_of_snd_ne_zero h c0 x hy, agree h hx hy]

lemma orbitalKernelPrimitive_zero : OrbitalKernelPrimitive p s Φ c0 (0, 0) = c0 := by simp [OrbitalKernelPrimitive]

lemma pow_le_one {k : ℤ} (hk : 0 ≤ k) : ‖p ^ k‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [zpow_natCast, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h.p1.le

lemma up_loc {x : K} (hx : ‖x‖ ≤ r) (y : K) : Up (tm p s Φ x y) = Up (tm p s Φ 0 y) := by
  refine up_congr fun k hk => ?_
  unfold tm; congr 1
  refine h.per _ _ _ _ ?_ (by simpa using h.r0.le)
  simp only [mul_zero, sub_zero, norm_mul]
  have := pow_le_one h hk
  nlinarith [norm_nonneg x, norm_nonneg (p ^ k)]

lemma dn_loc (x : K) {y : K} (hy : ‖y‖ ≤ r) : NegativeIndexSum (tm p s Φ x y) = NegativeIndexSum (tm p s Φ x 0) := by
  refine dn_congr fun k hk => ?_
  unfold tm; congr 1
  refine h.per _ _ _ _ (by simpa using h.r0.le) ?_
  simp only [mul_zero, sub_zero, norm_mul]
  have := pow_le_one h (k := -k) (by omega)
  nlinarith [norm_nonneg y, norm_nonneg (p ^ (-k))]

lemma ex_small : ∃ x : K, x ≠ 0 ∧ ‖x‖ ≤ r := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h.r0 h.p1
  exact ⟨p ^ n, pow_ne_zero _ h.p0, by rw [norm_pow]; exact hn.le⟩

lemma loc_eq {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxr : ‖x‖ ≤ r) (hyr : ‖y‖ ≤ r) :
    Up (tm p s Φ 0 y) = -NegativeIndexSum (tm p s Φ x 0) := by
  rw [← up_loc h hxr, ← dn_loc h x hyr, agree h hx hy]

lemma orbitalKernelPrimitive_const_near_zero {x0 : K} (hx0 : x0 ≠ 0) (hr0 : ‖x0‖ ≤ r) {x y : K} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    OrbitalKernelPrimitive p s Φ (-NegativeIndexSum (tm p s Φ x0 0)) (x, y) = -NegativeIndexSum (tm p s Φ x0 0) := by
  by_cases h0 : y = 0
  · by_cases h1 : x = 0
    · rw [h0, h1, orbitalKernelPrimitive_zero h]
    · rw [h0, orbitalKernelPrimitive_of_fst_ne_zero h _ _ h1, ← loc_eq h h1 hx0 hx hr0, loc_eq h hx0 hx0 hr0 hr0]
  · rw [orbitalKernelPrimitive_of_snd_ne_zero h _ _ h0, up_loc h hx, loc_eq h hx0 h0 hr0 hy]

lemma cob_y (x : K) {y : K} (hy : y ≠ 0) :
    Φ (x, y) = OrbitalKernelPrimitive p s Φ c0 (x, y) - s * OrbitalKernelPrimitive p s Φ c0 (p * x, p⁻¹ * y) := by
  have hy' : p⁻¹ * y ≠ 0 := mul_ne_zero (inv_ne_zero h.p0) hy
  rw [orbitalKernelPrimitive_of_snd_ne_zero h c0 _ hy, orbitalKernelPrimitive_of_snd_ne_zero h c0 _ hy', ← up_smul s h.s0]
  have e : (fun k => s * tm p s Φ (p * x) (p⁻¹ * y) k) = fun k => tm p s Φ x y (k + 1) := by
    funext k; exact orbitalTerm_shift h.p0 h.s0 x y k
  rw [e, up_sub (fin_up h.p0 h.p1 h.sup x hy)]
  simp [tm]

lemma cob_x {x : K} (y : K) (hx : x ≠ 0) :
    Φ (x, y) = OrbitalKernelPrimitive p s Φ c0 (x, y) - s * OrbitalKernelPrimitive p s Φ c0 (p * x, p⁻¹ * y) := by
  have hx' : p * x ≠ 0 := mul_ne_zero h.p0 hx
  rw [orbitalKernelPrimitive_of_fst_ne_zero h c0 _ hx, orbitalKernelPrimitive_of_fst_ne_zero h c0 _ hx', mul_neg, ← dn_smul s h.s0]
  have e : (fun k => s * tm p s Φ (p * x) (p⁻¹ * y) k) = fun k => tm p s Φ x y (k + 1) := by
    funext k; exact orbitalTerm_shift h.p0 h.s0 x y k
  rw [e, neg_sub_neg, dn_sub (fin_dn h.p0 h.p1 h.sup y hx)]
  simp [tm]

lemma cob {x0 : K} (hx0 : x0 ≠ 0) (hr0 : ‖x0‖ ≤ r) (x y : K) :
    Φ (x, y) = OrbitalKernelPrimitive p s Φ (-NegativeIndexSum (tm p s Φ x0 0)) (x, y) - s * OrbitalKernelPrimitive p s Φ (-NegativeIndexSum (tm p s Φ x0 0)) (p * x, p⁻¹ * y) := by
  by_cases h0 : y = 0
  · by_cases h1 : x = 0
    · have e := cob_x h (-NegativeIndexSum (tm p s Φ x0 0)) 0 hx0
      have hp : ‖p * x0‖ ≤ r := by
        rw [norm_mul]; nlinarith [norm_nonneg x0, norm_nonneg p, h.p1]
      rw [orbitalKernelPrimitive_const_near_zero h hx0 hr0 hr0 (by simpa using h.r0.le)] at e
      have e' : Φ (x0, 0) = Φ (0, 0) := h.per _ _ _ _ (by simpa using hr0) (by simpa using h.r0.le)
      rw [mul_zero, orbitalKernelPrimitive_const_near_zero h hx0 hr0 hp (by simpa using h.r0.le), e'] at e
      rw [h0, h1, e, mul_zero, mul_zero, orbitalKernelPrimitive_zero h]
    · exact cob_x h _ _ h1
  · exact cob_y h _ _ h0

lemma norm_le_of_orbitalKernelPrimitive_ne_zero (c : ℂ) (hc : OrbitalKernelPrimitive p s Φ c (0, 0) = c) {x y : K} (hne : OrbitalKernelPrimitive p s Φ c (x, y) ≠ 0) : ‖x‖ ≤ R ∧ ‖y‖ ≤ R := by
  have R0 : 0 ≤ R := by linarith [h.R1]
  constructor
  · by_cases hx : x = 0
    · simpa [hx] using R0
    · rw [orbitalKernelPrimitive_of_fst_ne_zero h c y hx, neg_ne_zero] at hne
      obtain ⟨k, hk, hk'⟩ := dn_ne hne
      have h1 := (h.sup _ _ (right_ne_zero_of_mul hk')).1
      have h2 := pow_le_one h (k := -k) (by omega)
      have e : x = p ^ (-k) * (p ^ k * x) := by
        rw [← mul_assoc, ← zpow_add₀ h.p0]; simp
      rw [e, norm_mul]
      nlinarith [norm_nonneg (p ^ (-k)), norm_nonneg (p ^ k * x)]
  · by_cases hy : y = 0
    · simpa [hy] using R0
    · rw [orbitalKernelPrimitive_of_snd_ne_zero h c x hy] at hne
      obtain ⟨k, hk, hk'⟩ := up_ne hne
      have h1 := (h.sup _ _ (right_ne_zero_of_mul hk')).2
      have h2 := pow_le_one h hk
      have e : y = p ^ k * (p ^ (-k) * y) := by
        rw [← mul_assoc, ← zpow_add₀ h.p0]; simp
      rw [e, norm_mul]
      nlinarith [norm_nonneg (p ^ k), norm_nonneg (p ^ (-k) * y)]

lemma orbitalTerm_unit_invariant {u : K} (hu : ‖u‖ = 1) (x y : K) (k : ℤ) : tm p s Φ (u * x) (u⁻¹ * y) k = tm p s Φ x y k := by
  unfold tm
  have e1 : p ^ k * (u * x) = u * (p ^ k * x) := by ring
  have e2 : p ^ (-k) * (u⁻¹ * y) = u⁻¹ * (p ^ (-k) * y) := by ring
  rw [e1, e2, h.inv u hu]

lemma pr_inv (c : ℂ) {u : K} (hu : ‖u‖ = 1) (x y : K) : OrbitalKernelPrimitive p s Φ c (u * x, u⁻¹ * y) = OrbitalKernelPrimitive p s Φ c (x, y) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have e := fun k => orbitalTerm_unit_invariant h (s := s) hu x y k
  by_cases hy : y = 0
  · by_cases hx : x = 0
    · simp [hx, hy]
    · rw [orbitalKernelPrimitive_of_fst_ne_zero h c _ hx, orbitalKernelPrimitive_of_fst_ne_zero h c _ (mul_ne_zero hu0 hx), dn_congr fun k _ => e k]
  · rw [orbitalKernelPrimitive_of_snd_ne_zero h c _ hy, orbitalKernelPrimitive_of_snd_ne_zero h c _ (mul_ne_zero (inv_ne_zero hu0) hy), up_congr fun k _ => e k]

end
end UnitaryTraceFormula.OrbitalIntegralFormula
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.OrbitalIntegralFormula
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma scale_le {A t d r R : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hR : 1 ≤ R) (hAt : A * t ≤ R) (ht : r < t) (hd : d ≤ r * r / R) :
    A * d ≤ r := by
  have R0 : 0 < R := by linarith
  have h1 : A * r ≤ R := le_trans (mul_le_mul_of_nonneg_left ht.le hA) hAt
  have h2 : A * d ≤ A * (r * r / R) := mul_le_mul_of_nonneg_left hd hA
  have h3 : A * (r * r / R) = (A * r) * (r / R) := by ring
  have h4 : (A * r) * (r / R) ≤ R * (r / R) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have h5 : R * (r / R) = r := by field_simp
  linarith

section
variable {p : K} {s : ℂ} {Φ : K × K → ℂ} {r R : ℝ} (h : InvariantKernelHypotheses p s Φ r R)
include h

lemma close_b {a a' b b' : K} (hb : ‖b‖ = ‖b'‖) (ha : ‖a - a'‖ ≤ r) (hc : ‖b‖ ≤ R → ‖b - b'‖ ≤ r) :
    Φ (a, b) = Φ (a', b') := by
  by_cases h1 : ‖b‖ ≤ R
  · exact h.per _ _ _ _ ha (hc h1)
  · have e1 : Φ (a, b) = 0 := by
      by_contra e; exact h1 (h.sup _ _ e).2
    have e2 : Φ (a', b') = 0 := by
      by_contra e; exact h1 (hb ▸ (h.sup _ _ e).2)
    rw [e1, e2]

lemma close_a {a a' b b' : K} (ha : ‖a‖ = ‖a'‖) (hb : ‖b - b'‖ ≤ r) (hc : ‖a‖ ≤ R → ‖a - a'‖ ≤ r) :
    Φ (a, b) = Φ (a', b') := by
  by_cases h1 : ‖a‖ ≤ R
  · exact h.per _ _ _ _ (hc h1) hb
  · have e1 : Φ (a, b) = 0 := by
      by_contra e; exact h1 (h.sup _ _ e).1
    have e2 : Φ (a', b') = 0 := by
      by_contra e; exact h1 (ha ▸ (h.sup _ _ e).1)
    rw [e1, e2]

lemma r'_le : r * r / R ≤ r := by
  have R0 : 0 < R := by linarith [h.R1]
  rw [div_le_iff₀ R0]
  exact mul_le_mul_of_nonneg_left (h.r1.trans h.R1) h.r0.le

lemma orbitalKernelPrimitive_eq_of_norm_sub_le (c : ℂ) (hc : ∀ x y : K, ‖x‖ ≤ r → ‖y‖ ≤ r → OrbitalKernelPrimitive p s Φ c (x, y) = c) {x x' y y' : K}
    (hx : ‖x - x'‖ ≤ r * r / R) (hy : ‖y - y'‖ ≤ r * r / R) : OrbitalKernelPrimitive p s Φ c (x, y) = OrbitalKernelPrimitive p s Φ c (x', y') := by
  have hle := r'_le h
  by_cases h1 : r < ‖y‖
  · have hy0 : y ≠ 0 := by
      intro e; rw [e, norm_zero] at h1; linarith [h.r0]
    have hn : ‖y'‖ = ‖y‖ := norm_eq_of_close (by linarith)
    have hy0' : y' ≠ 0 := by
      intro e; rw [e, norm_zero] at hn; rw [← hn] at h1; linarith [h.r0]
    rw [orbitalKernelPrimitive_of_snd_ne_zero h c x hy0, orbitalKernelPrimitive_of_snd_ne_zero h c x' hy0']
    refine up_congr fun k hk => ?_
    unfold tm; congr 1
    refine close_b h (by rw [norm_mul, norm_mul, hn]) ?_ fun hb => ?_
    · rw [← mul_sub, norm_mul]
      have := pow_le_one h hk
      nlinarith [norm_nonneg (x - x'), norm_nonneg (p ^ k)]
    · rw [← mul_sub, norm_mul]
      rw [norm_mul] at hb
      exact scale_le (norm_nonneg _) h.r0 h.R1 hb h1 hy
  · by_cases h2 : r < ‖x‖
    · have hx0 : x ≠ 0 := by
        intro e; rw [e, norm_zero] at h2; linarith [h.r0]
      have hn : ‖x'‖ = ‖x‖ := norm_eq_of_close (by linarith)
      have hx0' : x' ≠ 0 := by
        intro e; rw [e, norm_zero] at hn; rw [← hn] at h2; linarith [h.r0]
      rw [orbitalKernelPrimitive_of_fst_ne_zero h c y hx0, orbitalKernelPrimitive_of_fst_ne_zero h c y' hx0']
      congr 1
      refine dn_congr fun k hk => ?_
      unfold tm; congr 1
      refine close_a h (by rw [norm_mul, norm_mul, hn]) ?_ fun hb => ?_
      · rw [← mul_sub, norm_mul]
        have := pow_le_one h (k := -k) (by omega)
        nlinarith [norm_nonneg (y - y'), norm_nonneg (p ^ (-k))]
      · rw [← mul_sub, norm_mul]
        rw [norm_mul] at hb
        exact scale_le (norm_nonneg _) h.r0 h.R1 hb h2 hx
    · push Not at h1 h2
      have b1 : ‖x'‖ ≤ r := by
        have := IsUltrametricDist.norm_add_le_max x (-(x - x'))
        rw [show x + -(x - x') = x' by ring, norm_neg] at this
        exact this.trans (max_le h2 (hx.trans hle))
      have b2 : ‖y'‖ ≤ r := by
        have := IsUltrametricDist.norm_add_le_max y (-(y - y'))
        rw [show y + -(y - y') = y' by ring, norm_neg] at this
        exact this.trans (max_le h1 (hy.trans hle))
      rw [hc _ _ h2 h1, hc _ _ b1 b2]

theorem kernel : ∃ (Ψ : K × K → ℂ) (r' : ℝ), 0 < r' ∧
    (∀ a a' b b', ‖a - a'‖ ≤ r' → ‖b - b'‖ ≤ r' → Ψ (a, b) = Ψ (a', b')) ∧
    (∀ a b, Ψ (a, b) ≠ 0 → ‖a‖ ≤ R ∧ ‖b‖ ≤ R) ∧
    (∀ u : K, ‖u‖ = 1 → ∀ x y, Ψ (u * x, u⁻¹ * y) = Ψ (x, y)) ∧
    ∀ x y, Φ (x, y) = Ψ (x, y) - s * Ψ (p * x, p⁻¹ * y) := by
  obtain ⟨x0, hx0, hr0⟩ := ex_small h
  have hc := fun x y (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) => orbitalKernelPrimitive_const_near_zero h hx0 hr0 (x := x) (y := y) hx hy
  have R0 : 0 < R := by linarith [h.R1]
  refine ⟨OrbitalKernelPrimitive p s Φ (-NegativeIndexSum (tm p s Φ x0 0)), r * r / R, div_pos (mul_pos h.r0 h.r0) R0,
    fun a a' b b' ha hb => orbitalKernelPrimitive_eq_of_norm_sub_le h _ hc ha hb, fun a b hne => norm_le_of_orbitalKernelPrimitive_ne_zero h _ (orbitalKernelPrimitive_zero h _) hne,
    fun u hu x y => pr_inv h _ hu x y, fun x y => cob h hx0 hr0 x y⟩

end
end UnitaryTraceFormula.OrbitalIntegralFormula
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.OrbitalIntegralFormula
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.LatticeVolumeRatio

section gU
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A]

def gU (u : Aˣ) : (A × A) ≃ₗ[F] (A × A) where
  toFun z := ((u : A) * z.1, ((u⁻¹ : Aˣ) : A) * z.2)
  map_add' a b := by ext <;> simp [mul_add]
  map_smul' c a := by ext <;> simp
  invFun z := (((u⁻¹ : Aˣ) : A) * z.1, (u : A) * z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

lemma gU_apply_pair (u : Aˣ) (x y : A) : gU (F := F) u (x, y) = ((u : A) * x, ((u⁻¹ : Aˣ) : A) * y) := rfl

lemma bGL_gU_isometry (lam : A →ₗ[F] F) (u : Aˣ) (x y : A × A) : splitPairing lam (gU (F := F) u x) (gU (F := F) u y) = splitPairing lam x y := by
  unfold splitPairing
  congr 1
  have e : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := Units.mul_inv u
  show (u : A) * x.1 * (((u⁻¹ : Aˣ) : A) * y.2) + (u : A) * y.1 * (((u⁻¹ : Aˣ) : A) * x.2) = _
  linear_combination (x.1 * y.2 + y.1 * x.2) * e

end gU

section core
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ : F}

lemma spec_lt (h : IsNormUniformizer ϖ) {p : Aˣ} (hp0 : 0 < algebraNormValuation ϖ p) : spectralNorm F A p < 1 := by
  have hn : Module.finrank F A ≠ 0 := Module.finrank_pos.ne'
  have e := spec_eq h p
  by_contra hc
  push Not at hc
  have h1 : 1 ≤ spectralNorm F A p ^ Module.finrank F A := one_le_pow₀ hc
  have h2 : ‖ϖ‖ ^ algebraNormValuation ϖ p < 1 := zpow_lt_one₀ (norm_pos_iff.2 h.ne) h.lt hp0
  linarith

lemma mem_unitIntegers_of_spectralNorm (h : IsNormUniformizer ϖ) {t : Aˣ} (e : spectralNorm F A t = 1) : t ∈ OAu (F := F) A :=
  (mem_integralUnits_iff h t).2 ((spec_one_iff h t).1 e)

lemma spectralNorm_of_mem_unitIntegers (h : IsNormUniformizer ϖ) {t : Aˣ} (e : t ∈ OAu (F := F) A) : spectralNorm F A t = 1 :=
  (spec_one_iff h t).2 ((mem_integralUnits_iff h t).1 e)

lemma disc_of (h : IsNormUniformizer ϖ) {p : Aˣ} (hp : ∀ t : Aˣ, ∃ j : ℤ, algebraNormValuation ϖ t = j * algebraNormValuation ϖ p) {x : A} (hx : x ≠ 0) :
    ∃ (j : ℤ) (u : A), spectralNorm F A u = 1 ∧ x = (p : A) ^ j * u := by
  obtain ⟨j, hj⟩ := hp (Units.mk0 x hx)
  refine ⟨j, ((p ^ (-j) * Units.mk0 x hx : Aˣ) : A), (spec_one_iff h _).2 ?_, ?_⟩
  · rw [normValuation_mul₂ h, vN_zpow_of_Ub h, hj]; ring
  · have e : (((p ^ j * (p ^ (-j) * Units.mk0 x hx)) : Aˣ) : A) = x := by
      rw [← mul_assoc, ← zpow_add]; simp
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val] at e
    exact e.symm

theorem ker_A (h : LF F q ϖ) {Φ : A × A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (hI : IsIntegralUnitInvariant (F := F) Φ)
    (hO : ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Φ c = 0) {p : Aˣ} (hp0 : 0 < algebraNormValuation ϖ p) (hp : ∀ t : Aˣ, ∃ j : ℤ, algebraNormValuation ϖ t = j * algebraNormValuation ϖ p) :
    ∃ Ψ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Ψ ∧ IsIntegralUnitInvariant (F := F) Ψ ∧
      ∀ z, Φ z = Ψ z - ((-1 : ℂ) ^ algebraNormValuation ϖ p) * Ψ (gU (F := F) p z) := by
  have ub : IsNormUniformizer ϖ := ⟨h.ne, h.lt, h.disc⟩
  letI nf : NormedField A := spectralNorm.normedField F A
  haveI um : IsUltrametricDist A :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  letI ns : NormedSpace F A := spectralNorm.normedSpace F A
  obtain ⟨r, R, hr, hr1, hR, per, sup⟩ := exists_ball_of_schwartzBruhat (E := A × A) h hS
  have kh : InvariantKernelHypotheses (p : A) ((-1 : ℂ) ^ algebraNormValuation ϖ p) Φ r R :=
    { p0 := p.ne_zero
      p1 := spec_lt ub hp0
      s0 := zpow_ne_zero _ (by norm_num)
      r0 := hr
      r1 := hr1
      R1 := hR
      per := fun a a' b b' ha hb => per (a, b) (a', b') (by
        rw [Prod.norm_def]; exact max_le ha hb)
      sup := fun a b hne => by
        have := sup (a, b) hne
        rw [Prod.norm_def] at this
        exact max_le_iff.1 this
      inv := fun u hu x y => by
        have hu0 : u ≠ 0 := by
          intro e; rw [e, norm_zero] at hu; norm_num at hu
        exact hI (Units.mk0 u hu0) (mem_unitIntegers_of_spectralNorm ub hu) x y
      disc := fun x hx => disc_of ub hp hx
      orb := fun c hc => by
        have := hO (Units.mk0 c hc)
        rwa [orb_formula ub hp0 hp hI] at this }
  obtain ⟨Ψ, r', hr', per', sup', inv', cob⟩ := kernel kh
  refine ⟨Ψ, schwartzBruhat_of_ball (E := A × A) h (r := r') (R := R) hr' (fun a b hab => ?_) (fun a ha => ?_), ?_, fun z => ?_⟩
  · rw [Prod.norm_def] at hab
    exact per' _ _ _ _ (le_trans (le_max_left _ _) hab) (le_trans (le_max_right _ _) hab)
  · have := sup' a.1 a.2 ha
    rw [Prod.norm_def]; exact max_le this.1 this.2
  · intro t ht x y
    have := inv' (t : A) (spectralNorm_of_mem_unitIntegers ub ht) x y
    rwa [← Units.val_inv_eq_inv_val] at this
  · have := cob z.1 z.2
    rw [← Units.val_inv_eq_inv_val] at this
    exact this

lemma fin_orb (h : LF F q ϖ) {G : A × A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) G) {p : Aˣ} (hp0 : 0 < algebraNormValuation ϖ p) (s : ℂ) (c : Aˣ) :
    (Function.support fun j : ℤ => s ^ j * G ((p : A) ^ j, (c : A) * (p : A) ^ (-j))).Finite := by
  have ub : IsNormUniformizer ϖ := ⟨h.ne, h.lt, h.disc⟩
  letI nf : NormedField A := spectralNorm.normedField F A
  haveI um : IsUltrametricDist A :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  letI ns : NormedSpace F A := spectralNorm.normedSpace F A
  obtain ⟨r, R, hr, hr1, hR, per, sup⟩ := exists_ball_of_schwartzBruhat (E := A × A) h hS
  have p1 : ‖(p : A)‖ < 1 := spec_lt ub hp0
  obtain ⟨N, hN⟩ := far_dn p.ne_zero p1 R (one_ne_zero (α := A))
  obtain ⟨N', hN'⟩ := far_up p.ne_zero p1 R c.ne_zero
  refine (Set.finite_Ioo N N').subset fun j hj => ?_
  have h0 : G ((p : A) ^ j, (c : A) * (p : A) ^ (-j)) ≠ 0 := right_ne_zero_of_mul hj
  have h1 := sup _ h0
  rw [Prod.norm_def] at h1
  have h2 := max_le_iff.1 h1
  constructor
  · by_contra hc
    have := hN j (by omega)
    rw [mul_one] at this
    linarith [h2.1]
  · by_contra hc
    have := hN' j (by omega)
    rw [mul_comm] at this
    linarith [h2.2]

end core
end UnitaryTraceFormula.OrbitalIntegralFormula
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.OrbitalIntegralFormula
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.LatticeVolumeRatio

section core
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ : F}
  {lam : A →ₗ[F] F} {ψ : AddChar F ℂ}

lemma inv_four (h : LF F q ϖ) (hb : Good (splitPairing lam)) (hψ : HasUnitConductor₂ ϖ ψ) {Φ : A × A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ)
    (hI : IsIntegralUnitInvariant (F := F) Φ) : IsIntegralUnitInvariant (F := F) (four (splitPairing lam) ψ Φ) := by
  intro t ht x y
  have e := four_comp h hb hψ (g := gU t) (bGL_gU_isometry lam t) hS (x, y)
  have e2 : (fun z => Φ (gU (F := F) t z)) = Φ := funext fun z => hI t ht z.1 z.2
  rw [e2] at e
  exact e.symm

theorem core (h : LF F q ϖ) (hb : Good (splitPairing lam)) (hψ : HasUnitConductor₂ ϖ ψ) {Φ : A × A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ)
    (hI : IsIntegralUnitInvariant (F := F) Φ) (hO : ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Φ c = 0) (c : Aˣ) : GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ Φ) c = 0 := by
  have ub : IsNormUniformizer ϖ := ⟨h.ne, h.lt, h.disc⟩
  obtain ⟨p, hp0, hp⟩ := unif (A := A) ub
  obtain ⟨Ψ, hΨS, hΨI, hcob⟩ := ker_A h hS hI hO hp0 hp
  set s : ℂ := (-1 : ℂ) ^ algebraNormValuation ϖ p with hs
  have hs0 : s ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hGS : IsSchwartzBruhat₄ (F := F) (four (splitPairing lam) ψ Ψ) := schwartz_fourier h hb hψ hΨS
  have hT : IsSchwartzBruhat₄ (F := F) (fun z => Ψ (gU (F := F) p z)) := schwartzBruhat_comp_linearAut h _ hΨS
  have hΦ : ∀ y, four (splitPairing lam) ψ Φ y = four (splitPairing lam) ψ Ψ y - s * four (splitPairing lam) ψ Ψ (gU (F := F) p y) := by
    intro y
    have e : Φ = fun z => Ψ z + (-s) * Ψ (gU (F := F) p z) := by
      funext z; rw [hcob z]; ring
    rw [e, four_add h hb hψ hΨS (isSchwartzBruhat_smul _ hT) y, four_smul h hb hψ _ hT y,
      four_comp h hb hψ (bGL_gU_isometry lam p) hΨS y]
    ring
  rw [orb_formula ub hp0 hp (inv_four h hb hψ hS hI)]
  let a : ℤ → ℂ := fun j => s ^ j * four (splitPairing lam) ψ Ψ ((p : A) ^ j, (c : A) * (p : A) ^ (-j))
  have ea : ∀ j : ℤ, s ^ j * four (splitPairing lam) ψ Φ ((p : A) ^ j, (c : A) * (p : A) ^ (-j)) = a j - a (j + 1) := by
    intro j
    have e1 : gU (F := F) p ((p : A) ^ j, (c : A) * (p : A) ^ (-j)) = ((p : A) ^ (j + 1), (c : A) * (p : A) ^ (-(j + 1))) := by
      rw [gU_apply_pair]
      have hp' : (p : A) ≠ 0 := p.ne_zero
      refine Prod.ext ?_ ?_
      · show (p : A) * (p : A) ^ j = (p : A) ^ (j + 1)
        rw [zpow_add_one₀ hp']; ring
      · show ((p⁻¹ : Aˣ) : A) * ((c : A) * (p : A) ^ (-j)) = (c : A) * (p : A) ^ (-(j + 1))
        rw [Units.val_inv_eq_inv_val, neg_add, zpow_add₀ hp', zpow_neg_one]; ring
    simp only [a]
    rw [hΦ, e1, zpow_add_one₀ hs0]
    ring
  have ha : (Function.support a).Finite := fin_orb h hGS hp0 s c
  have ha1 : (Function.support fun j => a (j + 1)).Finite :=
    ha.preimage (f := fun j : ℤ => j + 1) (add_left_injective (1 : ℤ)).injOn
  rw [finsum_congr ea, finsum_sub_distrib ha ha1, finsum_shift a 1, sub_self]

end core
end UnitaryTraceFormula.OrbitalIntegralFormula

namespace UnitaryTraceFormula.Fl

theorem w1f : W1f := by
  intro F _ q ϖ a b A _ _ lam ψ hW hA Φ hS hI hO c
  obtain ⟨hF, hq, hfd, hred, hnd, hψ⟩ := hW
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field A := hA.toField
  exact UnitaryTraceFormula.OrbitalIntegralFormula.core hF (UnitaryTraceFormula.Fl.LatticeVolumeRatio.good_splitPairing hnd) hψ hS hI hO c

end UnitaryTraceFormula.Fl
end
end
