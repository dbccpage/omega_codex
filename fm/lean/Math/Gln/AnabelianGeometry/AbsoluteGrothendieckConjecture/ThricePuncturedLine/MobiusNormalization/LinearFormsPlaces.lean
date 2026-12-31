import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MobiusNormalization.InertiaGenerators

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.PuncturedLineInertia AbsoluteGrothendieck.PuncturedLineInertia.In
noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : ValuationSubring (RatFuncAlgClosure p)}

theorem lb_vc (hO : ∀ c : Qb p, cst p c ∈ O) {c : Qb p} (hc : c ≠ 0) : O.valuation (cst p c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  rw [← algebraMap_eq_const, map_inv₀, map_inv₀, algebraMap_eq_const] at h2
  have h0 : O.valuation (cst p c) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← algebraMap_eq_const]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem cst_sub₂ (a b : Qb p) : cst p (a - b) = cst p a - cst p b := by
  rw [← algebraMap_eq_const, ← algebraMap_eq_const, ← algebraMap_eq_const, map_sub]

variable (p) in
def lb_L : Option (Qb p) → RatFuncAlgClosure p
  | some a => tt p - cst p a
  | none => 1

theorem lb_L_ne (d : Option (Qb p)) : lb_L p d ≠ 0 := by
  cases d with
  | none => exact one_ne_zero
  | some a => exact un_ne_zero₂ p (some a)

theorem lb_L_fix (γ : RatFuncAbsGaloisGroup p) (d : Option (Qb p)) : γ (lb_L p d) = lb_L p d := by
  cases d with
  | none => exact map_one γ
  | some a => exact galois_apply_un p γ (some a)

theorem lb_R {c e : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O c) (h : c ≠ e) :
    O.valuation (lb_L p c / lb_L p e) = O.valuation (un p c) := by
  rcases c with _ | a <;> rcases e with _ | b
  · exact absurd rfl h
  · have h1 : O.valuation (tt p)⁻¹ < 1 := hO.2
    have h0 : O.valuation (tt p) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact fun e => un_ne_zero₂ p none (by rw [un, e, inv_zero])
    rw [map_inv₀, inv_lt_one₀ (zero_lt_iff.2 h0)] at h1
    have h2 : O.valuation (cst p b) < O.valuation (tt p) :=
      lt_of_le_of_lt ((O.valuation_le_one_iff _).2 (hO.1 b)) h1
    show O.valuation (1 / (tt p - cst p b)) = O.valuation (tt p)⁻¹
    rw [one_div, map_inv₀, map_inv₀, Valuation.map_sub_eq_of_lt_left _ h2]
  · show O.valuation ((tt p - cst p a) / 1) = O.valuation (tt p - cst p a)
    rw [div_one]
  · have h1 : O.valuation (tt p - cst p a) < 1 := hO.2
    have h2 := lb_vc hO.1 (c := a - b) (sub_ne_zero.2 fun e => h (by rw [e]))
    have h3 : tt p - cst p b = cst p (a - b) + (tt p - cst p a) := by rw [cst_sub₂]; ring
    show O.valuation ((tt p - cst p a) / (tt p - cst p b)) = O.valuation (tt p - cst p a)
    rw [map_div₀, h3, Valuation.map_add_eq_of_lt_left _ (h2 ▸ h1), h2, div_one]

theorem lb_S {c e : Option (Qb p)} (hO : ∀ a : Qb p, cst p a ∈ O) (h : O.valuation (lb_L p c / lb_L p e) < 1) :
    IsPlaceOverPoint₃ p O c := by
  refine ⟨hO, ?_⟩
  by_cases hce : c = e
  · rw [hce, div_self (lb_L_ne e), map_one] at h
    exact absurd h (lt_irrefl _)
  rcases c with _ | a <;> rcases e with _ | b
  · exact absurd rfl hce
  · change O.valuation (1 / (tt p - cst p b)) < 1 at h
    show O.valuation (tt p)⁻¹ < 1
    have h0 : O.valuation (tt p - cst p b) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact lb_L_ne (some b)
    rw [one_div, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 h0)] at h
    have h2 : O.valuation (cst p b) < O.valuation (tt p - cst p b) :=
      lt_of_le_of_lt ((O.valuation_le_one_iff _).2 (hO b)) h
    have h3 := Valuation.map_add_eq_of_lt_left _ h2
    rw [sub_add_cancel] at h3
    rw [map_inv₀, h3, inv_lt_one₀ (zero_lt_iff.2 h0)]
    exact h
  · change O.valuation ((tt p - cst p a) / 1) < 1 at h
    rwa [div_one] at h
  · change O.valuation ((tt p - cst p a) / (tt p - cst p b)) < 1 at h
    show O.valuation (tt p - cst p a) < 1
    have hb : tt p - cst p b ≠ 0 := lb_L_ne (some b)
    have h2 := lb_vc hO (c := a - b) (sub_ne_zero.2 fun e => hce (by rw [e]))
    have h3 := O.valuation.map_one_sub_of_lt h
    have h4 : 1 - (tt p - cst p a) / (tt p - cst p b) = cst p (a - b) / (tt p - cst p b) := by
      rw [cst_sub₂]; field_simp; ring
    rw [h4, map_div₀, h2, one_div, inv_eq_one] at h3
    rwa [map_div₀, h3, div_one] at h

theorem lb_unit {d : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O d) {ν : RatFuncAbsGaloisGroup p} (hν : Ine p O ν) {s : RatFuncAlgClosure p} {n : ℕ} (hn : 0 < n)
    (hv : O.valuation (s ^ n) = 1) (hf : ν (s ^ n) = s ^ n) : ν s = s := by
  have hs : O.valuation s = 1 := by
    rw [map_pow] at hv
    exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 hv
  have hs0 : s ≠ 0 := by rintro rfl; rw [map_zero] at hs; exact zero_ne_one hs
  obtain ⟨ζ, -, h2⟩ := exists_root_of_unity_eq_algebraMap p (z := ν s / s) hn (by
    rw [div_pow, ← map_pow, hf, div_self (pow_ne_zero _ hs0)])
  rw [div_eq_iff hs0, algebraMap_eq_const] at h2
  obtain ⟨c, hc⟩ := in_res p hO ((O.valuation_le_one_iff s).1 hs.le)
  have hc1 : O.valuation (s - cst p c) < 1 := by rw [← algebraMap_eq_const]; exact hc
  have hc2 : O.valuation (ν s - cst p c) < 1 := by
    rw [← galois_fixes_const₂ p ν c, ← map_sub]
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hc1 ⊢
    rcases hc1 with h | h
    · left; rw [h, map_zero]
    · right; rw [← map_inv₀, ← hν]; exact h
  by_cases hζ : ζ - 1 = 0
  · rw [h2, sub_eq_zero.1 hζ, ← algebraMap_eq_const, map_one, one_mul]
  · have h3 := O.valuation.map_sub_lt hc2 hc1
    have h4 : ν s - cst p c - (s - cst p c) = cst p (ζ - 1) * s := by
      rw [cst_sub₂, h2, ← algebraMap_eq_const p 1, map_one]; ring
    rw [h4, map_mul, hs, lb_vc hO.1 hζ, one_mul] at h3
    exact absurd h3 (lt_irrefl _)

theorem lb_nu {d : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O d) {ν : RatFuncAbsGaloisGroup p} (hν : Ine p O ν) {z : RatFuncAlgClosure p} {ε : ℕ → Qb p}
    (hz : ν z = z) (hv : O.valuation z = O.valuation (un p d))
    (h : ∀ (k : ℕ) (r : RatFuncAlgClosure p), r ^ p ^ k = z → ν r = cst p (ε k) * r) : ScalesUniformiserRootsAtPlace p ε O d ν := by
  have hp : p.Prime := Fact.out
  refine ⟨hO, hν, fun k r hr => ?_⟩
  have hn : 0 < p ^ k := pow_pos hp.pos k
  have hu := un_ne_zero₂ p d
  have hu' : O.valuation (un p d) ≠ 0 := by rwa [Valuation.ne_zero_iff]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z / un p d) hn
  have hv1 : O.valuation (s ^ p ^ k) = 1 := by rw [hs, map_div₀, hv, div_self hu']
  have h1 := lb_unit hO hν hn hv1 (by rw [hs, map_div₀, hz, galois_apply_un])
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne', map_zero] at hv1; exact zero_ne_one hv1
  have h2 := h k (r * s) (by rw [mul_pow, hr, hs, mul_div_cancel₀ _ hu])
  rw [map_mul, h1, ← mul_assoc] at h2
  exact mul_right_cancel₀ hs0 h2

end
end AbsoluteGrothendieck.ThricePuncturedLine
