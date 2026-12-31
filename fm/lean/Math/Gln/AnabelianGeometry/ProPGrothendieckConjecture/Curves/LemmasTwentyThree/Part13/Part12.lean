import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} {D' : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W' : ResidueDisc₂ F} {x' : F}
  (na : IsNonarchimedean w) (vc : ∀ c : Qb p, w (algebraMap _ F c) = ‖c‖) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W'.A) (dk : IsDiscParameter₂ w D' L W' x')
include na vc hc dk
theorem exists_abv_sub_const_lt_one_of_mem_discRing (a : W'.A) (h : ∀ n, ∃ b ∈ L, w (a - b ^ p ^ n) < 1) : ∃ c : Qb p, w (a - algebraMap _ F c) < 1 := by
  obtain ⟨pt, un, mA, aW, -, hs, φ, hX, f, ex, ev⟩ := dk
  have bd : ∀ (a : W'.A) n, ‖coeff n (φ a)‖ ≤ 1 := fun a n => ((f a).2.1.2 ⟨n, rfl⟩).trans ((mA _).1 a.2).2.1
  have x1 : w x' = 1 := le_antisymm ((mA _).1 hs).2.1 ((f ⟨_, hs⟩).2.1.2 ⟨1, by simp [hX]⟩)
  have x0 : x' ≠ 0 := fun o => by simp [o] at x1
  have dv : ∀ a : W'.A, ∃ b : W'.A, a.1 - algebraMap _ F (coeff 0 (φ a)) = x' * b ∧ ∀ n, coeff (n + 1) (φ a) = coeff n (φ b) := fun a => by
    obtain ⟨V, sz, hv⟩ := ex 0 (by simp)
    obtain ⟨b, hb, -, m⟩ := (ev V 0 sz hv).2 a
    obtain rfl : b = coeff 0 (φ a) := hb.unique (by simpa using hasSum_single (f := fun n => coeff n (φ a) * (0 : Qb p) ^ n) 0 fun n hn => by simp [hn])
    rw [map_zero, sub_zero] at m
    refine ⟨⟨_, m⟩, (mul_div_cancel₀ _ x0).symm, fun n => (congrArg (coeff (n + 1) <| φ ·) (show a = ⟨_, hc _ (bd a 0)⟩ + ⟨_, hs⟩ * ⟨_, m⟩ from Subtype.ext (eq_add_of_sub_eq' (mul_div_cancel₀ _ x0).symm))).trans ?_⟩
    simp only [map_add, map_mul, hX, (f ⟨_, hc _ (bd a 0)⟩).1 _ rfl, coeff_succ_X_mul, coeff_succ_C, zero_add]
  have z : ∀ u : W'.A, W'.valuation u < 1 → ‖coeff 0 (φ u)‖ < 1 := fun u o => (bd u 0).lt_of_ne fun e => (dv u).elim fun b q =>
    (W'.valuation.map_sub_lt o (q.1 ▸ valuation_mul_lt_one_of_lt_one_of_mem un.2.1 (aW _ b.2))).ne (by rw [sub_sub_cancel]; exact valuation_algebraMap_eq_one_of_norm_eq_one pt.2.2.1 e)
  have k : ∀ j (u : W'.A), W'.valuation u ≤ W'.valuation x' ^ (j + 1) → ‖coeff j (φ u)‖ < 1 := fun j => by
    induction j with
    | zero => exact fun u o => z u (o.trans_lt (by simpa using un.2.1))
    | succ j ih =>
      intro u o
      obtain ⟨b, q, r⟩ := dv u
      have := W'.valuation.map_sub_le o ((valuation_lt_valuation_of_abv_lt_one pt ((vc _).trans_lt (z u (o.trans_lt (pow_lt_one₀ zero_le un.2.1 (Nat.succ_ne_zero _))))) (t := x' ^ (j + 1 + 1)) (by rw [map_pow, x1, one_pow])).le.trans_eq (map_pow _ _ _))
      rw [q, map_mul, pow_succ'] at this
      exact r j ▸ ih b (le_of_mul_le_mul_left this (zero_lt_iff.2 ((map_ne_zero _).2 x0)))
  obtain ⟨b, q, -⟩ := dv a
  refine ⟨coeff 0 (φ a), by_contra fun o => ?_⟩
  have m := sub_mem a.2 (hc _ (bd a 0))
  replace o := le_antisymm ((mA _).1 m).2.1 (not_lt.1 o)
  obtain ⟨j, e⟩ := (f ⟨_, m⟩).2.1.1
  obtain ⟨β, l, s⟩ := h j
  obtain ⟨c, t⟩ := IsAlgClosed.exists_pow_nat_eq (coeff 0 (φ a)) (pow_pos hp.out.pos j)
  have n := pow_ne_zero j hp.out.ne_zero
  have c1 : w (algebraMap _ F c) ≤ 1 := by rw [vc, ← pow_le_one_iff_of_nonneg (norm_nonneg _) n, ← norm_pow, t]; exact bd a 0
  have b1 : w β ≤ 1 := by rw [← pow_le_one_iff_of_nonneg (w.nonneg _) n, ← map_pow]; exact K.absoluteValue_le_of_sub_le na ((w.map_sub _ _).trans_le s.le) ((mA _).1 a.2).2.1
  have g := (K.gm_frob w na hp.out j (x := β - algebraMap _ F c) (K.absoluteValue_le_of_sub_le na (by simpa using c1) b1) c1).trans_lt (show _ < 1 by
    rw [one_pow, mul_one, ← map_natCast (algebraMap (Qb p) F), vc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']; exact Padic.norm_p_lt_one)
  rw [sub_add_cancel, ← map_pow, t] at g
  have y := W'.valuation.map_eq_of_sub_lt (y := (β - algebraMap _ F c) ^ p ^ j) (valuation_lt_valuation_of_abv_lt_one pt (by rw [w.map_sub]; convert et_alt na s g using 2; ring) o)
  rw [map_pow] at y
  exact (k j ⟨_, m⟩ (y.ge.trans ((pow_le_pow_left₀ zero_le (un.2.2 _ (sub_mem l (L.algebraMap_mem c)) ((pow_lt_one_iff_of_nonneg zero_le n).1 (y.trans_lt (q ▸ valuation_mul_lt_one_of_lt_one_of_mem un.2.1 (aW _ b.2))))) _).trans
    (pow_le_pow_of_le_one zero_le un.2.1.le (Nat.lt_pow_self hp.out.one_lt))))).ne (e.trans o)
theorem exists_abv_sub_const_lt_one_of_near_pows (a : F) (a1 : w a ≤ 1) (h : ∀ n, ∃ b ∈ L, w (a - b ^ p ^ n) < 1) : ∃ c : Qb p, w (a - algebraMap _ F c) < 1 := by
  have tr : ∀ {x y z : F}, w (x - y) < 1 → w (y - z) < 1 → w (x - z) < 1 := fun s t => by simpa using et_alt na s t
  have k : ∀ a ∈ W'.W, (∀ n, ∃ b ∈ L, w (a - b ^ p ^ n) < 1) → ∃ c : Qb p, w (a - algebraMap _ F c) < 1 := fun a m h => by
    obtain ⟨y, l, s⟩ := h 0
    obtain ⟨b, i, t⟩ := (dk.2.2.2.2.1 _ (pow_mem l (p ^ 0))).2 (by simpa using sub_mem m (dk.1.2.1 _ s))
    exact (exists_abv_sub_const_lt_one_of_mem_discRing na vc hc dk ⟨b, i⟩ fun n => (h n).imp fun _ => .imp_right (tr ((w.map_sub _ _).trans_lt (tr s t)))).imp fun _ => tr (tr s t)
  have iv : ∀ {x y : F}, w x = 1 → w (x - y) < 1 → w (x⁻¹ - y⁻¹) < 1 := fun {x y} e s => by
    have r : HasSameLeadingTerm₂ w y x := ((w.map_sub _ _).trans_lt s).trans_eq e.symm
    have := (r.eq na).trans e
    rwa [inv_sub_inv r.ne (w.pos_iff.1 (this ▸ one_pos)), map_div₀, map_mul, e, this, mul_one, div_one, w.map_sub]
  refine (em _).elim (k a · h) fun n => ?_
  have e := a1.eq_of_not_lt (mt (dk.1.2.1 a) n)
  obtain ⟨c, s⟩ := k _ ((W'.W.mem_or_inv_mem a).resolve_left n) fun n => (h n).elim fun b s => ⟨_, inv_mem s.1, inv_pow b _ ▸ iv e s.2⟩
  exact ⟨c⁻¹, by simpa using iv (by simp [e]) s⟩
end ProPGrothendieck.CurveTowers.W
