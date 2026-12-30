import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.C (val_mul_lt_of_le_one_of_lt mul_deriv_div_mem_and_val_le val_mul_deriv_div_sub_lt_one val_prime_eq_norm exists_val_smul_eq_one val_sub_pow_le_val_prime_of_nearly_regular_root exists_root_mod_p_level_succ val_normalForm_quotient_sub_lt_one val_pow_sub_self_sub_lt_one_of_one_add_smul_pow exists_seq_pow_eq_neg_prime_mul val_inv_smul_div_sub_div_lt_one)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F}
  {W : ValuationSubring F} {R : Subring F} {u a b f g G y : F} {ε ζ : Qb p}
theorem val_deriv_pow_prime_le (h : IsSmoothWithCoordinate v D L u) (m : a ∈ L) : v (D (a ^ p)) ≤ v p * v a ^ p * v (D u) := by
  rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow, mul_assoc, ← pow_sub_one_mul hp.out.ne_zero (v a), mul_assoc]
  have := (h.2.2.2.2 a m).2
  gcongr
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include na vc
theorem val_sub_pow_le_of_nearly_regular_root {r : ℝ} (hr : v p ≤ r) (r1 : r < 1) (pt : IsSpecialFibrePoint₂ p v W) (h : IsSmoothWithCoordinate v D L u) (rc : ∀ c, algebraMap (Qb p) F c ∈ R) (rw : ∀ a ∈ R, a ∈ L → v a ≤ 1 → a ∈ W) (mG : G ∈ R) (lG : G ∈ L) (lb : b ∈ L) (vb : v b ≤ 1) (e : v (G - b ^ p) ≤ r)
    (ma : a ∈ R) (la : a ∈ L) (k : ∀ c : Qb p, c • (b - a) ∈ W → v (c • (b - a)) < 1) : v a ≤ 1 ∧ v (b - a) < 1 ∧ v (G - a ^ p) ≤ r := by
  have rs : ∀ (c : Qb p) {x}, x ∈ R → c • x ∈ R := fun c x m => Algebra.smul_def c x ▸ mul_mem (rc c) m
  have va : v a ≤ 1 := not_lt.1 fun l => by
    obtain ⟨c, o⟩ := exists_val_smul_eq_one vc h la (v.pos_iff.1 (one_pos.trans l))
    have q : v (c • b) < 1 := by
      rw [abv_smul_eq_norm_mul vc] at o ⊢
      nlinarith [norm_nonneg c, v.nonneg b]
    have := abv_sub_lt_of_lt_of_lt na q (k c (smul_sub c b a ▸ sub_mem (pt.2.1 _ q) (rw _ (rs c ma) (L.smul_mem la) o.le)))
    rw [smul_sub, sub_sub_cancel] at this
    exact this.ne o
  have f : v (G - a ^ p - (b - a) ^ p) ≤ r := by
    convert abv_add_le_of_le_of_le na e ((abv_add_pow_sub_pow_sub_pow_le_abv_prime na hp.out va (abv_sub_le_of_le_of_le na vb va)).trans hr) using 2
    rw [add_sub_cancel]; ring
  have g : v ((b - a) ^ p) ≤ r := not_lt.1 fun l => by
    obtain ⟨c, o⟩ := exists_val_smul_eq_one vc h (sub_mem lb la) fun z => ((v.nonneg _).trans hr).not_gt (by simpa [z, hp.out.ne_zero] using l)
    have o' : v (c ^ p • (b - a) ^ p) = 1 := by rw [← smul_pow, map_pow, o, one_pow]
    have q : v (c ^ p • (G - a ^ p - (b - a) ^ p)) < 1 := by
      rw [← o', abv_smul_eq_norm_mul vc, abv_smul_eq_norm_mul vc]
      exact mul_lt_mul_of_pos_left (f.trans_lt l) (norm_pos_iff.2 fun z => by simp [z] at o')
    have := sub_mem (rw _ (rs (c ^ p) (sub_mem mG (pow_mem ma p))) (L.smul_mem (sub_mem lG (pow_mem la p))) (by simpa [smul_sub] using abv_add_le_of_le_of_le na q.le o'.le)) (pt.2.1 _ q)
    rw [← smul_sub, sub_sub_cancel, ← smul_pow, ← W.valuation_le_one_iff, map_pow, pow_le_one_iff hp.out.ne_zero, W.valuation_le_one_iff] at this
    exact (k c this).ne o
  refine ⟨va, lt_of_pow_lt_pow_left₀ p zero_le_one ?_, by simpa using abv_add_le_of_le_of_le na f g⟩
  rw [← map_pow, one_pow]
  exact g.trans_lt r1
theorem exists_val_sub_pow_le_of_val_deriv_le (p2 : p ≠ 2) (z : IsPrimitiveRoot ζ p) {r : ℝ} (hr : v p ≤ r) (r1 : r ≤ 1) (h : IsSmoothWithCoordinate v D L u) (m : f ∈ L) (f0 : f ≠ 0) (vf : v f ≤ 1) (df : v (D f) ≤ r * v (D u)) : ∃ b ∈ L, v b ≤ 1 ∧ v (f - b ^ p) ≤ r := by
  obtain ⟨g, mg, G, mG, η, e, vG, o⟩ := kummerNormalForm_holds p F v D L p2 na vc u ζ h z f m f0
  have vp : v p < 1 := val_prime_eq_norm vc ▸ AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
  have d0 := v.pos h.2.2.2.1
  have e' : f - g ^ p = (η • g) ^ p * G := by rw [e, smul_pow]; simp only [Algebra.smul_def]; ring
  have key : v (f - g ^ p) ≤ max r (v p * v g ^ p) := by
    refine le_trans (b := v (η • g) ^ p) (by rw [e', map_mul, map_pow]; exact mul_le_of_le_one_right (by positivity) vG) ?_
    obtain rfl | ⟨-, -, rd⟩ := o
    · obtain ⟨κ, k1, k2, -⟩ := exists_smul_p_eq_pow_smul_abv_eq_one na vc z
      replace k1 := congrArg v k1
      rw [abv_smul_eq_norm_mul vc, abv_smul_eq_norm_mul vc, k2, mul_one, norm_pow] at k1
      rw [abv_smul_eq_norm_mul vc, mul_pow, ← k1]
      exact le_max_of_le_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (v.nonneg _) (norm_sub_one_pos_and_lt_one z).2.le) (by positivity))
    have mh := L.smul_mem (x := η) mg
    generalize η • g = k at *
    obtain rfl | k0 := eq_or_ne k 0
    · rw [map_zero, zero_pow hp.out.ne_zero]; exact le_max_of_le_right (by positivity)
    have dG := (((s0_holds p F v D L p2 na vc u h).2 G mG).2.1 vG).1 rd
    have q : v (D (k ^ p * G)) = v (k ^ p * D G) := abv_eq_of_abv_sub_lt₂ na (by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, map_mul v (k ^ p), map_pow v, dG]
      refine val_mul_lt_of_le_one_of_lt vG ((val_deriv_pow_prime_le h mh).trans_lt ?_)
      rw [mul_assoc]
      exact mul_lt_of_lt_one_left (mul_pos (pow_pos (v.pos k0) p) d0) vp)
    rw [← e', map_sub, map_mul v, map_pow v, dG] at q
    refine le_of_mul_le_mul_right (q.ge.trans (abv_sub_le_of_le_of_le na (df.trans ?_) ((val_deriv_pow_prime_le h mg).trans ?_))) d0
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
  have vg : v g ≤ 1 := not_lt.1 fun l => by
    have l' := one_lt_pow₀ l hp.out.ne_zero
    have := abv_sub_lt_of_lt_of_lt na (vf.trans_lt l') (key.trans_lt (max_lt (r1.trans_lt l') (mul_lt_of_lt_one_left (one_pos.trans l') vp)))
    simp at this
  exact ⟨g, mg, vg, key.trans (max_le le_rfl ((mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) vg)).trans hr))⟩
theorem val_smul_lt_one_and_val_one_add_smul_eq_one (e1 : ‖ε‖ < 1) (vG : v G ≤ 1) : v (ε • G) < 1 ∧ v (1 + ε • G) = 1 := by
  have x1 : v (ε • G) < 1 := by rw [Algebra.smul_def, mul_comm]; exact val_mul_lt_of_le_one_of_lt vG (vc ε ▸ e1)
  exact ⟨x1, (abv_eq_of_abv_sub_lt₂ na (by simpa using x1)).trans v.map_one⟩
theorem val_deriv_pow_mul_one_add_smul_sub_le (h : IsSmoothWithCoordinate v D L u) (mg : g ∈ L) (vg : v g = 1) (e1 : ‖ε‖ < 1) (vG : v G ≤ 1) : v (D (g ^ p * (1 + ε • G)) - ε • (g ^ p * D G)) ≤ v p * v (D u) := by
  rw [D.leibniz, map_add, D.map_one_eq_zero, zero_add, D.map_smul, smul_eq_mul, smul_eq_mul, mul_smul_comm, add_sub_cancel_left, map_mul, (val_smul_lt_one_and_val_one_add_smul_eq_one na vc e1 vG).2, one_mul]
  simpa [vg] using val_deriv_pow_prime_le h mg
theorem normalForm_descends_with_regular_factor (p2 : p ≠ 2) (z : IsPrimitiveRoot ζ p) (pt : IsSpecialFibrePoint₂ p v W) (h : IsSmoothWithCoordinate v D L u) (h' : IsSmoothWithCoordinate v D L' u) (le : L ≤ L') (rc : ∀ c, algebraMap (Qb p) F c ∈ R) (rw : ∀ a ∈ R, a ∈ L → v a ≤ 1 → a ∈ W)
    (iv : ∀ a ∈ R, v a < 1 → (1 + a)⁻¹ ∈ R) (pf : ∀ y ∈ L, ∃ a ∈ R, a ∈ L ∧ ∀ c : Qb p, c • (y - a) ∈ W → v (c • (y - a)) < 1) (e0 : v p < ‖ε‖) (e1 : ‖ε‖ < 1) (y1 : y ∈ R) (y2 : y⁻¹ ∈ R) (m : y ^ p ∈ L)
    (mg : g ∈ L') (g0 : g ≠ 0) (mG : G ∈ L') (vG : v G ≤ 1) (e : y ^ p = g ^ p * (1 + ε • G)) :
    ∃ a ∈ L, y * a ∈ R ∧ ∃ G', (y * a) ^ p = 1 + ε • G' ∧ v G' ≤ 1 ∧ v (u * D G' / D u - u * D G / D u) < 1 := by
  have rs : ∀ (c : Qb p) {x}, x ∈ R → c • x ∈ R := fun c x m => Algebra.smul_def c x ▸ mul_mem (rc c) m
  wlog vg : v g = 1 generalizing y g
  · obtain ⟨c, o⟩ := exists_val_smul_eq_one vc h' mg g0
    obtain ⟨a, a1, a2⟩ := this (rs c y1) (smul_inv₀ c y ▸ rs _ y2) (smul_pow c y p ▸ L.smul_mem m) (L'.smul_mem mg) (v.ne_zero_iff.1 (o ▸ one_ne_zero)) (by rw [smul_pow, smul_pow, e, smul_mul_assoc]) o
    exact ⟨c • a, L.smul_mem a1, by rwa [mul_smul_comm, ← smul_mul_assoc]⟩
  have d0 := v.pos h.2.2.2.1
  have ε0 := (v.nonneg _).trans_lt e0
  have ε1 := norm_pos_iff.1 ε0
  have dG := (h'.2.2.2.2 G mG).2.trans (mul_le_of_le_one_left d0.le vG)
  have vf : v (y ^ p) = 1 := by rw [e, map_mul, map_pow, vg, (val_smul_lt_one_and_val_one_add_smul_eq_one na vc e1 vG).2, one_pow, one_mul]
  have f0 := v.ne_zero_iff.1 (vf ▸ one_ne_zero)
  obtain ⟨b, mb, vb, hb⟩ := exists_val_sub_pow_le_of_val_deriv_le na vc p2 z e0.le e1.le h m f0 vf.le (by
    have := abv_add_le_of_le_of_le na ((val_deriv_pow_mul_one_add_smul_sub_le na vc h' mg vg e1 vG).trans (mul_le_mul_of_nonneg_right e0.le d0.le)) (b := ε • (g ^ p * D G)) (by
      rw [abv_smul_eq_norm_mul vc, map_mul, map_pow, vg, one_pow, one_mul]; gcongr)
    rwa [sub_add_cancel, ← e] at this)
  obtain ⟨a, ma, la, k⟩ := pf b mb
  obtain ⟨-, -, a2⟩ := val_sub_pow_le_of_nearly_regular_root na vc e0.le e1 pt h rc rw (pow_mem y1 p) m mb vb hb ma la k
  have va : v (a ^ p) = 1 := (abv_eq_of_abv_sub_lt₂ na (by rw [vf, v.map_sub]; exact a2.trans_lt e1)).trans vf
  have a0 := v.ne_zero_iff.1 (va ▸ one_ne_zero)
  have a3 := ne_zero_pow hp.out.ne_zero a0
  have a4 : a⁻¹ ∈ R := by
    have := mul_mem (mul_mem (pow_mem ma (p - 1)) (pow_mem y2 p)) (iv _ (mul_mem (pow_mem y2 p) (sub_mem (pow_mem ma p) (pow_mem y1 p))) (val_mul_lt_of_le_one_of_lt (by rw [inv_pow, map_inv₀, vf, inv_one]) (v.map_sub _ _ ▸ a2.trans_lt e1)))
    rw [inv_pow, mul_sub, inv_mul_cancel₀ f0, add_sub_cancel, mul_inv, mul_assoc, mul_inv_cancel_left₀ (inv_ne_zero f0), ← pow_sub_one_mul hp.out.ne_zero a, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ a3)] at this
    exact this
  obtain ⟨G', hG⟩ : ∃ G', G' = ε⁻¹ • ((y * a⁻¹) ^ p - 1) := ⟨_, rfl⟩
  have e2 : (y * a⁻¹) ^ p = 1 + ε • G' := by rw [hG, smul_inv_smul₀ ε1, add_sub_cancel]
  have v2 : v G' ≤ 1 := by
    rw [hG, mul_pow, inv_pow, ← div_eq_mul_inv, div_sub_one a0, abv_smul_eq_norm_mul vc, map_div₀, va, div_one, norm_inv]
    exact inv_mul_le_one_of_le₀ a2 ε0.le
  refine ⟨a⁻¹, inv_mem la, mul_mem y1 a4, G', e2, v2, ?_⟩
  have e3 : (g * a⁻¹) ^ p * (1 + ε • G) = 1 + ε • G' := by rw [← e2, mul_pow, mul_pow, e, mul_right_comm]
  have q := (val_deriv_pow_mul_one_add_smul_sub_le na vc h' (mul_mem mg (inv_mem (le la))) (by rw [map_mul, map_inv₀, vg, (pow_eq_one_iff_of_nonneg (v.nonneg a) hp.out.ne_zero).1 (map_pow v a p ▸ va), inv_one, one_mul]) e1 vG).trans_lt (mul_lt_mul_of_pos_right e0 d0)
  generalize (g * a⁻¹) ^ p = k at e3 q
  rw [e3, map_add, D.map_one_eq_zero, zero_add, D.map_smul, ← smul_sub, abv_smul_eq_norm_mul vc, mul_lt_mul_iff_right₀ ε0] at q
  have k1 : v (k - 1) < 1 := by
    have := abv_sub_lt_of_lt_of_lt na (val_smul_lt_one_and_val_one_add_smul_eq_one na vc e1 v2).1 (val_smul_lt_one_and_val_one_add_smul_eq_one na vc e1 vG).1
    rwa [show ε • G' - ε • G = (k - 1) * (1 + ε • G) by linear_combination -e3, map_mul, (val_smul_lt_one_and_val_one_add_smul_eq_one na vc e1 vG).2, mul_one] at this
  have := abv_add_lt_of_lt_of_lt na q (b := (k - 1) * D G) ((v.map_mul _ _).trans_lt ((mul_le_mul_of_nonneg_left dG (v.nonneg _)).trans_lt (mul_lt_of_lt_one_left d0 k1)))
  rw [← sub_div, ← mul_sub, mul_div_assoc]
  refine val_mul_lt_of_le_one_of_lt h.1.2.1 ?_
  rwa [map_div₀, div_lt_one d0, show D G' - D G = D G' - k * D G + (k - 1) * D G by ring]
end ProPGrothendieck.CurveTowers.A.P
