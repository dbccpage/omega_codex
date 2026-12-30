import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
section
open Polynomial Finset
namespace TotallyRealModularity.P.K
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem ml {a b : K} {g : Γ} (ha : v a ≤ 1) (hb : v b < g) : v (a * b) < g := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb
theorem mr {a b : K} {g : Γ} (hb : v b < g) (ha : v a ≤ 1) : v (b * a) < g := by
  rw [mul_comm]; exact ml v ha hb
theorem mle {a b : K} {g : Γ} (ha : v a ≤ 1) (hb : v b ≤ g) : v (a * b) ≤ g := by
  rw [map_mul]; exact le_trans (mul_le_of_le_one_left' ha) hb
theorem ms {a b : K} (ha : v a < 1) (hb : b ≠ 0) : v (a * b) < v b := by
  rw [map_mul]; exact mul_lt_of_lt_one_left (zero_lt_iff.2 ((map_ne_zero v).2 hb)) ha
theorem valuation_mul_lt_of_lt_one {a b c : K} (ha : v a < 1) (hb : c ≠ 0) (h : v b ≤ v c) : v (a * b) < v c :=
  lt_of_le_of_lt (by rw [map_mul, map_mul]; exact mul_le_mul_right h _) (ms v ha hb)
theorem pw {a : K} (ha : v a ≤ 1) (n : ℕ) : v (a ^ n) ≤ 1 := by rw [map_pow]; exact pow_le_one' ha n
theorem u1 {a b : K} (hb : v b = 1) (h : v (a - b) < 1) : v a = 1 := by
  rw [← hb] at h ⊢; exact v.map_eq_of_sub_lt h
theorem dv {a b : K} (hb : b ≠ 0) : v (a / b) < 1 ↔ v a < v b := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero v).2 hb))]
theorem valuation_div_le_one_iff₂ {a b : K} (hb : b ≠ 0) : v (a / b) ≤ 1 ↔ v a ≤ v b := by
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero v).2 hb))]
theorem nat_le (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact v.map_add_le ih (by simp)
theorem int_le (n : ℤ) : v (n : K) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simpa using nat_le v m
theorem nat_eq {l n : ℕ} (hl : l.Prime) (vl : v l < 1) (h : ¬ l ∣ n) : v (n : K) = 1 := by
  by_contra hn
  have h1 : v (n : K) < 1 := lt_of_le_of_ne (nat_le v n) hn
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 h)
  have e' : (a : K) * l + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → K) e
  have := v.map_add_lt (ml v (int_le v a) vl) (ml v (int_le v b) h1)
  rw [e'] at this; simp at this
theorem valuation_prod_sub_one_lt_one₅ {ι : Type} (s : Finset ι) (r : ι → K) (h : ∀ a ∈ s, v (r a - 1) < 1) : v (∏ a ∈ s, r a - 1) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := h a (mem_insert_self _ _)
    have := v.map_add_lt (ml v (u1 v (by simp) h1).le (ih fun b hb => h b (mem_insert_of_mem hb))) h1
    rw [prod_insert ha]; convert this using 2; ring
theorem one_of_pow {y : K} {n : ℕ} (hn : n ≠ 0) (h : v (y ^ n - 1) < 1) : v y = 1 := by
  have := u1 v (by simp) h
  rw [map_pow] at this
  exact (pow_left_inj₀ zero_le zero_le hn).1 (by rw [this, one_pow])

theorem zp {z : K} (h : v (z - 1) < 1) (h0 : z - 1 ≠ 0) (a : ℕ) : v (z ^ a - 1 - a * (z - 1)) < v (z - 1) := by
  induction a with
  | zero => simpa using zero_lt_iff.2 ((map_ne_zero v).2 h0)
  | succ a ih =>
    have := v.map_add_lt (ml v (u1 v (by simp) h).le ih) (ml v (nat_le v a) (ms v h h0))
    convert this using 2; push_cast; ring
theorem val_pow_sub_one_le {z : K} (h : v (z - 1) < 1) (h0 : z - 1 ≠ 0) (a : ℕ) : v (z ^ a - 1) ≤ v (z - 1) := by
  have := v.map_add_le (zp v h h0 a).le (mle v (nat_le v a) (le_refl (v (z - 1))))
  rwa [sub_add_cancel] at this
theorem val_pow_sub_one_eq {z : K} {l a : ℕ} (hl : l.Prime) (vl : v l < 1) (h : v (z - 1) < 1) (h0 : z - 1 ≠ 0) (ha : ¬ l ∣ a) :
    v (z ^ a - 1) = v (z - 1) := by
  have e : v (a * (z - 1)) = v (z - 1) := by rw [map_mul, nat_eq v hl vl ha, one_mul]
  rw [← e]; apply v.map_eq_of_sub_lt; rw [e]; exact zp v h h0 a
theorem zmod {z : K} {l a b : ℕ} (hl : l.Prime) (vl : v l < 1) (h : v (z - 1) < 1) (h0 : z - 1 ≠ 0)
    (hab : v (z ^ a - z ^ b) < v (z - 1)) : a ≡ b [MOD l] := by
  wlog hle : a ≤ b generalizing a b
  · exact (this (by rwa [v.map_sub_swap]) (le_of_not_ge hle)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.modEq_iff_dvd' hle, Nat.add_sub_cancel_left]
  by_contra hc
  have e : z ^ a - z ^ (a + c) = -(z ^ a * (z ^ c - 1)) := by ring
  rw [e, v.map_neg, map_mul, map_pow, u1 v (by simp) h, one_pow, one_mul, val_pow_sub_one_eq v hl vl h h0 hc] at hab
  exact lt_irrefl _ hab
theorem ratio {A B x y m : K} (hm : v m = 1) (h1 : v (A ^ 2 * x - m ^ 2) < 1) (h2 : v (A ^ 3 * y - m ^ 3) < 1)
    (h3 : v (B ^ 2 * x - m ^ 2) < 1) (h4 : v (B ^ 3 * y - m ^ 3) < 1) : v (B - A) < v A := by
  have u2 := u1 v (by simp [hm]) h1
  have u3 := u1 v (by simp [hm]) h2
  have hA : A ≠ 0 := by rintro rfl; simp at u2
  have e2 : v ((B / A) ^ 2 - 1) < 1 := by
    have := v.map_sub_lt h3 h1
    rwa [show B ^ 2 * x - m ^ 2 - (A ^ 2 * x - m ^ 2) = ((B / A) ^ 2 - 1) * (A ^ 2 * x) by field_simp; ring,
      map_mul, u2, mul_one] at this
  have e3 : v ((B / A) ^ 3 - 1) < 1 := by
    have := v.map_sub_lt h4 h2
    rwa [show B ^ 3 * y - m ^ 3 - (A ^ 3 * y - m ^ 3) = ((B / A) ^ 3 - 1) * (A ^ 3 * y) by field_simp; ring,
      map_mul, u3, mul_one] at this
  have := v.map_sub_lt e3 (ml v (one_of_pow v two_ne_zero e2).le e2)
  rw [← dv v hA]; convert this using 2; field_simp; ring

theorem est (f : K[X]) {l : ℕ} (hl : 2 ≤ l) (z : K) {B : Γ} (h : ∀ i, 2 ≤ i → i ≠ l → v (f.coeff i * z ^ i) ≤ B) :
    v (f.eval z - f.coeff 0 - f.coeff 1 * z - f.coeff l * z ^ l) ≤ B := by
  have e : f.eval z - f.coeff 0 - f.coeff 1 * z - f.coeff l * z ^ l =
      (f - monomial 0 (f.coeff 0) - monomial 1 (f.coeff 1) - monomial l (f.coeff l)).eval z := by simp
  rw [e, eval_eq_sum_range]
  refine v.map_sum_le fun i _ => ?_
  simp only [coeff_sub, coeff_monomial]
  split_ifs with h0 h1 h2 <;> first | omega | (subst_vars; simp; done) | simpa using h i (by omega) (by omega)
theorem valuation_eval_sub_coeff_zero_lt_one (f : K[X]) (hf : ∀ i, v (f.coeff i) ≤ 1) {z : K} (hz : v z < 1) : v (f.eval z - f.coeff 0) < 1 := by
  rw [eval_eq_sum_range, sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
  exact v.map_sum_lt one_ne_zero fun i _ => ml v (hf _) (by rw [pow_succ]; exact ml v (pw v hz.le _) hz)
theorem nr [IsAlgClosed K] (n : ℕ) : ∀ f : K[X], f.natDegree = n → (∀ r, f.eval r = 0 → 1 ≤ v r) →
    ∀ i, v (f.coeff i) ≤ v (f.coeff 0) := by
  induction n with
  | zero =>
    intro f h _ i
    rcases i with _ | i
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  | succ n ih =>
    intro f h hr i
    have f0 : f ≠ 0 := by rintro rfl; simp at h
    obtain ⟨r, hr0⟩ := IsAlgClosed.exists_root f (by rw [degree_eq_natDegree f0, h]; exact_mod_cast n.succ_ne_zero)
    have h1 := hr r hr0
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hr0
    have g0 : g ≠ 0 := right_ne_zero_of_mul f0
    rw [natDegree_mul (X_sub_C_ne_zero r) g0, natDegree_X_sub_C] at h
    have := ih g (by omega) fun s hs => hr s (by simp [hs])
    have e0 : v (((X - C r) * g).coeff 0) = v r * v (g.coeff 0) := by simp
    rcases i with _ | i
    · rfl
    · rw [e0, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      refine v.map_sub_le ((this i).trans (le_mul_of_one_le_left' h1)) ?_
      rw [map_mul]; exact mul_le_mul_right (this _) _
theorem binom {l : ℕ} (hl : l.Prime) {w : K} (hw : v w ≤ 1) :
    v ((w + 1) ^ l - 1 - l * w - w ^ l) ≤ v l * v w ^ 2 := by
  have := est v ((X + 1) ^ l) hl.two_le w (B := v l * v w ^ 2) fun i h2 hi => by
    rw [coeff_X_add_one_pow, map_mul, map_pow]
    refine mul_le_mul' ?_ (pow_le_pow_right_of_le_one' hw h2)
    rcases lt_or_gt_of_ne hi with h | h
    · obtain ⟨c, hc⟩ := hl.dvd_choose_self (by omega : i ≠ 0) h
      rw [hc, Nat.cast_mul, mul_comm]; exact mle v (nat_le v c) le_rfl
    · simp [Nat.choose_eq_zero_of_lt h]
  simpa [coeff_X_add_one_pow] using this
end TotallyRealModularity.P.K
end
section
open Polynomial Finset
namespace TotallyRealModularity.P.K
variable {K : Type} [Field K]

theorem fac (O : ValuationSubring K) (f : K[X]) (hf : ∀ i, O.valuation (f.coeff i) ≤ 1) (f0 : f ≠ 0) (l : ℕ) (t : ℕ → K)
    (ht : ∀ a, O.valuation (t a) < 1) (inj : Set.InjOn t (range l)) (hr : ∀ a, f.eval (t a) = 0) :
    ∃ u : K[X], (∀ i, O.valuation (u.coeff i) ≤ 1) ∧ f = (∏ a ∈ range l, (X - C (t a))) * u ∧
      O.valuation (f.coeff l - u.coeff 0) < 1 ∧ ((∀ i, O.valuation (u.coeff i) < 1) → ∀ i, O.valuation (f.coeff i) < 1) := by
  classical
  obtain ⟨F, rfl⟩ : f ∈ lifts O.subtype := (lifts_iff_coeff_lifts f).2 fun i => ⟨⟨_, (O.valuation_le_one_iff _).1 (hf i)⟩, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ → O, t = fun a => (s a : K) := ⟨fun a => ⟨t a, (O.valuation_le_one_iff _).1 (ht a).le⟩, rfl⟩
  simp only [coe_mapRingHom] at *
  have F0 : F ≠ 0 := by rintro rfl; simp at f0
  have inj' : Set.InjOn s (range l) := fun a ha b hb h => inj ha hb (congrArg Subtype.val h)
  have hd : (((range l).val.map s).map fun a => X - C a).prod ∣ F := by
    rw [Multiset.prod_X_sub_C_dvd_iff_le_roots F0, Multiset.le_iff_subset
      ((Multiset.nodup_map_iff_inj_on (range l).nodup).2 fun a ha b hb h => inj' ha hb h)]
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.1 hx
    rw [mem_roots F0, IsRoot.def]
    have := hr a
    rw [eval_map, show ((s a : O) : K) = O.subtype (s a) from rfl, eval₂_hom] at this
    exact Subtype.ext this
  obtain ⟨U, hU⟩ := hd
  rw [Multiset.map_map] at hU
  change F = (∏ a ∈ range l, (X - C (s a))) * U at hU
  have z : ∀ x : O, IsLocalRing.residue O x = 0 ↔ O.valuation (x : K) < 1 := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
  have hR : F.map (IsLocalRing.residue O) = X ^ l * U.map (IsLocalRing.residue O) := by
    rw [hU, Polynomial.map_mul, Polynomial.map_prod]
    simp [fun a => (z (s a)).2 (ht a)]
  refine ⟨U.map O.subtype, fun i => by simpa using O.valuation_le_one _, ?_, ?_, fun h i => ?_⟩
  · rw [hU, Polynomial.map_mul, Polynomial.map_prod]; simp
  · have := congrArg (coeff · (0 + l)) hR
    simp only [coeff_X_pow_mul, coeff_map, zero_add] at this
    have h2 := (z (F.coeff l - U.coeff 0)).1 (by
      rw [map_sub, sub_eq_zero]; simpa [coeff_X_pow_mul'] using this)
    simpa using h2
  · have : U.map (IsLocalRing.residue O) = 0 := by
      ext j; simpa using (z _).2 (by simpa using h j)
    rw [this, mul_zero] at hR
    simpa using (z (F.coeff i)).1 (by simpa using congrArg (coeff · i) hR)

theorem core [IsAlgClosed K] [CharZero K] (O : ValuationSubring K) {l : ℕ} (hl : l.Prime) (vl : O.valuation l < 1) {ζ μ : K}
    (hζ : IsPrimitiveRoot ζ l) (vp : O.valuation (ζ - 1) < 1) (f : K[X]) (hf : ∀ i, O.valuation (f.coeff i) ≤ 1)
    (hd : ∀ i, O.valuation (f.derivative.coeff i) ≤ O.valuation l) (nz : ∃ i, ¬ O.valuation (f.coeff i) < 1)
    (nd : f.roots.Nodup) (t : ℕ → K) (ht : ∀ a, O.valuation (t a) < 1) (hr : ∀ a, f.eval (t a) = 0)
    (uq : ∀ r, f.eval r = 0 → O.valuation r < 1 → ∃ a < l, r = t a) (vμ : O.valuation μ = 1)
    (df : ∀ a, O.valuation (t a - t 0 - μ * (ζ ^ a - 1)) < O.valuation (ζ - 1)) :
    O.valuation (f.coeff 1 / l - f.coeff l * μ ^ (l - 1)) < 1 ∧
      ∀ z, O.valuation z < 1 → O.valuation (f.eval z) = ∏ a ∈ range l, O.valuation (z - t a) := by
  set v := O.valuation
  have p0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hl.one_lt)
  have l0 : (l : K) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have μ0 : μ ≠ 0 := by rintro rfl; simp at vμ
  have f0 : f ≠ 0 := by rintro rfl; simp at nz
  have inj : Set.InjOn t (range l) := fun a ha b hb h => by
    have := v.map_sub_lt (df b) (df a)
    rw [h, show t b - t 0 - μ * (ζ ^ b - 1) - (t b - t 0 - μ * (ζ ^ a - 1)) = μ * (ζ ^ a - ζ ^ b) by ring, map_mul, vμ,
      one_mul] at this
    exact Nat.ModEq.eq_of_lt_of_lt (zmod v hl vl vp p0 this) (by simpa using ha) (by simpa using hb)
  obtain ⟨u, hu, e, h1, h2⟩ := fac O f hf f0 l t ht inj hr
  have u0 : v (u.coeff 0) = 1 := by
    by_contra h
    obtain ⟨i, hi⟩ := nz
    refine hi (h2 (fun j => lt_of_le_of_lt (nr v _ u rfl (fun r hr0 => ?_) j) (lt_of_le_of_ne (hu 0) h)) i)
    by_contra hlt
    obtain ⟨a, ha, rfl⟩ := uq r (by rw [e, eval_mul, hr0, mul_zero]) (not_le.1 hlt)
    rw [e] at f0 nd
    rw [roots_mul f0, Multiset.nodup_add] at nd
    refine Multiset.disjoint_left.1 nd.2.2 ?_ ((mem_roots (right_ne_zero_of_mul f0)).2 hr0)
    rw [mem_roots (left_ne_zero_of_mul f0), IsRoot.def, eval_prod]
    exact prod_eq_zero (mem_range.2 ha) (by simp)
  refine ⟨?_, fun z hz => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := hl.pos; omega⟩
    have hz : ∀ a ∈ range n, v (μ * (1 - ζ ^ (a + 1))) = v (ζ - 1) := fun a ha => by
      rw [map_mul, vμ, one_mul, v.map_sub_swap]
      exact val_pow_sub_one_eq v hl vl vp p0 (Nat.not_dvd_of_pos_of_lt a.succ_pos (by simpa using ha))
    have hz0 : ∀ a ∈ range n, μ * (1 - ζ ^ (a + 1)) ≠ 0 := fun a ha h => by
      have := hz a ha
      rw [h, map_zero] at this; exact p0 ((map_eq_zero v).1 this.symm)
    set r : ℕ → K := fun a => (t 0 - t (a + 1)) / (μ * (1 - ζ ^ (a + 1))) with hr'
    have r1 := valuation_prod_sub_one_lt_one₅ v (range n) r fun a ha => by
      rw [hr', div_sub_one (hz0 a ha), dv v (hz0 a ha), hz a ha, ← v.map_neg]
      convert df (a + 1) using 2; ring
    have e1 : ∏ a ∈ range n, (t 0 - t (a + 1)) = μ ^ n * (n + 1) * ∏ a ∈ range n, r a := by
      rw [← hζ.prod_one_sub_pow_eq_order, ← card_range n, ← prod_const, card_range, ← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun a ha => (mul_div_cancel₀ _ (hz0 a ha)).symm
    have e2 : f.derivative.eval (t 0) = μ ^ n * (n + 1) * (∏ a ∈ range n, r a) * u.eval (t 0) := by
      rw [← e1, e, prod_range_succ']
      simp [eval_prod]
    have g := valuation_eval_sub_coeff_zero_lt_one v (C ((n + 1 : ℕ) : K)⁻¹ * f.derivative) (fun i => by
      rw [coeff_C_mul, ← div_eq_inv_mul, valuation_div_le_one_iff₂ v l0]; exact hd i) (ht 0)
    have g2 := valuation_eval_sub_coeff_zero_lt_one v u hu (ht 0)
    have := v.map_sub_lt (ml v (pw v vμ.le n) (v.map_sub_lt (v.map_add_lt (mr v r1 (u1 v u0 g2).le) g2) h1)) g
    convert this using 2
    rw [eval_mul, e2, coeff_C_mul, coeff_derivative, eval_C]
    push_cast at l0 ⊢
    field_simp; ring
  · rw [e, eval_mul, map_mul, u1 v u0 (valuation_eval_sub_coeff_zero_lt_one v u hu hz), mul_one, eval_prod, map_prod]; simp

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
theorem small [CharZero K] {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) (vl : v l < 1) {p μ y : K} (hp : v p ^ (l - 1) = v l) (f : K[X])
    (hf : ∀ i, v (f.coeff i) ≤ 1) (hd : ∀ i, v (f.derivative.coeff i) ≤ v l) (vμ : v μ = 1)
    (hc : v ((y ^ l - 1) / l) ≤ 1) (h0 : v (f.coeff 0 / l + f.coeff l * μ ^ l * ((y ^ l - 1) / l)) ≤ v l)
    (h1 : v (f.coeff 1 / l - f.coeff l * μ ^ (l - 1)) ≤ v l) :
    v p < 1 ∧ v (y - 1) < 1 ∧ v (f.eval (μ * (y - 1))) < v p ^ l := by
  have l0 : (l : K) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have L0 : 0 < v l := zero_lt_iff.2 ((map_ne_zero v).2 l0)
  have p1 : v p < 1 := by
    by_contra h; exact absurd (hp ▸ one_le_pow_of_one_le' (not_lt.1 h) _) (not_le.2 vl)
  have p0 : 0 < v p := zero_lt_iff.2 fun h => by rw [h, zero_pow (by omega)] at hp; exact L0.ne hp
  have hc' := (valuation_div_le_one_iff₂ v l0).1 hc
  obtain ⟨w, rfl⟩ : ∃ w, y = w + 1 := ⟨y - 1, by ring⟩
  rw [add_sub_cancel_right]
  have w1 : v w ≤ 1 := by
    simpa using v.map_sub_le (one_of_pow v hl.ne_zero (hc'.trans_lt vl)).le (le_of_eq v.map_one)
  have b := binom v hl w1
  have wl : v w ^ l ≤ v l := by
    have := v.map_sub_le (v.map_sub_le hc' (mul_comm w l ▸ mle v w1 (le_refl (v l))))
      (b.trans (mul_le_of_le_one_right' (pow_le_one' w1 2)))
    rwa [sub_sub_cancel, map_pow] at this
  have w2 : v w < 1 := by
    by_contra h; exact absurd ((one_le_pow_of_one_le' (not_lt.1 h) l).trans wl) (not_le.2 vl)
  have w3 : v w ^ 2 < v p := by
    by_contra h
    have a1 : v p ^ l ≤ (v p ^ (l - 1)) ^ 2 := by
      rw [hp]; refine (pow_le_pow_left' (not_lt.1 h) l).trans ?_
      rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left' wl 2
    rw [← pow_mul] at a1
    exact absurd a1 (not_le.2 (pow_lt_pow_right_of_lt_one₀ p0 p1 (by omega)))
  have Lp : v l < v p := by
    rw [← hp]; simpa using pow_lt_pow_right_of_lt_one₀ p0 p1 (show 1 < l - 1 by omega)
  have e : v p ^ l = v l * v p := by rw [← hp, ← pow_succ]; congr 1; omega
  have m1 : v l * v w ^ 2 < v l * v p := mul_lt_mul_of_pos_left w3 L0
  have m2 : v l * v l < v l * v p := mul_lt_mul_of_pos_left Lp L0
  have E := est v f hl.two_le (μ * w) (B := v l * v w ^ 2) fun i h2 hi => by
    rw [map_mul, map_pow, map_mul, vμ, one_mul]
    by_cases hdv : l ∣ i
    · obtain ⟨k, rfl⟩ := hdv
      have hk : 2 ≤ k := by rcases k with _ | _ | k <;> omega
      refine (mul_le_of_le_one_left' (hf _)).trans ((pow_le_pow_right_of_le_one' w1 (show l + 2 ≤ l * k by nlinarith)).trans ?_)
      rw [pow_add]; exact mul_le_mul_left wl _
    · refine mul_le_mul' ?_ (pow_le_pow_right_of_le_one' w1 h2)
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := hd j
      rwa [coeff_derivative, map_mul, ← Nat.cast_succ, nat_eq v hl vl hdv, mul_one] at this
  refine ⟨p1, w2, ?_⟩
  have t0 : v (l * (f.coeff 0 / l + f.coeff l * μ ^ l * (((w + 1) ^ l - 1) / l))) < v l * v p := by
    rw [map_mul]; exact (mul_le_mul_right h0 _).trans_lt m2
  have t1 : v (l * (f.coeff 1 / l - f.coeff l * μ ^ (l - 1))) < v l * v p := by
    rw [map_mul]; exact (mul_le_mul_right h1 _).trans_lt m2
  have := v.map_sub_lt (v.map_add_lt (v.map_add_lt (E.trans_lt m1) t0) (ml v vμ.le (ml v w1 t1)))
    (ml v (hf l) (ml v (pw v vμ.le l) (b.trans_lt m1)))
  rw [e]; convert this using 2
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel]; field_simp; ring
theorem pick {l : ℕ} (t : ℕ → Γ) {p : Γ} (h : ∏ a ∈ range l, t a < p ^ l) : ∃ a < l, t a < p := by
  by_contra hn
  push Not at hn
  have := Finset.pow_card_le_prod (range l) t p fun a ha => hn a (mem_range.1 ha)
  rw [card_range] at this; exact absurd h (not_lt.2 this)
end TotallyRealModularity.P.K
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve Finset
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant act)
open MoretBaillyTheory (yc)
namespace TotallyRealModularity.P.K

theorem root (d : DivisionPolynomialRootTorsion) {W : WeierstrassCurve Qb} (hΔ : W.Δ ≠ 0) {l : ℕ} (ho : Odd l) (x₀ : Qb) {P : Pt W} (h0 : P ≠ 0)
    (hP : l • P = 0) : (taylor x₀ (W.preΨ' l)).eval (xc P - x₀) = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl h0
  · rw [taylor_eval, sub_add_cancel]; exact (d _ W l x y h hΔ ho).1 hP

theorem nodup (d : DivisionPolynomialRootTorsion) {W : WeierstrassCurve Qb} (hΔ : W.Δ ≠ 0) {l : ℕ} (ho : Odd l) (x₀ : Qb) :
    (taylor x₀ (W.preΨ' l)).roots.Nodup := by
  have l0 : l ≠ 0 := ho.pos.ne'
  have l1 : (l : Qb) ≠ 0 := Nat.cast_ne_zero.2 l0
  obtain ⟨-, fin, hc⟩ := EllipticTateModule.L.n1 Qb W l hΔ l0
  have := Fintype.ofFinite {P : Pt W // l • P = 0}
  have f0 : taylor x₀ (W.preΨ' l) ≠ 0 := by rw [Ne, taylor_eq_zero]; exact W.preΨ'_ne_zero l1
  have h1 := card_le_mul_card_image_of_maps_to (f := fun P : {P : Pt W // l • P = 0} => xc P.1 - x₀)
    (s := univ.erase ⟨0, smul_zero _⟩) (t := (taylor x₀ (W.preΨ' l)).roots.toFinset) (fun P hP => by
      rw [Multiset.mem_toFinset, mem_roots f0]
      exact root d hΔ ho x₀ (fun h => (mem_erase.1 hP).1 (Subtype.ext h)) P.2) 2 (fun b _ => by
      rcases (filter (fun P : {P : Pt W // l • P = 0} => xc P.1 - x₀ = b)
        (univ.erase ⟨0, smul_zero _⟩)).eq_empty_or_nonempty with h | ⟨P, hP⟩
      · rw [h]; simp
      refine (card_le_card (t := {P, ⟨-P.1, by rw [smul_neg, P.2, neg_zero]⟩}) fun Q hQ => ?_).trans card_le_two
      simp only [mem_filter, mem_erase, Ne, Subtype.ext_iff, mem_insert, mem_singleton] at hP hQ ⊢
      obtain ⟨_ | ⟨x, y, h⟩, _⟩ := P
      · exact absurd rfl hP.1.1
      obtain ⟨_ | ⟨x', y', h'⟩, _⟩ := Q
      · exact absurd rfl hQ.1.1
      exact Affine.Point.X_eq_iff.1 (sub_left_injective (hQ.2.trans hP.2.symm)))
  rw [card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card, hc l1] at h1
  have h2 := card_roots' (taylor x₀ (W.preΨ' l))
  rw [natDegree_taylor, W.natDegree_preΨ' l1, if_neg (Nat.not_even_iff_odd.2 ho)] at h2
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  have := Multiset.toFinset_card_le (taylor x₀ (W.preΨ' l)).roots
  omega

theorem poly (e : Exp) {l O ζ μ x₀ y₀} {W : WeierstrassCurve Qb} (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) :
    (∀ i, O.valuation ((taylor x₀ (W.preΨ' l)).coeff i) ≤ 1) ∧
    (∀ i, O.valuation ((taylor x₀ (W.preΨ' l)).derivative.coeff i) ≤ O.valuation l) ∧
    ∃ i, ¬ O.valuation ((taylor x₀ (W.preΨ' l)).coeff i) < 1 := by
  obtain ⟨a₂, h2⟩ : ∃ a : O, (a : Qb) = W.a₂ := ⟨⟨_, (O.valuation_le_one_iff _).1 h.int.a₂⟩, rfl⟩
  obtain ⟨a₄, h4⟩ : ∃ a : O, (a : Qb) = W.a₄ := ⟨⟨_, (O.valuation_le_one_iff _).1 h.int.a₄⟩, rfl⟩
  obtain ⟨x, rfl⟩ : ∃ a : O, (a : Qb) = x₀ := ⟨⟨_, (O.valuation_le_one_iff _).1 h.x.1⟩, rfl⟩
  have eW : W = (cv a₂ a₄).map O.subtype := by rw [h.eq, ← h2, ← h4]; simp [cv, WeierstrassCurve.map]
  have eψ : W.preΨ' l = ((cv a₂ a₄).preΨ' l).map O.subtype := by rw [← map_preΨ', ← eW]
  have ef : taylor (x : Qb) (W.preΨ' l) = (taylor x ((cv a₂ a₄).preΨ' l)).map O.subtype := by rw [map_taylor, ← eψ]; rfl
  obtain ⟨p, χ, hp, -⟩ := e l O a₂ a₄ h.prime h.five
  refine ⟨fun i => by rw [ef, coeff_map]; exact O.valuation_le_one _, fun i => ?_, ?_⟩
  · have : (taylor x ((cv a₂ a₄).preΨ' l)).derivative =
        C (l : O) * (expand O l p.derivative * X ^ (l - 1) + χ.derivative).comp (X + C x) := by
      rw [taylor_apply, derivative_comp, hp]; simp [derivative_expand]; ring
    rw [ef, derivative_map, this, coeff_map, coeff_C_mul, map_mul, map_natCast, mul_comm]
    exact mle _ (O.valuation_le_one _) le_rfl
  · by_contra hn
    push Not at hn
    have z : ∀ x : O, IsLocalRing.residue O x = 0 ↔ O.valuation (x : Qb) < 1 := fun x => by
      rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
    have : (taylor x ((cv a₂ a₄).preΨ' l)).map (IsLocalRing.residue O) = 0 := by
      ext j; rw [coeff_map, coeff_zero, z]; have := hn j; rwa [ef, coeff_map] at this
    rw [map_taylor, taylor_eq_zero] at this
    have h1 := (z _).1 ((coeff_map _ _).symm.trans (congrArg (coeff · (l * ((l - 1) / 2))) this))
    have h3 : O.valuation (hs l W) = 1 := u1 _ (b := μ ^ (l - 1)) (by simp [h.mu.1]) (by rw [Valuation.map_sub_swap]; exact h.mu.2)
    rw [hs, eψ, coeff_map] at h3
    exact h1.ne h3

theorem lift (d : DivisionPolynomialRootTorsion) {l O ζ μ x₀ y₀} {W : WeierstrassCurve Qb} (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) {r : Qb}
    (hr : (taylor x₀ (W.preΨ' l)).eval r = 0) (vr : O.valuation r < 1) : ∃ Q : Pt W, IsTorsionPointLifting l O x₀ y₀ Q ∧ xc Q - x₀ = r := by
  have hΔ : W.Δ ≠ 0 := fun e => by simpa [e] using h.int.Δ
  have ho : Odd l := h.prime.odd_of_ne_two (by have := h.five; omega)
  have key : ∀ y, y ^ 2 = (r + x₀) ^ 3 + W.a₂ * (r + x₀) ^ 2 + W.a₄ * (r + x₀) → O.valuation (y - y₀) < 1 →
      ∃ Q : Pt W, IsTorsionPointLifting l O x₀ y₀ Q ∧ xc Q - x₀ = r := fun y e hy => by
    have ns : W.toAffine.Nonsingular (r + x₀) y := by
      rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, h.eq, Affine.equation_iff]; simpa [cv] using e
    exact ⟨.some _ _ ns, ⟨(d _ W l _ _ ns hΔ ho).2 (by rwa [taylor_eval] at hr), by simpa [xc] using vr, hy⟩, by simp [xc]⟩
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq ((r + x₀) ^ 3 + W.a₂ * (r + x₀) ^ 2 + W.a₄ * (r + x₀)) two_pos
  have x1 := O.valuation.map_add_le vr.le h.x.1
  have s : O.valuation ((y - y₀) * (-y - y₀)) < 1 := by
    have := O.valuation.map_sub_lt h.y.2 (mr _ vr (O.valuation.map_add_le (O.valuation.map_add_le (O.valuation.map_add_le
      (O.valuation.map_add_le (pw _ x1 2) (mle _ x1 h.x.1)) (pw _ h.x.1 2))
      (mle _ h.int.a₂ (O.valuation.map_add_le x1 h.x.1))) h.int.a₄))
    convert this using 2; linear_combination -e
  by_cases h1 : O.valuation (y - y₀) < 1
  · exact key y e h1
  · refine key (-y) (by rw [neg_sq, e]) ?_
    rw [map_mul] at s
    exact (le_mul_of_one_le_left' (not_lt.1 h1)).trans_lt s

theorem galois_action_points_spec {W : WeierstrassCurve Qb} (g : G) (he : W = cv W.a₂ W.a₄) (h2 : g W.a₂ = W.a₂) (h4 : g W.a₄ = W.a₄) :
    W = W.map (g : Qb →+* Qb) ∧ (∀ (n : ℕ) P, act W g (n • P) = n • act W g P) ∧ (∀ P, xc (act W g P) = g (xc P)) ∧
      ∀ P, yc (act W g P) = g (yc P) := by
  have e : W = W.map (g : Qb →+* Qb) := by rw [he]; simp [cv, WeierstrassCurve.map, h2, h4]
  obtain ⟨-, ad, hx⟩ := (EllipticTateModule.L.pm Qb Qb W).1 (g : Qb →+* Qb) W e
  refine ⟨e, fun n P => map_nsmul (AddMonoidHom.mk' (act W g) ad) n P, hx, fun P => ?_⟩
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · have ns : W.toAffine.Nonsingular (g x) (g y) := by
      have := (W.toAffine.map_nonsingular (f := (g : Qb →+* Qb)) g.injective x y).2 h
      rw [e]; exact this
    simp only [act, EllipticTateModule.pm, dif_pos ns]; rfl

theorem smod {A : Type} [AddCommGroup A] {T : A} {l a b : ℕ} (hT : l • T = 0) (h : a ≡ b [MOD l]) : a • T = b • T := by
  rw [nsmul_eq_mod_nsmul a hT, nsmul_eq_mod_nsmul b hT, h]
end TotallyRealModularity.P.K
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve Finset
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant act)
open MoretBaillyTheory (yc)
namespace TotallyRealModularity.P.K

theorem nE {l : ℕ} {O : ValuationSubring Qb} {x₀ y₀} {W : WeierstrassCurve Qb} {Q : Pt W} (hx : O.valuation x₀ ≤ 1)
    (hy : O.valuation y₀ = 1) (h : IsTorsionPointLifting l O x₀ y₀ Q) : Q ≠ 0 ∧ ¬ E1 O.valuation Q := by
  have h0 : Q ≠ 0 := by
    rintro rfl
    have := h.2.2
    rw [show yc (0 : Pt W) = 0 from rfl, zero_sub, Valuation.map_neg, hy] at this
    exact lt_irrefl _ this
  refine ⟨h0, fun e => e.elim h0 fun e => absurd e (not_lt.2 ?_)⟩
  simpa using O.valuation.map_add_le h.2.1.le hx

theorem dif {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {ζ μ y y₀ s : K} {a : ℕ}
    (vp : v (ζ - 1) < 1) (p0 : ζ - 1 ≠ 0) (vμ : v μ = 1) (vl : v (-2 * y₀ / μ) = 1) (hy : v (y - y₀) < 1)
    (h : v (s + 2 * a * y * (ζ - 1) / μ) < v (ζ - 1)) : v (s - -2 * y₀ / μ * (ζ ^ a - 1)) < v (ζ - 1) := by
  have a1 : v (2 * a / μ) ≤ 1 := by
    rw [map_div₀, vμ, div_one]; exact_mod_cast nat_le v (2 * a)
  have := v.map_sub_lt (v.map_sub_lt h (ml v vl.le (zp v vp p0 a))) (ml v a1 (ms v hy p0))
  convert this using 2; ring
end TotallyRealModularity.P.K

namespace TotallyRealModularity.P
open K
theorem krasner_step (d : DivisionPolynomialRootTorsion) (e : Exp) (n : Nrm) : Kra := by
  intro l O ζ μ x₀ y₀ W D y h hD un hc h0
  obtain ⟨vy, hp, T, Q, hT, hQ, -, ker, hTa, orb, hdf⟩ := n l O ζ μ x₀ y₀ W h
  set v := O.valuation with hv
  have hl := h.prime
  have h5 := h.five
  have vl : v l < 1 := h.vl
  have vμ : v μ = 1 := h.mu.1
  have hΔ : W.Δ ≠ 0 := fun e => by simpa [e] using h.int.Δ
  have ho : Odd l := hl.odd_of_ne_two (by omega)
  have p0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (h.zeta.ne_one hl.one_lt)
  have vp : v (ζ - 1) < 1 := by
    by_contra h; exact absurd (hp ▸ one_le_pow_of_one_le' (not_lt.1 h) _) (not_le.2 vl)
  have valuation_lambda_eq_one : v (-2 * y₀ / μ) = 1 := by
    have := nat_eq v hl vl (n := 2) fun h => by have := Nat.le_of_dvd two_pos h; omega
    rw [map_div₀, map_mul, v.map_neg, vy, vμ]; simpa using this
  have df : ∀ (Q' : Pt W) (a : ℕ), IsTorsionPointLifting l O x₀ y₀ Q' →
      v (xc (Q' + a • T) - xc Q' - -2 * y₀ / μ * (ζ ^ a - 1)) < v (ζ - 1) := fun Q' a hq =>
    dif v vp p0 vμ valuation_lambda_eq_one hq.2.2 (hdf Q' a hq.1 (nE h.x.1 vy hq).2).2.2
  obtain ⟨hf, hd, nz⟩ := poly e h
  have hq : ∀ a : ℕ, IsTorsionPointLifting l O x₀ y₀ (Q + a • T) := fun a => (orb _).2 ⟨a, rfl⟩
  obtain ⟨c1, c2⟩ := core O hl vl h.zeta vp _ hf hd nz (nodup d hΔ ho x₀) (fun a => xc (Q + a • T) - x₀)
    (fun a => (hq a).2.1) (fun a => root d hΔ ho x₀ (nE h.x.1 vy (hq a)).1 (hq a).1) (fun r hr vr => by
      obtain ⟨Q', q, rfl⟩ := lift d h hr vr
      obtain ⟨a, rfl⟩ := (orb _).1 q
      exact ⟨a % l, Nat.mod_lt _ hl.pos, by rw [nsmul_eq_mod_nsmul a hT.1]⟩) valuation_lambda_eq_one
    (fun a => by simpa using df Q a hQ)
  have fx : ∀ g ∈ D, (∀ i, g ((taylor x₀ (W.preΨ' l)).coeff i) = (taylor x₀ (W.preΨ' l)).coeff i) ∧
      g (-2 * y₀ / μ) = -2 * y₀ / μ := fun g hg => by
    obtain ⟨-, g2, g4, gμ, gx, gy, -⟩ := hD g hg
    refine ⟨fun i => ?_, by simp [gμ, gy, map_ofNat]⟩
    have := coeff_map (g : Qb →+* Qb) (p := taylor x₀ (W.preΨ' l)) i
    rw [map_taylor, ← map_preΨ', ← (galois_action_points_spec g h.eq g2 g4).1] at this
    simpa [gx] using this.symm
  rw [← taylor_coeff_zero x₀] at h0
  obtain ⟨-, w1, sm⟩ := small v hl h5 vl hp _ hf hd valuation_lambda_eq_one hc
    (un _ (fun g hg => by
      rw [map_add, map_mul, map_mul, map_pow, (fx g hg).2, map_div₀, map_div₀, map_sub, (fx g hg).1, (fx g hg).1,
        (hD g hg).2.2.2.2.2.2, map_natCast, map_one]) h0)
    (un _ (fun g hg => by
      rw [map_sub, map_mul, map_pow, (fx g hg).2, map_div₀, (fx g hg).1, (fx g hg).1, map_natCast]) c1)
  rw [c2 _ (ml v valuation_lambda_eq_one.le w1)] at sm
  obtain ⟨a₀, -, near⟩ := pick _ sm
  have orb' : ∀ Q', IsTorsionPointLifting l O x₀ y₀ Q' → ∃ a : ℕ, Q' = Q + a₀ • T + a • T := fun Q' q => by
    obtain ⟨b, rfl⟩ := (orb _).1 q
    refine ⟨b + (l - 1) * a₀, ?_⟩
    rw [add_assoc, ← add_nsmul, show a₀ + (b + (l - 1) * a₀) = b + a₀ * l by
      obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring, add_nsmul, mul_nsmul', hT.1, nsmul_zero, add_zero]
  refine ⟨T, _, hT, hq a₀, fun g hg => ?_⟩
  have hq0 := hq a₀
  generalize Q + a₀ • T = Q₁ at *
  obtain ⟨gv, g2, g4, gμ, gx, gy, -⟩ := hD g hg
  obtain ⟨-, gn, gxc, gyc⟩ := galois_action_points_spec g h.eq g2 g4
  have tor : ∀ P : Pt W, l • P = 0 → l • act W g P = 0 := fun P hP => by rw [← gn, hP]; rfl
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have t1 := (gv _).trans_lt hT.2.1
    have t2 := (gv _).trans_lt hT.2.2
    simp only [map_sub, map_mul, map_pow, gμ, hk, map_one, ← gxc, ← gyc] at t1 t2
    obtain ⟨a, ha⟩ := (ker _ (tor T hT.1)).1 (by
      rcases (ker T hT.1).2 ⟨1, by simp⟩ with h | h
      · exact .inl (by rw [h]; rfl)
      · exact .inr (by rwa [gxc, gv]))
    have hla : ¬ l ∣ a := by
      rintro ⟨c, rfl⟩
      rw [ha, mul_nsmul, hT.1, nsmul_zero, show xc (0 : Pt W) = 0 from rfl] at t1
      simp [vμ] at t1
    rw [ha] at t1 t2 ⊢
    have r := ratio v vμ (hTa a hla).1 (hTa a hla).2 t1 t2
    rw [map_mul, nat_eq v hl vl hla, one_mul] at r
    refine smod hT.1 (zmod v hl vl vp p0 ?_)
    convert v.map_sub_lt (zp v vp p0 a) r using 2; ring
  · obtain ⟨a, ha⟩ := orb' (act W g Q₁) ⟨tor _ hq0.1, by rw [gxc, ← gx, ← map_sub, gv]; exact hq0.2.1,
      by rw [gyc, ← gy, ← map_sub, gv]; exact hq0.2.2⟩
    have s1 := df Q₁ a hq0
    have s2 := (gv _).trans_lt near
    rw [map_sub, map_mul, (fx g hg).2, map_sub g, map_sub g, gx, hk, map_one, ← gxc, ha] at s2
    rw [ha]
    congr 1
    refine smod hT.1 (zmod v hl vl vp p0 ?_)
    have s3 := ml v valuation_lambda_eq_one.le (valuation_mul_lt_of_lt_one v w1 p0 (val_pow_sub_one_le v vp p0 k))
    have := v.map_add_lt (v.map_sub_lt (v.map_sub_lt near s2) s1) s3
    rw [← one_mul (v (ζ ^ a - ζ ^ k)), ← valuation_lambda_eq_one, ← map_mul]
    convert this using 2; ring
end TotallyRealModularity.P
end
section
open Polynomial EllipticTateModule WeierstrassCurve WeierstrassCurve.Affine
open MoretBaillyTheory (yc)
open scoped Classical
noncomputable section
namespace TotallyRealModularity.P.N
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {π : K → K'} {a b : K} {W' : WeierstrassCurve K'}
def w {W : WeierstrassCurve K} (T : Pt W) : K := yc T / xc T ^ 2
theorem eqn {x y : K} (h : (cv a b).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  simpa [cv] using (equation_iff ..).1 h.1
theorem eqP (T : Pt (cv a b)) : yc T ^ 2 = xc T ^ 3 + a * xc T ^ 2 + b * xc T := by
  rcases T with _ | ⟨x, y, h⟩
  · simp [xc, yc]
  · exact eqn h
theorem wU (hv : IsIntegralUnitDiscriminant v (cv a b)) {T : Pt (cv a b)} (h : 1 < v (xc T)) :
    U v (xc T * w T ^ 2) ∧ U v (yc T * w T ^ 3) := by
  have e := eqP T
  have n : xc T ≠ 0 := fun c => by simp [c] at h
  have u : v (xc T)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  have : U v (xc T * w T ^ 2) := by
    rw [U, show xc T * w T ^ 2 - 1 = (a + b * (xc T)⁻¹) * (xc T)⁻¹ by rw [w, div_pow, e]; field_simp; ring]
    exact valuation_mul_lt_one₂ (v.map_add_le hv.a₂ (mul_le1 hv.a₄ u.le)) u
  refine ⟨this, ?_⟩
  convert this.pow 2 using 1
  rw [w]; field_simp
theorem wv (hv : IsIntegralUnitDiscriminant v (cv a b)) {T : Pt (cv a b)} (h : E1 v T) : v (w T) ^ 2 = v (xc T)⁻¹ ∧ v (w T) < 1 := by
  rcases h with rfl | h
  · simp [w, xc, yc]
  · have := (wU hv h).1.val
    rw [map_mul, map_pow] at this
    have e : v (w T) ^ 2 = v (xc T)⁻¹ := by rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right this
    refine ⟨e, (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).1 ?_⟩
    rw [e, map_inv₀]; exact inv_lt_one_of_one_lt₀ h
theorem est (hv : IsIntegralUnitDiscriminant v (cv a b)) {Q T : Pt (cv a b)} (hQ : ¬ E1 v Q) (hy : v (yc Q) ≤ 1) (hT : E1 v T) :
    v (xc (Q + T) - xc Q + 2 * yc Q * w T) ≤ v (w T) ^ 2 := by
  obtain ⟨e2, w1⟩ := wv hv hT
  rw [E1, not_or, not_lt] at hQ
  rcases hT with rfl | hT
  · simp [w, yc]
  rcases Q with _ | ⟨x1, y1, h1⟩
  · exact absurd rfl hQ.1
  rcases T with _ | ⟨x2, y2, h2⟩
  · simp [xc] at hT
  have hx : v x1 ≤ 1 := hQ.2
  change 1 < v x2 at hT
  change v y1 ≤ 1 at hy
  have ne : x1 ≠ x2 := fun c => (c ▸ hx).not_gt hT
  have d0 := sub_ne_zero.2 ne
  have n : x2 ≠ 0 := fun c => by simp [c] at hT
  have u : v x2⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hT
  rw [Point.add_of_X_ne ne, e2]
  change v (y2 / x2 ^ 2) < 1 at w1
  simp only [xc, yc, w, slope_of_X_ne ne, addX, cv, toAffine]
  have e := eqn h2
  have id : (((y1 - y2) / (x1 - x2)) ^ 2 + 0 * ((y1 - y2) / (x1 - x2)) - a - x1 - x2 - x1 + 2 * y1 * (y2 / x2 ^ 2)) *
      (1 - x1 * x2⁻¹) ^ 2 = x2⁻¹ * (b + 3 * x1 ^ 2 + 2 * a * x1 + (y1 ^ 2 - x1 ^ 2 * (a + 2 * x1)) * x2⁻¹ +
        2 * y1 * (y2 / x2 ^ 2) * x1 * (x1 * x2⁻¹ - 2)) := by
    rw [show 1 - x1 * x2⁻¹ = -(x1 - x2) / x2 by field_simp; ring]
    field_simp
    linear_combination x2 ^ 2 * e
  have := congrArg v id
  rw [map_mul, map_pow, v.map_one_sub_of_lt (by rw [mul_comm, mul_comm]; exact valuation_mul_lt_one₂ hx u), one_pow, mul_one, map_mul] at this
  rw [this]
  have t2 : v 2 ≤ 1 := by simpa using valuation_natCast_le_one₆ v 2
  have t3 : v 3 ≤ 1 := by simpa using valuation_natCast_le_one₆ v 3
  have ha : v a ≤ 1 := hv.a₂
  have hb : v b ≤ 1 := hv.a₄
  have u' := u.le
  have w' := w1.le
  refine mul_le_of_le_one_right' ?_
  repeat' first | assumption | apply v.map_add_le | apply v.map_sub_le | apply mul_le1 | apply pow_le1

variable (h : Gd v π (cv a b) W')
include h
theorem reduction_add₅ (P Q) : red v π _ W' (P + Q) = red v π _ W' P + red v π (cv a b) W' Q := (EllipticTateModule.L.red _ _ _ _ _ _ _ h).2.1 P Q
theorem rz (P) : red v π (cv a b) W' P = 0 ↔ E1 v P := (EllipticTateModule.L.red _ _ _ _ _ _ _ h).2.2.1 P
theorem reduction_point_eq_some {P : Pt (cv a b)} (hP : ¬ E1 v P) : v (xc P) ≤ 1 ∧ v (yc P) ≤ 1 ∧
    ∃ h', red v π _ W' P = .some (π (xc P)) (π (yc P)) h' := by
  rw [E1, not_or, not_lt] at hP
  rcases P with _ | ⟨x, y, p⟩
  · exact absurd rfl hP.1
  exact ⟨hP.2, (EllipticTateModule.L.red _ _ _ _ _ _ _ h).2.2.2.1 x y p hP.2⟩
theorem nE {Q T : Pt (cv a b)} (hQ : ¬ E1 v Q) (hT : E1 v T) : ¬ E1 v (Q + T) := by
  rwa [← rz h, reduction_add₅ h, (rz h T).2 hT, add_zero, rz h]
theorem same {P Q : Pt (cv a b)} (hP : ¬ E1 v P) (hQ : ¬ E1 v Q) :
    E1 v (P - Q) ↔ v (xc P - xc Q) < 1 ∧ v (yc P - yc Q) < 1 := by
  obtain ⟨p1, p2, p, ep⟩ := reduction_point_eq_some h hP
  obtain ⟨q1, q2, q, eq⟩ := reduction_point_eq_some h hQ
  have := reduction_add₅ h (P - Q) Q
  rw [sub_add_cancel, ← sub_eq_iff_eq_add] at this
  rw [← rz h, ← this, sub_eq_zero, ep, eq, Point.some.injEq, req h.rd p1 q1, req h.rd p2 q2]
theorem kernelReduction_nsmul {T : Pt (cv a b)} (hT : E1 v T) (n : ℕ) : E1 v (n • T) := (WeierstrassFormalGroup.allG v h.int hT n).1.1
theorem valuation_y_eq_one_of_odd_torsion {P : Pt (cv a b)} (hP : ¬ E1 v P) {l : ℕ} (hl : Odd l) (lP : l • P = 0) : v (yc P) = 1 := by
  obtain ⟨p1, p2, p, ep⟩ := reduction_point_eq_some h hP
  refine p2.antisymm (not_lt.1 fun c => hP ?_)
  have e : red v π _ W' P + red v π _ W' P = 0 := by
    rw [ep]
    refine Point.add_self_of_Y_eq ?_
    rw [(h.rd.ker _ p2).2 c, negY]
    have := h.eq
    subst this
    simp [cv, r0 h.rd]
  rw [← reduction_add₅ h, rz h] at e
  obtain ⟨k, rfl⟩ := hl
  have := (EllipticTateModule.fg _ _ v _ _ _ h.int (kernelReduction_nsmul h e k) e).2.1
  rwa [show -(k • (P + P)) = P by
    rw [neg_eq_iff_add_eq_zero, ← lP, ← two_smul ℕ, ← mul_smul, add_smul, one_smul, mul_comm]] at this
theorem valuation_parameter_add_sub_lt (v2 : v 2 = 1) {Q : Pt (cv a b)} (hQ : ¬ E1 v Q) (hy : v (yc Q) = 1) {S T : Pt (cv a b)} (hS : E1 v S)
    (hT : E1 v T) {r : Γ} (r0 : r ≠ 0) (r1 : r < 1) (s : v (w S) ≤ r) (t : v (w T) ≤ r) :
    v (w (S + T) - w S - w T) < r := by
  obtain ⟨hA, -, c, -⟩ := EllipticTateModule.fg _ _ v _ S T h.int hS hT
  have hr : r ^ 2 < r := by rw [sq]; exact mul_lt_of_lt_one_left (zero_lt_iff.2 r0) r1
  rw [← (wv h.int hA).1, ← (wv h.int hS).1, ← (wv h.int hT).1] at c
  have s2 := (pow_le_pow_left' s 2).trans_lt hr
  have t2 := (pow_le_pow_left' t 2).trans_lt hr
  have hQS := nE h hQ hS
  have e1 := (est h.int hQ hy.le hA).trans_lt (c.trans_lt (max_lt s2 t2))
  have e2 := (est h.int hQ hy.le hS).trans_lt s2
  have e3 := (est h.int hQS (reduction_point_eq_some h hQS).2.1 hT).trans_lt t2
  have e4 : v (2 * (yc (Q + S) - yc Q) * w T) < r := by
    rw [map_mul, map_mul, v2, one_mul]
    exact (mul_le_mul' le_rfl t).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 r0)
      ((same h hQS hQ).1 (by rwa [add_sub_cancel_left])).2)
  have := v.map_add_lt (v.map_sub_lt (v.map_sub_lt e1 e2) e3) e4
  rw [add_assoc Q] at this
  rwa [show ∀ x1 x2 x3 y1 y2 s t u : K, x3 - x1 + 2 * y1 * u - (x2 - x1 + 2 * y1 * s) - (x3 - x2 + 2 * y2 * t) +
    2 * (y2 - y1) * t = 2 * y1 * (u - s - t) by intros; ring, map_mul, map_mul, v2, hy, one_mul, one_mul] at this
theorem val_param_nsmul_sub_lt (v2 : v 2 = 1) {Q : Pt (cv a b)} (hQ : ¬ E1 v Q) (hy : v (yc Q) = 1) {T : Pt (cv a b)}
    (hT : 1 < v (xc T)) (n : ℕ) : v (w (n • T) - n * w T) < v (w T) := by
  have r0 : v (w T) ≠ 0 := fun c => by simpa [c] using (wU h.int hT).1.val
  induction n with
  | zero => simpa [w, yc] using zero_lt_iff.2 r0
  | succ n ih =>
    have s : v (w (n • T)) ≤ v (w T) := by
      rw [← sub_add_cancel (w (n • T)) (n * w T)]
      exact v.map_add_le ih.le (by rw [map_mul]; exact mul_le_of_le_one_left' (valuation_natCast_le_one₆ v n))
    have := v.map_add_lt (valuation_parameter_add_sub_lt h v2 hQ hy (kernelReduction_nsmul h (.inr hT) n) (.inr hT) r0 (wv h.int (.inr hT)).2 s le_rfl) ih
    rw [succ_nsmul]; convert this using 2; push_cast; ring
theorem wsU (v2 : v 2 = 1) {Q : Pt (cv a b)} (hQ : ¬ E1 v Q) (hy : v (yc Q) = 1) {T : Pt (cv a b)}
    (hT : 1 < v (xc T)) {n : ℕ} (hn : v n = 1) : U v (w (n • T) / (n * w T)) ∧ 1 < v (xc (n • T)) := by
  have u := U.of (v := v) (a := w (n • T)) (b := n * w T) (by rw [map_mul, hn, one_mul]; exact val_param_nsmul_sub_lt h v2 hQ hy hT n)
  exact ⟨u, (kernelReduction_nsmul h (.inr hT) n).resolve_left fun c => u.ne (by rw [c]; simp [w, yc])⟩
end TotallyRealModularity.P.N
end
end
section
open Polynomial EllipticTateModule WeierstrassCurve WeierstrassCurve.Affine
open MoretBaillyTheory (yc)
open scoped Classical Nat
noncomputable section
namespace TotallyRealModularity.P.N
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {π : K → K'} {a b : K} {W' : WeierstrassCurve K'}
theorem xeq {W : WeierstrassCurve K} {P Q : Pt W} (p : P ≠ 0) (q : Q ≠ 0) (e : xc P = xc Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl p
  rcases Q with _ | ⟨x', y', h'⟩
  · exact absurd rfl q
  exact Point.X_eq_iff.1 e
theorem psi [IsAlgClosed K] (d : DivisionPolynomialRootTorsion) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) {l : ℕ} (ho : Odd l) (l0 : (l : K) ≠ 0) :
    ∃ Z : Finset K, (∀ x, x ∈ Z ↔ ∃ P : Pt W, l • P = 0 ∧ P ≠ 0 ∧ xc P = x) ∧ Z.card = (l ^ 2 - 1) / 2 ∧
      W.preΨ' l = C (l : K) * ∏ x ∈ Z, (X - C x) := by
  obtain ⟨-, f, c⟩ := EllipticTateModule.L.n1 K W l hΔ ho.pos.ne'
  have f : {P : Pt W | l • P = 0}.Finite := f
  have c : f.toFinset.card = l ^ 2 := by rw [← c l0, ← Set.ncard_eq_toFinset_card _ f]; rfl
  have ne := Nat.not_even_iff_odd.2 ho
  have hd := W.natDegree_preΨ' l0
  have hc := W.leadingCoeff_preΨ' l0
  rw [if_neg ne] at hd hc
  set s := f.toFinset.erase 0
  have hs : ∀ P, P ∈ s ↔ P ≠ 0 ∧ l • P = 0 := by simp [s]
  have cs : s.card = l ^ 2 - 1 := by rw [Finset.card_erase_of_mem (by simp), c]
  have c2 := Finset.card_le_mul_card_image (f := xc) s 2 fun x hx => by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hx
    refine (Finset.card_le_card (t := {Q, -Q}) fun P hP => ?_).trans Finset.card_le_two
    rw [Finset.mem_filter] at hP
    simpa using xeq ((hs P).1 hP.1).1 ((hs Q).1 hQ).1 hP.2
  have le : (s.image xc).val ≤ (W.preΨ' l).roots := Finset.val_le_iff_val_subset.2 fun x hx => by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hx
    rw [hs] at hQ
    rcases Q with _ | ⟨x, y, h⟩
    · exact absurd rfl hQ.1
    exact (mem_roots (W.preΨ'_ne_zero l0)).2 ((d K W l x y h hΔ ho).1 hQ.2)
  have cr := (IsAlgClosed.splits (W.preΨ' l)).natDegree_eq_card_roots
  have e := Multiset.eq_of_le_of_card_le le (by rw [← cr, hd, Finset.card_val]; omega)
  refine ⟨s.image xc, fun x => ?_, by rw [← Finset.card_val, e, ← cr, hd], ?_⟩
  · simp only [Finset.mem_image, hs]; exact exists_congr fun P => by tauto
  · conv_lhs => rw [(IsAlgClosed.splits (W.preΨ' l)).eq_prod_roots, hc, ← e]
    rfl
theorem valuation_divisionPolynomial_coeff_le_one {W : WeierstrassCurve K} (hv : IsIntegralUnitDiscriminant v W) (l k : ℕ) : v ((W.preΨ' l).coeff k) ≤ 1 := by
  rw [← WeierstrassFormalGroup.integralModel_map_subtype v hv, map_preΨ', coeff_map]
  exact ((WeierstrassFormalGroup.W0 v hv).preΨ' l |>.coeff k).2
theorem exists_eq_nsmul_of_torsion_kernelOfReduction [IsAlgClosed K] {W : WeierstrassCurve K} (hv : IsIntegralUnitDiscriminant v W) {l : ℕ} (hl : l.Prime) (l0 : (l : K) ≠ 0)
    {T Q : Pt W} (T0 : T ≠ 0) (lT : l • T = 0) (eT : E1 v T) (lQ : l • Q = 0) (eQ : ¬ E1 v Q) {S : Pt W}
    (lS : l • S = 0) (eS : E1 v S) : ∃ n : ℕ, S = n • T := by
  obtain ⟨-, f, c⟩ := EllipticTateModule.L.n1 K W l (fun c => by simpa [c] using hv.Δ) hl.ne_zero
  have := Fact.mk hl
  let H := (nsmulAddMonoidHom (α := Pt W) l).ker
  have cH : Nat.card H = l ^ 2 := c l0
  have : Finite H := f
  let E : AddSubgroup (Pt W) :=
    { carrier := {P | E1 v P}
      zero_mem' := .inl rfl
      add_mem' := fun p q => (EllipticTateModule.fg _ _ v _ _ _ hv p q).1
      neg_mem' := fun p => (EllipticTateModule.fg _ _ v _ _ _ hv p p).2.1 }
  have : Finite (E ⊓ H : AddSubgroup _) := Finite.of_injective _ (AddSubgroup.inclusion_injective inf_le_right)
  obtain ⟨i, hi, ci⟩ := (Nat.dvd_prime_pow hl).1 (cH ▸ AddSubgroup.card_dvd_of_le (inf_le_right : E ⊓ H ≤ H))
  have i1 : i ≤ 1 := by
    by_contra c
    have e := AddSubgroup.eq_of_le_of_card_ge (inf_le_right : E ⊓ H ≤ H) (by rw [ci, cH, show i = 2 by omega])
    exact eQ (e.ge (show Q ∈ H from lQ)).1
  have o := addOrderOf_eq_prime lT T0
  have e := AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem (show T ∈ E ⊓ H from ⟨eT, lT⟩)) (by
    rw [ci, Nat.card_zmultiples, o]; exact (Nat.pow_le_pow_right hl.pos i1).trans_eq (pow_one l))
  obtain ⟨n, hn⟩ := (addOrderOf_pos_iff.1 (o ▸ hl.pos)).mem_multiples_iff_mem_zmultiples.2
    (e.ge (show S ∈ E ⊓ H from ⟨eS, lS⟩))
  exact ⟨n, hn.symm⟩
theorem half {W : WeierstrassCurve K} {l m : ℕ} (hl : l.Prime) (hm : l = 2 * m + 1) {T : Pt W} (T0 : T ≠ 0)
    (lT : l • T = 0) : Set.InjOn (fun n : ℕ => xc (n • T)) (Finset.Icc 1 m) ∧
    ∀ n : ℕ, n • T ≠ 0 → ∃ k ∈ Finset.Icc 1 m, xc (k • T) = xc (n • T) := by
  have := Fact.mk hl
  have o := addOrderOf_eq_prime lT T0
  have z : ∀ n, n • T = 0 → 0 < n → l ≤ n := fun n h p => o ▸ addOrderOf_le_of_nsmul_eq_zero p h
  constructor
  · intro i hi j hj e
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    rcases xeq (fun c => by have := z i c; omega) (fun c => by have := z j c; omega) e with c | c
    · exact nsmul_injOn_Iio_addOrderOf (show i < _ by omega) (show j < _ by omega) c
    · have := z (i + j) (by rw [add_smul, c, neg_add_cancel]); omega
  · intro n hn
    rw [← mod_addOrderOf_nsmul, o] at hn ⊢
    have := Nat.mod_lt n hl.pos
    generalize n % l = k at *
    have k0 : k ≠ 0 := fun c => hn (by simp [c])
    by_cases c : k ≤ m
    · exact ⟨k, Finset.mem_Icc.2 (by omega), rfl⟩
    · refine ⟨l - k, Finset.mem_Icc.2 (by omega), ?_⟩
      rw [← WeierstrassFormalGroup.xCoord_neg₄, show -((l - k) • T) = k • T by
        rw [neg_eq_iff_add_eq_zero, ← add_smul, Nat.sub_add_cancel this.le, lT]]
theorem core [IsAlgClosed K] (d : DivisionPolynomialRootTorsion) (h : Gd v π (cv a b) W') {l : ℕ} (hl : l.Prime) (h2 : l ≠ 2) (l0 : (l : K) ≠ 0)
    (vl : v l < 1) (hh : v (hs l (cv a b)) = 1) {x₀ : K} (hx : v x₀ ≤ 1) (hp : v (((cv a b).preΨ' l).eval x₀) < 1) :
    ∃ T Q : Pt (cv a b), l • T = 0 ∧ 1 < v (xc T) ∧ l • Q = 0 ∧ ¬ E1 v Q ∧ v (xc Q - x₀) < 1 ∧
      U v (hs l (cv a b) * w T ^ (l - 1) / -l) := by
  have ho := hl.odd_of_ne_two h2
  obtain ⟨Z, hZ, cZ, e⟩ := psi d (cv a b) (fun c => by simpa [c] using h.int.Δ) ho l0
  obtain ⟨c1, c2, c3⟩ := fac Z _ x₀ _ e (valuation_divisionPolynomial_coeff_le_one h.int l) _ hh _ rfl
  obtain ⟨x, xZ, hxx⟩ := c3 hx hp
  obtain ⟨Q, lQ, Q0, rfl⟩ := (hZ x).1 xZ
  have eQ : ¬ E1 v Q := fun c => c.elim Q0 fun c => c.not_ge (by
    rw [← sub_add_cancel (xc Q) x₀]; exact v.map_add_le hxx.le hx)
  obtain ⟨x, xL⟩ : (Z.filter fun x => ¬ v x ≤ 1).Nonempty := by
    by_contra c
    rw [Finset.not_nonempty_iff_eq_empty.1 c, Finset.prod_empty, mul_one] at c1
    exact vl.ne c1
  rw [Finset.mem_filter, not_le] at xL
  obtain ⟨T, lT, T0, rfl⟩ := (hZ x).1 xL.1
  have eT := xL.2
  refine ⟨T, Q, lT, eT, lQ, eQ, hxx, ?_⟩
  obtain ⟨m, hm⟩ := id ho
  obtain ⟨inj, sur⟩ := half hl hm T0 lT
  have v2 : v 2 = 1 := by
    simpa using valuation_natCast_eq_one_of_not_dvd₄ h.rd (a := 2) hl vl fun c => h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 c)
  have ws : ∀ k ∈ Finset.Icc 1 m, _ := fun k hk => wsU h v2 eQ (valuation_y_eq_one_of_odd_torsion h eQ ho lQ) eT (n := k) (valuation_natCast_eq_one_of_not_dvd₄ h.rd hl vl fun c => by
    have := Finset.mem_Icc.1 hk
    have := Nat.le_of_dvd (by omega) c
    omega)
  have eL : (Z.filter fun x => ¬ v x ≤ 1) = (Finset.Icc 1 m).image fun n => xc (n • T) := by
    ext x
    rw [Finset.mem_filter, not_le, hZ, Finset.mem_image]
    constructor
    · rintro ⟨⟨S, lS, S0, rfl⟩, eS⟩
      obtain ⟨n, rfl⟩ := exists_eq_nsmul_of_torsion_kernelOfReduction h.int hl l0 T0 lT (.inr eT) lQ eQ lS (.inr eS)
      exact sur n S0
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨_, by rw [smul_comm, lT, smul_zero], fun c => ?_, rfl⟩, (ws k hk).2⟩
      simpa [c, xc] using (ws k hk).2
  have cS := Finset.card_filter_add_card_filter_not (s := Z) fun x => v x ≤ 1
  rw [eL, Finset.card_image_of_injOn inj, Nat.card_Icc, cZ] at cS
  have cS : (Z.filter fun x => v x ≤ 1).card = l * ((l - 1) / 2) := by
    have : l ^ 2 = 2 * (l * m) + 2 * m + 1 := by rw [hm]; ring
    rw [show (l - 1) / 2 = m by omega]; omega
  rw [cS, eL, Finset.prod_image inj] at c2
  have p := U.prod (v := v) (Finset.Icc 1 m) (fun k => xc (k • T) * (k * w T) ^ 2) fun k hk => by
    have u := (ws k hk).1
    have n : w (k • T) ≠ 0 := fun c => u.ne (by simp [c])
    convert (wU h.int (ws k hk).2).1.mul (u.inv.pow 2) using 1
    rw [inv_div]; field_simp
  have wl := wilson hl vl hm
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    ← Nat.cast_prod, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial,
    Finset.Ico_add_one_right_eq_Icc] at p
  rw [Finset.prod_neg, Nat.card_Icc] at c2
  have n1 : (∏ k ∈ Finset.Icc 1 m, xc (k • T)) ≠ 0 := left_ne_zero_of_mul p.ne
  have n2 : (m ! : K) ≠ 0 := fun c => wl.ne (by simp [c])
  convert (c2.mul p).mul wl.inv using 1
  rw [hs, show l - 1 = 2 * m by omega, Nat.add_sub_cancel, pow_mul']
  rcases neg_one_pow_eq_or K m with c | c <;> rw [c] <;> field_simp
end TotallyRealModularity.P.N
end
end
section
open CharactersWithLocalConditions Polynomial EllipticTateModule WeierstrassCurve WeierstrassCurve.Affine
open MoretBaillyTheory (yc)
open scoped Classical
noncomputable section
namespace TotallyRealModularity.P
namespace N
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {π : K → K'} {a b : K} {W' : WeierstrassCurve K'}
theorem flip (h : Gd v π (cv a b) W') {Q : Pt (cv a b)} (hQ : ¬ E1 v Q) {y₀ x₀ : K} (hx : v (xc Q - x₀) < 1)
    (hy : v (y₀ ^ 2 - (x₀ ^ 3 + a * x₀ ^ 2 + b * x₀)) < 1) : v (yc Q - y₀) < 1 ∨ v (yc (-Q) - y₀) < 1 := by
  have x1 := (reduction_point_eq_some h hQ).1
  have x0 : v x₀ ≤ 1 := by rw [← sub_sub_cancel (xc Q) x₀]; exact v.map_sub_le x1 hx.le
  have e : yc (-Q) = - yc Q := by
    rcases Q with _ | ⟨x, y, p⟩
    · exact neg_zero.symm
    · rw [Point.neg_some]; simp [yc, cv]
  have ha : v a ≤ 1 := h.int.a₂
  have hb : v b ≤ 1 := h.int.a₄
  have : v ((yc Q - y₀) * (-yc Q - y₀)) < 1 := by
    rw [show (yc Q - y₀) * (-yc Q - y₀) = y₀ ^ 2 - (x₀ ^ 3 + a * x₀ ^ 2 + b * x₀) -
      (xc Q ^ 2 + xc Q * x₀ + x₀ ^ 2 + a * (xc Q + x₀) + b) * (xc Q - x₀) by linear_combination -eqP Q]
    refine v.map_sub_lt hy (valuation_mul_lt_one₂ ?_ hx)
    repeat' first | assumption | apply v.map_add_le | apply mul_le1 | apply pow_le1
  rw [e]
  by_contra! c
  rw [map_mul] at this
  exact this.not_ge (one_le_mul c.1 c.2)
theorem coord (hv : IsIntegralUnitDiscriminant v (cv a b)) {T : Pt (cv a b)} (hT : 1 < v (xc T)) {p μ : K} (hμ : v μ = 1)
    (u : U v (w T / (p / μ))) : v (p ^ 2 * xc T - μ ^ 2) < 1 ∧ v (p ^ 3 * yc T - μ ^ 3) < 1 := by
  have n : w T ≠ 0 := fun c => u.ne (by simp [c])
  have m : μ ≠ 0 := fun c => by simp [c] at hμ
  obtain ⟨u1, u2⟩ := wU hv hT
  constructor
  · refine (U.lt ?_).trans_eq (by rw [map_pow, hμ, one_pow])
    convert u1.mul (u.inv.pow 2) using 1
    rw [inv_div]; field_simp
  · refine (U.lt ?_).trans_eq (by rw [map_pow, hμ, one_pow])
    convert u2.mul (u.inv.pow 3) using 1
    rw [inv_div]; field_simp
end N
open N
theorem nrm (d : DivisionPolynomialRootTorsion) : Nrm := by
  intro l O ζ μ x₀ y₀ W o
  obtain ⟨hl, five, vl, hz, eq, int, ⟨mu, mh⟩, ⟨hx, hp⟩, hy, he⟩ := o
  generalize W.a₂ = a at *
  generalize W.a₄ = b at *
  subst eq
  set v := O.valuation
  have h : Gd v (rs O) (cv a b) _ := ⟨MoretBaillyTheory.AbsoluteGaloisTransfer.rd O, int, rfl⟩
  have h2 : l ≠ 2 := by omega
  have ho := hl.odd_of_ne_two h2
  have l0 : (l : Qb) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have m0 : μ ≠ 0 := fun c => by simp [c] at mu
  obtain ⟨p1, pU⟩ := cyc hl h2 hz vl l0
  have p0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hz.ne_one hl.one_lt)
  have hU : U v (hs l (cv a b) / μ ^ (l - 1)) := U.of (by rwa [map_pow, mu, one_pow, v.map_sub_swap])
  have hh : v (hs l (cv a b)) = 1 := by simpa [mu] using hU.val
  obtain ⟨T₁, Q₁, lT₁, eT₁, lQ₁, eQ₁, hx₁, u₁⟩ := core d h hl h2 l0 vl hh hx hp
  obtain ⟨Q, lQ, eQ, qx, qy⟩ : ∃ Q : Pt (cv a b), l • Q = 0 ∧ ¬ E1 v Q ∧ v (xc Q - x₀) < 1 ∧ v (yc Q - y₀) < 1 := by
    rcases flip h eQ₁ hx₁ he with c | c
    · exact ⟨Q₁, lQ₁, eQ₁, hx₁, c⟩
    · exact ⟨-Q₁, by rw [smul_neg, lQ₁, neg_zero], fun e => eQ₁ (by simpa using (EllipticTateModule.fg _ _ v _ _ _ int e e).2.1),
        by rwa [WeierstrassFormalGroup.xCoord_neg₄], c⟩
  have y1 := valuation_y_eq_one_of_odd_torsion h eQ ho lQ
  have y0 : v y₀ = 1 := by
    rw [← sub_sub_cancel (yc Q) y₀, v.map_sub_eq_of_lt_left (qy.trans_eq y1.symm), y1]
  have v2 : v 2 = 1 := by
    simpa using valuation_natCast_eq_one_of_not_dvd₄ h.rd (a := 2) hl vl fun c => h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 c)
  obtain ⟨k, hk, uk⟩ := fermat h.rd hl vl (u := w T₁ / ((ζ - 1) / μ)) (by
    have := hU.ne
    have : hs l (cv a b) ≠ 0 := fun c => by simp [c] at hh
    convert (u₁.mul hU.inv).mul pU.inv using 1
    rw [div_pow, div_pow]; field_simp)
  obtain ⟨u, eT⟩ := wsU h v2 eQ y1 eT₁ (valuation_natCast_eq_one_of_not_dvd₄ h.rd hl vl hk)
  have n₁ : (k : Qb) * w T₁ ≠ 0 := fun c => u.ne (by simp [c])
  have uT : U v (w (k • T₁) / ((ζ - 1) / μ)) := by
    convert u.mul uk using 1
    rw [← mul_div_assoc, div_mul_div_cancel₀ n₁]
  have lT : l • k • T₁ = 0 := by rw [smul_comm, lT₁, smul_zero]
  generalize k • T₁ = T at *
  have T0 : T ≠ 0 := fun c => by simp [c, xc] at eT
  have lm : ∀ n : ℕ, l • n • T = 0 := fun n => by rw [smul_comm, lT, smul_zero]
  have g : ∀ S : Pt (cv a b), l • S = 0 → (E1 v S ↔ ∃ n : ℕ, S = n • T) := fun S lS =>
    ⟨exists_eq_nsmul_of_torsion_kernelOfReduction int hl l0 T0 lT (.inr eT) lQ eQ lS, by rintro ⟨n, rfl⟩; exact kernelReduction_nsmul h (.inr eT) n⟩
  have vq : v ((ζ - 1) / μ) = v (ζ - 1) := by rw [map_div₀, mu, div_one]
  have vw : v (w T) = v (ζ - 1) := by
    have := uT.val
    rwa [map_div₀, vq, div_eq_one_iff_eq (v.ne_zero_iff.2 p0)] at this
  have q1 := (reduction_point_eq_some h eQ).1
  refine ⟨y0, ?_, T, Q, ⟨lT, coord int eT mu uT⟩, ⟨lQ, qx, qy⟩, eQ, g, fun n hn => ?_, fun S => ⟨?_, ?_⟩, fun S n lS eS => ?_⟩
  · have := pU.val
    rwa [map_div₀, map_pow, v.map_neg, div_eq_one_iff_eq (v.ne_zero_iff.2 l0)] at this
  · obtain ⟨u, e⟩ := wsU h v2 eQ y1 eT (valuation_natCast_eq_one_of_not_dvd₄ h.rd hl vl hn)
    refine coord int e mu ?_
    have : w T ≠ 0 := fun c => uT.ne (by simp [c])
    convert u.mul uT using 1
    field_simp
  · rintro ⟨lS, sx, sy⟩
    have eS : ¬ E1 v S := by
      rintro (rfl | c)
      · simp [yc] at sy; exact sy.ne y0
      · exact c.not_ge (by rw [← sub_add_cancel (xc S) x₀]; exact v.map_add_le sx.le hx)
    obtain ⟨n, hn⟩ := (g (S - Q) (by rw [smul_sub, lS, lQ, sub_self])).1 ((same h eS eQ).2
      ⟨by simpa using v.map_sub_lt sx qx, by simpa using v.map_sub_lt sy qy⟩)
    exact ⟨n, by rw [← hn, add_sub_cancel]⟩
  · rintro ⟨n, rfl⟩
    have e := kernelReduction_nsmul h (.inr eT) n
    obtain ⟨sx, sy⟩ := (same h (nE h eQ e) eQ).1 (by rwa [add_sub_cancel_left])
    exact ⟨by rw [smul_add, lQ, lm, add_zero], by simpa using v.map_add_lt sx qx, by simpa using v.map_add_lt sy qy⟩
  · have s1 := valuation_y_eq_one_of_odd_torsion h eS ho lS
    refine ⟨s1, (reduction_point_eq_some h eS).1, ?_⟩
    have e := kernelReduction_nsmul h (.inr eT) n
    have a1 := val_param_nsmul_sub_lt h v2 eQ y1 eT n
    rw [vw] at a1
    have a2 : v (n * (w T - (ζ - 1) / μ)) < v (ζ - 1) := by
      rw [map_mul]; exact (mul_le_of_le_one_left' (valuation_natCast_le_one₆ v n)).trans_lt (uT.lt.trans_eq vq)
    have a3 : v (w (n • T)) ≤ v (ζ - 1) := by
      rw [← sub_add_cancel (w (n • T)) (n * w T)]
      exact v.map_add_le a1.le (by rw [map_mul, vw]; exact mul_le_of_le_one_left' (valuation_natCast_le_one₆ v n))
    have a4 := ((est int eS s1.le e).trans (pow_le_pow_left' a3 2)).trans_lt
      (show _ < v (ζ - 1) by rw [sq]; exact mul_lt_of_lt_one_left (v.pos_iff.2 p0) p1)
    have a5 : v (2 * yc S * (w (n • T) - n * w T + n * (w T - (ζ - 1) / μ))) < v (ζ - 1) := by
      rw [map_mul, map_mul, v2, s1, one_mul, one_mul]; exact v.map_add_lt a1 a2
    convert v.map_sub_lt a4 a5 using 2
    ring
end TotallyRealModularity.P
end
end
