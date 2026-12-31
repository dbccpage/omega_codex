import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part15
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.IntegralClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
section
variable {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K] {E : Type} [Field E] [Algebra (RatFunc K) E] [FiniteDimensional (RatFunc K) E] [Algebra K E] [IsScalarTower K (RatFunc K) E]
variable (K E) in
abbrev d1x : E := algebraMap (RatFunc K) E RatFunc.X
variable (K) in
def regularFunctionAlong (y a : E) : Prop := ∀ V : Place K E, y ∈ V.1 → a ∈ V.1
variable (K) in
def regularFormAlong (y f : E) : Prop := ∀ V : Place K E, y ∈ V.1 → 0 ≤ formOrder₂ V f
variable (K) in
structure d1H (w : AbsoluteValue E ℝ) : Prop where
  na : IsNonarchimedean w
  hc : ∀ c : K, w (algebraMap K E c) = ‖c‖
  x1 : w (d1x K E) ≤ 1
  x2 : ∀ c : K, 1 ≤ w (d1x K E - algebraMap K E c)
  vg : ∀ a, ∃ c : K, w a = ‖c‖
  sat : ∀ y, y = d1x K E ∨ y = (d1x K E)⁻¹ → ∀ a, regularFunctionAlong K y a → w a ≤ 1 → ∀ U : ValuationSubring E, (∀ c : K, ‖c‖ ≤ 1 → algebraMap K E c ∈ U) → y ∈ U → a ∈ U
omit [CharZero K] [IsAlgClosed K] [FiniteDimensional (RatFunc K) E] in
theorem algebraMap_ratFunc_eq_aeval (q : K[X]) : algebraMap (RatFunc K) E (algebraMap K[X] _ q) = aeval (d1x K E) q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, aeval_algebraMap_apply]
omit [CharZero K] [IsAlgClosed K] [FiniteDimensional (RatFunc K) E] [Algebra K E] [IsScalarTower K (RatFunc K) E] in
theorem d1_x0 : d1x K E ≠ 0 := (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
variable {w : AbsoluteValue E ℝ} (H : d1H K w)
include H
omit [CharZero K] [IsAlgClosed K] [FiniteDimensional (RatFunc K) E] [IsScalarTower K (RatFunc K) E] in
theorem abv_coordinate_eq_one : w (d1x K E) = 1 := le_antisymm H.x1 (by simpa using H.x2 0)
omit [CharZero K] in
theorem exists_greatest_valuation_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation E Γ) (h1 : ∀ a, ν a ≤ 1 → w a ≤ 1) (h2 : ∀ c : K, ‖c‖ ≤ 1 → ν (algebraMap K E c) ≤ 1)
    {u : E} (u1 : w u ≤ 1) (u2 : 1 < ν u) : ∃ s, ν s < 1 ∧ ∀ a, ν a < 1 → ν a ≤ ν s := by
  classical
  have lt : ∀ a b, w a < w b → ν a < ν b := fun a b l => not_le.1 fun l' => by
    have b0 : b ≠ 0 := w.pos_iff.1 ((w.nonneg a).trans_lt l)
    have a0 : 0 < ν a := ((ν.pos_iff).2 b0).trans_le l'
    have := h1 (b / a) (by rw [map_div₀]; exact (div_le_one₀ a0).2 l')
    rw [map_div₀, div_le_one (w.pos (ν.pos_iff.1 a0))] at this
    exact absurd l (not_lt.2 this)
  have eq : ∀ a b, ν a = ν b → w a = w b := fun a b e => le_antisymm (not_lt.1 fun l => (lt _ _ l).ne' e) (not_lt.1 fun l => (lt _ _ l).ne e)
  have un : ∀ c : K, ‖c‖ = 1 → ν (algebraMap K E c) = 1 := fun c e => le_antisymm (h2 c e.le) (by
    have := h2 c⁻¹ (by rw [norm_inv, e, inv_one])
    rw [map_inv₀, map_inv₀, inv_le_one₀ (ν.pos_iff.2 ((_root_.map_ne_zero _).2 (by rintro rfl; simp at e)))] at this
    exact this)
  set x := d1x K E with hx
  have wx : w x = 1 := abv_coordinate_eq_one H
  have big : ∀ (z t : E) (γ : K), w z = 1 → 1 < ‖γ‖ → ∃ c : K, c ≠ 0 ∧ ∃ m : ℤ, ν (z - algebraMap K E γ) = ν (algebraMap K E c) * ν t ^ m := fun z t γ e l =>
    ⟨γ, by rintro rfl; norm_num at l, 0, by rw [zpow_zero, mul_one]; exact ν.map_sub_eq_of_lt_right (lt _ _ (by rw [e, H.hc]; exact l))⟩
  obtain ⟨t, t1, t2, ht⟩ : ∃ t, w t = 1 ∧ ν t ≤ 1 ∧ ∀ γ : K, ∃ c : K, c ≠ 0 ∧ ∃ m : ℤ, ν (x - algebraMap K E γ) = ν (algebraMap K E c) * ν t ^ m := by
    by_cases l : 1 < ν x
    · refine ⟨x⁻¹, by rw [map_inv₀, wx, inv_one], by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l.le, fun γ => ?_⟩
      rcases le_or_gt ‖γ‖ 1 with g | g
      · exact ⟨1, one_ne_zero, -1, by simpa using ν.map_sub_eq_of_lt_left ((h2 γ g).trans_lt l)⟩
      · exact big _ _ _ wx g
    by_cases l2 : ∃ γ : K, ν (x - algebraMap K E γ) < 1
    · obtain ⟨δ, hδ⟩ := l2
      have e := le_antisymm (h1 _ hδ.le) (H.x2 δ)
      refine ⟨_, e, hδ.le, fun γ => ?_⟩
      rw [show x - algebraMap K E γ = x - algebraMap K E δ - algebraMap K E (γ - δ) by rw [map_sub]; ring]
      rcases lt_trichotomy ‖γ - δ‖ 1 with g | g | g
      · exact ⟨1, one_ne_zero, 1, by rw [map_one, map_one, one_mul, zpow_one]; exact ν.map_sub_eq_of_lt_left (lt _ _ (by rw [e, H.hc]; exact g))⟩
      · exact ⟨1, one_ne_zero, 0, by rw [map_one, map_one, one_mul, zpow_zero, ← un _ g]; exact ν.map_sub_eq_of_lt_right (by rw [un _ g]; exact hδ)⟩
      · exact big _ _ _ e g
    · refine ⟨1, w.map_one, ν.map_one.le, fun γ => ?_⟩
      rcases le_or_gt ‖γ‖ 1 with g | g
      · exact ⟨1, one_ne_zero, 0, by simpa using le_antisymm (ν.map_sub_le (not_lt.1 l) (h2 γ g)) (not_lt.1 fun l => l2 ⟨γ, l⟩)⟩
      · exact big _ _ _ wx g
  have t0 : ν t ≠ 0 := (_root_.map_ne_zero ν).2 (by rintro rfl; simp at t1)
  let P : E → Prop := fun z => ∃ c : K, c ≠ 0 ∧ ∃ m : ℤ, ν z = ν (algebraMap K E c) * ν t ^ m
  have Pm : ∀ a b, P a → P b → P (a * b) := by
    rintro a b ⟨c, c0, m, e⟩ ⟨d, d0, n, f⟩
    exact ⟨c * d, mul_ne_zero c0 d0, m + n, by rw [map_mul, map_mul, map_mul, e, f, zpow_add₀ t0, mul_mul_mul_comm]⟩
  have Pz : ∀ a (n : ℤ), P a → P (a ^ n) := by
    rintro a n ⟨c, c0, m, e⟩
    exact ⟨c ^ n, zpow_ne_zero _ c0, m * n, by rw [map_zpow₀, map_zpow₀, map_zpow₀, e, mul_zpow, zpow_mul]⟩
  have Pd : ∀ a b, P a → P b → P (a / b) := fun a b h h' => by rw [div_eq_mul_inv, ← zpow_neg_one]; exact Pm _ _ h (Pz _ _ h')
  have Pq : ∀ q : K[X], q ≠ 0 → P (aeval x q) := d1_ind _ (fun c h => ⟨c, by rintro rfl; simp at h, 0, by simp⟩) fun γ q ih h => by
    rw [map_mul, map_sub, aeval_X, aeval_C]; exact Pm _ _ (ht γ) (ih (right_ne_zero_of_mul h))
  have Pr : ∀ r : RatFunc K, r ≠ 0 → P (algebraMap _ E r) := fun r h => by
    rw [← r.num_div_denom, map_div₀, algebraMap_ratFunc_eq_aeval, algebraMap_ratFunc_eq_aeval]; exact Pd _ _ (Pq _ (RatFunc.num_ne_zero h)) (Pq _ r.denom_ne_zero)
  set N := (Module.finrank (RatFunc K) E).factorial with hN
  have Pa : ∀ a, a ≠ 0 → P (a ^ N) := fun a a0 => by
    set q := minpoly (RatFunc K) a
    have q0 : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    have e : ∑ i ∈ q.support, algebraMap _ E (q.coeff i) * a ^ i = 0 := by
      have := minpoly.aeval (RatFunc K) a
      rwa [aeval_def, eval₂_eq_sum, sum_def] at this
    have nz : ∀ i ∈ q.support, algebraMap _ E (q.coeff i) ≠ 0 := fun i hi => (_root_.map_ne_zero _).2 (mem_support_iff.1 hi)
    obtain ⟨j, hj, hm⟩ := Finset.exists_max_image q.support (fun i => ν (algebraMap _ E (q.coeff i) * a ^ i)) (support_nonempty.2 q0)
    obtain ⟨i, hi, hl⟩ : ∃ i ∈ q.support \ {j}, ν (algebraMap _ E (q.coeff j) * a ^ j) ≤ ν (algebraMap _ E (q.coeff i) * a ^ i) := by
      by_contra! h
      have := ν.map_sum_eq_of_lt hj h
      rw [e, map_zero] at this
      exact (_root_.map_ne_zero ν).2 (mul_ne_zero (nz j hj) (pow_ne_zero _ a0)) this.symm
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    have e2 := le_antisymm hl (hm i hi.1)
    have k1 := (le_natDegree_of_mem_supp i hi.1).trans (minpoly.natDegree_le (A := RatFunc K) a)
    have k2 := (le_natDegree_of_mem_supp j hj).trans (minpoly.natDegree_le (A := RatFunc K) a)
    obtain ⟨m, hm⟩ : ((i : ℤ) - j) ∣ (N : ℤ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by have := hi.2; omega) (by omega)))
    rw [← zpow_natCast, hm, zpow_mul]
    refine Pz _ _ ?_
    obtain ⟨c, c0, n, f⟩ := Pd _ _ (Pr _ (mem_support_iff.1 hj)) (Pr _ (mem_support_iff.1 hi.1))
    refine ⟨c, c0, n, Eq.trans ?_ f⟩
    rw [zpow_sub₀ a0, zpow_natCast, zpow_natCast, map_div₀, map_div₀, div_eq_div_iff ((_root_.map_ne_zero ν).2 (pow_ne_zero _ a0)) ((_root_.map_ne_zero ν).2 (nz i hi.1)), mul_comm, ← map_mul, ← map_mul, e2]
  have N0 : N ≠ 0 := Nat.factorial_ne_zero _
  have Pb : ∀ a, w a = 1 → ν a < 1 → ∃ m : ℕ, ν a ^ N = ν t ^ m := fun a e l => by
    obtain ⟨c, c0, m, f⟩ := Pa a (by rintro rfl; simp at e)
    have := eq _ _ (f.trans (by rw [← map_zpow₀, ← map_mul]))
    rw [map_pow, e, one_pow, map_mul, map_zpow₀, t1, one_zpow, mul_one, H.hc] at this
    rw [un c this.symm, one_mul, map_pow] at f
    have m0 : 0 ≤ m := not_lt.1 fun l2 => absurd (pow_lt_one₀ zero_le l N0) (by rw [f]; exact not_lt.2 (one_le_zpow_of_nonpos₀ (zero_lt_iff.2 t0) t2 l2.le))
    exact ⟨m.toNat, by rw [f, ← zpow_natCast, Int.toNat_of_nonneg m0]⟩
  have ex : ∃ m : ℕ, ∃ a, w a = 1 ∧ ν a < 1 ∧ ν a ^ N = ν t ^ m := by
    have e : w u⁻¹ = 1 := by
      rw [map_inv₀, le_antisymm u1 (not_lt.1 fun l => absurd (lt u 1 (by rwa [w.map_one])) (by rw [ν.map_one]; exact not_lt.2 u2.le)), inv_one]
    have l : ν u⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ u2
    obtain ⟨m, h⟩ := Pb _ e l
    exact ⟨m, _, e, l, h⟩
  obtain ⟨s, s1, s2, s3⟩ := Nat.find_spec ex
  refine ⟨s, s2, fun a l => ?_⟩
  rcases (h1 a l.le).lt_or_eq with g | g
  · exact (lt _ _ (by rwa [s1])).le
  · obtain ⟨m, h⟩ := Pb a g l
    rw [← pow_le_pow_iff_left₀ zero_le zero_le N0, h, s3]
    exact pow_le_pow_of_le_one zero_le t2 (Nat.find_min' ex ⟨a, g, l, h⟩)
def integralValueAtPlaceSubring (V : Place K E) : ValuationSubring E where
  carrier := {a | ∃ c : K, ‖c‖ ≤ 1 ∧ V.1.valuation (a - algebraMap K E c) < 1}
  zero_mem' := ⟨0, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
    refine ⟨c + d, ?_, ?_⟩
    · rw [← H.hc, map_add]; exact st_le H.na ((H.hc c).trans_le h1) ((H.hc d).trans_le h3)
    · rw [map_add, add_sub_add_comm]; exact Valuation.map_add_lt _ h2 h4
  neg_mem' := by
    rintro a ⟨c, h1, h2⟩
    exact ⟨-c, by rwa [norm_neg], by rwa [map_neg, ← neg_sub', Valuation.map_neg]⟩
  mul_mem' := by
    rintro a b ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
    refine ⟨c * d, by rw [norm_mul]; exact mul_le_one₀ h1 (norm_nonneg _) h3, ?_⟩
    have hb : V.1.valuation b ≤ 1 := by have := Valuation.map_add_le _ h4.le ((V.1.valuation_le_one_iff _).2 (V.2.1 d)); rwa [sub_add_cancel] at this
    rw [show a * b - algebraMap K E (c * d) = b * (a - algebraMap K E c) + algebraMap K E c * (b - algebraMap K E d) by rw [map_mul]; ring]
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' hb).trans_lt h2
    · exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans_lt h4
  mem_or_inv_mem' a := by
    by_cases h : a ∈ V.1
    · obtain ⟨c, hc⟩ := exists_value_thm V h
      rcases le_or_gt ‖c‖ 1 with g | g
      · exact .inl ⟨c, g, hc⟩
      · have c0 : c ≠ 0 := by rintro rfl; norm_num at g
        have e : V.1.valuation (algebraMap K E c) = 1 := by
          rw [← V.1.valuation.map_one]
          exact le_antisymm ((val_le_iff V ((_root_.map_ne_zero _).2 c0) one_ne_zero).2 (by rw [ord_const, ord_one])) ((val_le_iff V one_ne_zero ((_root_.map_ne_zero _).2 c0)).2 (by rw [ord_const, ord_one]))
        have e2 : V.1.valuation a = 1 := by rw [← e] at hc ⊢; exact Valuation.map_eq_of_sub_lt _ hc
        have a0 : a ≠ 0 := by rintro rfl; simp at e2
        refine .inr ⟨c⁻¹, by rw [norm_inv]; exact inv_le_one_of_one_le₀ g.le, ?_⟩
        rwa [map_inv₀, inv_sub_inv a0 ((_root_.map_ne_zero _).2 c0), map_div₀, map_mul, e, e2, mul_one, div_one, Valuation.map_sub_swap]
    · refine .inr ⟨0, by simp, ?_⟩
      rw [map_zero, sub_zero, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 fun l => h ((V.1.valuation_le_one_iff _).1 l))
omit H in
theorem d1_pole {y : E} (hy : y = d1x K E ∨ y = (d1x K E)⁻¹) : ∃ V : Place K E, y ∉ V.1 := by
  by_contra! h
  obtain ⟨c, hc⟩ := const_of_regular fun V => (mem_iff_ord V _).1 (h V)
  have : dx K E (d1x K E) = 0 := by
    rcases hy with rfl | rfl
    · rw [hc, Derivation.map_algebraMap]
    · rw [← inv_inv (d1x K E), hc, ← map_inv₀, Derivation.map_algebraMap]
  exact one_ne_zero (dx_X_eq_one.symm.trans this)
omit H [CharZero K] [IsAlgClosed K] [Algebra (RatFunc K) E] [FiniteDimensional (RatFunc K) E] [IsScalarTower K (RatFunc K) E] in
theorem regularFunctionAlong_smul {y a : E} (c : K) (h : regularFunctionAlong K y a) : regularFunctionAlong K y (c • a) := fun V hV => by rw [Algebra.smul_def]; exact mul_mem (V.2.1 c) (h V hV)
theorem exists_abv_sub_algebraMap_le_one {b b' : E} (h : regularFunctionAlong K (d1x K E) b) (h' : regularFunctionAlong K (d1x K E)⁻¹ b') (l : w (b + b') ≤ 1) : ∃ γ : K, w (b - algebraMap K E γ) ≤ 1 := by
  obtain ⟨V, hV⟩ := d1_pole (K := K) (E := E) (.inr rfl)
  have xV : V.1.valuation (d1x K E) < 1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀, not_le] at hV
    exact (one_lt_inv_iff₀.1 hV).2
  have k : ∀ u (γ : K), regularFunctionAlong K (d1x K E) u → V.1.valuation (u - algebraMap K E γ) < 1 → ‖γ‖ ≤ w u := fun u γ hu hγ => by
    have un : ∀ c d : K, V.1.valuation (u - algebraMap K E c) < 1 → V.1.valuation (u - algebraMap K E d) < 1 → c = d := fun c d h1 h2 => by
      have := Valuation.map_sub_lt _ h2 h1
      rw [sub_sub_sub_cancel_left, ← map_sub, val_lt_one_iff, ord_const, map_eq_zero, sub_eq_zero] at this
      exact this.resolve_right (by norm_num)
    obtain ⟨e, he⟩ := H.vg u
    by_cases e0 : e = 0
    · rw [e0, norm_zero, map_eq_zero] at he
      rw [un γ 0 hγ (by simp [he]), norm_zero]; exact w.nonneg _
    obtain ⟨c, c1, c2⟩ := H.sat _ (.inl rfl) _ (regularFunctionAlong_smul e⁻¹ hu) (by rw [d1_smul H.hc, he, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 e0)]) (integralValueAtPlaceSubring H V)
      (fun c l => ⟨c, l, by simp⟩) ⟨0, by simp, by simpa using xV⟩
    rw [un γ (e * c) hγ ?_, he, norm_mul]
    · exact mul_le_of_le_one_right (norm_nonneg _) c1
    · rw [show u - algebraMap K E (e * c) = algebraMap K E e * (e⁻¹ • u - algebraMap K E c) by rw [mul_sub, ← Algebra.smul_def, smul_inv_smul₀ e0, map_mul], map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 e))).trans_lt c2
  obtain ⟨γ, hγ⟩ := exists_value_thm V (h V ((V.1.valuation_le_one_iff _).1 xV.le))
  refine ⟨γ, not_lt.1 fun g => ?_⟩
  obtain ⟨e, he⟩ := H.vg (b - algebraMap K E γ)
  rw [he] at g
  have e0 : ‖e‖ ≠ 0 := (one_pos.trans g).ne'
  set u := e⁻¹ • (b - algebraMap K E γ) with hu
  set u' := e⁻¹ • (-b' - algebraMap K E γ) with hu'
  have r : regularFunctionAlong K (d1x K E) u := regularFunctionAlong_smul _ fun V hV => sub_mem (h V hV) (V.2.1 γ)
  have r' : regularFunctionAlong K (d1x K E)⁻¹ u' := regularFunctionAlong_smul _ fun V hV => sub_mem (neg_mem (h' V hV)) (V.2.1 γ)
  have u1 : w u = 1 := by rw [hu, d1_smul H.hc, he, norm_inv, inv_mul_cancel₀ e0]
  have u2 : w (u - u') < 1 := by
    rw [hu, hu', ← smul_sub, sub_sub_sub_cancel_right, sub_neg_eq_add, d1_smul H.hc, norm_inv]
    exact (mul_le_of_le_one_right (by positivity) l).trans_lt (inv_lt_one_of_one_lt₀ g)
  obtain ⟨δ, hδ⟩ := d1_const H.na H.hc u1.le fun W h1 h2 => by
    rcases W.mem_or_inv_mem (d1x K E) with m | m
    · exact H.sat _ (.inl rfl) _ r u1.le W h2 m
    · rw [← sub_add_cancel u u']
      exact add_mem (h1 _ u2) (H.sat _ (.inr rfl) _ r' (st_of_sub H.na u2 u1.le) W h2 m)
  have := k (u - algebraMap K E δ) (-δ) (fun V hV => sub_mem (r V hV) (V.2.1 δ)) (by
    rw [map_neg, sub_neg_eq_add, sub_add_cancel, hu, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 _))).trans_lt hγ)
  rw [norm_neg, ← H.hc, d1_eq H.na (hδ.trans_eq u1.symm), u1] at this
  exact absurd hδ (not_lt.2 this)
end
end ProPGrothendieck.CurveTowers.G
