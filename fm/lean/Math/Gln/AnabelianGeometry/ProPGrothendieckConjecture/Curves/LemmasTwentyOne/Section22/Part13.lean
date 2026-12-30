import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Polynomial Finset Filter
theorem slope_add_relations {K S : Type} [Field K] {E : Subfield K} {f : Cubic K} {r : ℕ} {u w b : Fin r → K} (hf : f.b ∈ E ∧ f.c ∈ E ∧ f.d ∈ E) (h : ∀ l, LiesOnCubicCurve f (u l) (w l) ∧ {u l, w l, b l} ⊆ (E : Set K) ∧ ∀ l', u l = u l' → w l = w l' → l = l')
    (x y : S → K) (o : ∀ v, LiesOnCubicCurve f (x v) (y v) ∧ ∀ l, x v ≠ u l) : shL E.toSubring x y fun l v => ph (x v) (y v) (u l) (w l) + b l := by
  have on : ∀ {x y}, LiesOnCubicCurve f x y → y ^ 2 = x ^ 3 + f.b * x ^ 2 + f.c * x + f.d := fun h => by simp [h.2.2, Cubic.toPoly, h.1]
  have hu : ∀ l, u l ∈ E := fun l => (h l).2.1 (by simp)
  have hw : ∀ l, w l ∈ E := fun l => (h l).2.1 (by simp)
  have hb : ∀ l, b l ∈ E := fun l => (h l).2.1 (by simp)
  obtain ⟨f1, f2, f3⟩ := hf
  have h1 : ∀ l v, ph (x v) (y v) (u l) (w l) * (x v - u l) = y v + w l := fun l v => div_mul_cancel₀ _ (sub_ne_zero.2 ((o v).2 l))
  have k : ∀ l v, ph (x v) (y v) (u l) (w l) * (y v - w l) = x v ^ 2 + x v * u l + u l ^ 2 + f.b * (x v + u l) + f.c := fun l v =>
    mul_left_cancel₀ (sub_ne_zero.2 ((o v).2 l)) (by linear_combination (y v - w l) * h1 l v + on (o v).1 - on (h l).1)
  have m : ∀ {a b c d : K}, a ∈ E → b ∈ E → c ∈ E → d ∈ E → ∀ t, ![a, b, c, d] t ∈ E.toSubring := fun a b c d t => by fin_cases t <;> assumption
  refine ⟨fun i j n => ?_, fun i => ⟨_, m (hb i) (hu i) (sub_mem (hw i) (mul_mem (hb i) (hu i))) f1, funext fun v => ?_⟩, fun i => ⟨_, m (hb i) (add_mem (hu i) f1) (hw i)
    (sub_mem (add_mem (add_mem (pow_mem (hu i) 2) (mul_mem f1 (hu i))) f2) (mul_mem (hw i) (hb i))), funext fun v => ?_⟩, _, m f1 f2 f3 f1, funext fun v => ?_⟩
  · obtain ⟨α, a0, a1, a2⟩ : ∃ α ∈ E, α * (u i - u j) = w i + w j ∧ α * (w i - w j) = u j ^ 2 + u j * u i + u i ^ 2 + f.b * (u j + u i) + f.c := by
      by_cases e : u i = u j
      · have z := sub_ne_zero.2 (mt ((h i).2.2 j e) n)
        refine ⟨_ / (w i - w j), div_mem (add_mem (add_mem (add_mem (add_mem (pow_mem (hu j) 2) (mul_mem (hu j) (hu i))) (pow_mem (hu i) 2)) (mul_mem f1 (add_mem (hu j) (hu i)))) f2) (sub_mem (hw i) (hw j)), ?_, div_mul_cancel₀ _ z⟩
        have := on (h i).1
        rw [e] at this
        rw [sub_eq_zero.2 e, mul_zero]
        exact mul_left_cancel₀ z (by linear_combination on (h j).1 - this)
      · have z := div_mul_cancel₀ (w i + w j) (sub_ne_zero.2 e)
        exact ⟨_, div_mem (add_mem (hw i) (hw j)) (sub_mem (hu i) (hu j)), z, mul_left_cancel₀ (sub_ne_zero.2 e) (by linear_combination (w i - w j) * z + on (h i).1 - on (h j).1)⟩
    refine ⟨_, m (add_mem a0 (hb j)) (sub_mem (hb i) a0) (sub_mem (sub_mem (add_mem (add_mem f1 (hu i)) (hu j)) (mul_mem a0 (hb i))) (mul_mem (sub_mem (hb i) a0) (hb j))) f1, funext fun v => mul_left_cancel₀ (sub_ne_zero.2 ((o v).2 j)) ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Matrix.cons_val]
    linear_combination ph (x v) (y v) (u i) (w i) * h1 j v + k i v - ph (x v) (y v) (u i) (w i) * a1 + α * h1 j v - α * h1 i v - a2
  all_goals simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Matrix.cons_val]
  exacts [by linear_combination h1 i v, by linear_combination k i v, by linear_combination on (o v).1]
variable {K : Type} [NontriviallyNormedField K]
section
variable {S : Type} {r : ℕ} {x y : S → K} {γ : Fin r → S → K} {s : S → ℝ} (hs : ∀ v, 1 ≤ s v ∧ ‖x v‖ = s v ^ 2 ∧ ‖y v‖ = s v ^ 3 ∧ ∀ l, ‖γ l v‖ ≤ s v)
include hs
theorem sh_bd {O : Subring K} {q n a} (h : a ∈ shR O x y γ q n) : ∃ C, ∀ v, ‖a v‖ ≤ C * s v ^ q := by
  refine sh_ind (P := fun a => ∃ C, ∀ v, ‖a v‖ ≤ C * s v ^ q) (fun l i _ b => ⟨1, fun v => ?_⟩) (fun i b => ⟨1, fun v => ?_⟩) (fun i b => ⟨1, fun v => ?_⟩) ?_ ?_ h
  · simpa using (pow_le_pow_left₀ (norm_nonneg _) ((hs v).2.2.2 l) i).trans (pow_le_pow_right₀ (hs v).1 b)
  · simpa [hs v, pow_mul] using pow_le_pow_right₀ (hs v).1 b
  · simpa [hs v, pow_mul, pow_add] using pow_le_pow_right₀ (hs v).1 b
  · rintro a b ⟨C, c⟩ ⟨D, d⟩
    exact ⟨C + D, fun v => (norm_add_le _ _).trans (add_mul C D _ ▸ add_le_add (c v) (d v))⟩
  · rintro c - a ⟨C, d⟩
    exact ⟨‖c‖ * C, fun v => by rw [Pi.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (d v) (norm_nonneg _)⟩
theorem natDegree_le_of_norm_le_mul_pow (un : ∀ C, ∃ v, C < s v) {q : ℕ} (q3 : 3 ≤ q) {B B' : K[X]} {C : ℝ} (h : ∀ v, ‖(aeval x B + aeval x B' * y) v‖ ≤ C * s v ^ q) : 2 * B.natDegree ≤ q ∧ 2 * B'.natDegree + 3 ≤ q := by
  have k : ∀ W ≥ q, ∀ a : K, a ≠ 0 → ∀ T N : S → K, (∀ v, ‖T v‖ = s v ^ (W + 1)) → N ∈ shR (⊤ : Subring K) x y γ W 0 → aeval x B + aeval x B' * y = N + a • T → False := fun W e a a0 T N t m z => by
    obtain ⟨D, d⟩ := sh_bd hs m
    obtain ⟨v, c⟩ := un ((|C| + D) / ‖a‖)
    have p := pow_pos (one_pos.trans_le (hs v).1) W
    have := (norm_sub_le _ _).trans (add_le_add ((h v).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (hs v).1 e) (pow_nonneg (zero_le_one.trans (hs v).1) _) (abs_nonneg C))) (d v))
    rw [z, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul, t, pow_succ', ← mul_assoc, ← add_mul, mul_le_mul_iff_left₀ p] at this
    rw [div_lt_iff₀' (norm_pos_iff.2 a0)] at c
    exact not_lt.2 this c
  by_contra n
  have e1 := B.eraseLead_natDegree_le
  have e2 := B'.eraseLead_natDegree_le
  have z : ∀ P : K[X], aeval x P = aeval x P.eraseLead + P.leadingCoeff • x ^ P.natDegree := fun P => by
    conv_lhs => rw [← P.eraseLead_add_C_mul_X_pow, map_add, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def]
  by_cases c : 2 * B'.natDegree + 3 < 2 * B.natDegree
  · refine k (2 * B.natDegree - 1) (by omega) _ (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by omega) : B ≠ 0)) (x ^ B.natDegree) _ (fun v => ?_)
      (aeval_add_aeval_mul_mem_poleFiltration (B := B.eraseLead) (B' := B') (fun _ => trivial) (fun _ => trivial) (by omega) (by omega)) (by rw [z B]; ring)
    rw [Pi.pow_apply, norm_pow, (hs v).2.1, ← pow_mul]; congr 1; omega
  · refine k (2 * B'.natDegree + 2) (by omega) _ (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by omega) : B' ≠ 0)) (x ^ B'.natDegree * y) _ (fun v => by simp [hs v]; ring)
      (aeval_add_aeval_mul_mem_poleFiltration (B := B) (B' := B'.eraseLead) (fun _ => trivial) (fun _ => trivial) (by omega) (by omega)) (by rw [z B', ← smul_mul_assoc]; ring)
end
variable [IsUltrametricDist K]
theorem sh_lt {a b : K} {c : ℝ} (h : ‖a‖ < c) (h' : ‖b‖ < c) : ‖a + b‖ < c := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt h h')
theorem sh_le {a b : K} {c : ℝ} (h : ‖a‖ ≤ c) (h' : ‖b‖ ≤ c) : ‖a + b‖ ≤ c := (IsUltrametricDist.norm_add_le_max a b).trans (max_le h h')
variable (K) in
def shO : Subring K where
  carrier := {a | ‖a‖ ≤ 1}
  mul_mem' a b := (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
  one_mem' := norm_one.le
  add_mem' := sh_le
  zero_mem' := by simp
  neg_mem' a := (norm_neg _).trans_le a
theorem sh_n1 {a : K} (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := le_antisymm (by simpa using sh_le h.le norm_one.le) (not_lt.1 fun k => by simpa using sh_lt k ((norm_neg _).trans_lt h))
variable (K) in
def shU : Submonoid K where
  carrier := {a | ‖a - 1‖ < 1}
  mul_mem' {a b} c d := by
    have := sh_lt (show ‖a * (b - 1)‖ < 1 by rwa [norm_mul, sh_n1 c, one_mul]) c
    rwa [show a * (b - 1) + (a - 1) = a * b - 1 by ring] at this
  one_mem' := by simp
theorem inv_mem_principalUnits {a : K} (h : a ∈ shU K) : a⁻¹ ∈ shU K := by
  have a0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans_eq (sh_n1 h).symm)
  change ‖_‖ < 1
  rwa [show a⁻¹ - 1 = -(a - 1) / a by field_simp; ring, norm_div, norm_neg, sh_n1 h, div_one]
theorem add_mem_principalUnits {a b : K} (h : a ∈ shU K) (k : ‖b‖ < 1) : a + b ∈ shU K := by
  change ‖_‖ < 1
  rw [add_sub_right_comm]; exact sh_lt h k
theorem sh_res : ∃ (k : Type) (_ : CommRing k) (_ : IsDomain k) (φ : shO K →+* k), ∀ z, φ z = 0 ↔ ‖z.1‖ < 1 := by
  let I : Ideal (shO K) := ⟨⟨⟨{a | ‖a.1‖ < 1}, sh_lt⟩, by simp⟩, fun c a h => (norm_mul_le _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right c.2 (norm_nonneg _) h)⟩
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one I).2 fun h => lt_irrefl _ (norm_one.symm.trans_lt h), fun {a b} h => by_contra fun n => by
    rw [not_or] at n
    exact not_le.2 h ((one_le_mul_of_one_le_of_one_le (not_lt.1 n.1) (not_lt.1 n.2)).trans_eq (norm_mul a.1 b.1).symm)⟩
  exact ⟨_, _, inferInstance, Ideal.Quotient.mk I, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
theorem sh_dom {A B : K[X]} {a b c d u t κ : K} {n : ℕ} (o : ∀ j, A.coeff j ∈ shO K ∧ B.coeff j ∈ shO K) (o1 : ∃ j, A.coeff j = 1 ∨ B.coeff j = 1) (ha : a ∈ shU K) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (hu : ‖u‖ < 1) (ht : ‖t‖ < 1)
    (h : ∀ z, A.eval z ^ 2 - B.eval z ^ 2 * (a * z ^ 3 + b * z ^ 2 + c * z + d) = κ * ((z - u) ^ (2 * n) * (1 - t * z))) : (A.eval 1 + B.eval 1) / A.coeff n ∈ shU K := by
  obtain ⟨k, _, _, φ, hφ⟩ := sh_res (K := K)
  obtain ⟨A, rfl⟩ := (lifts_iff_coeff_lifts (f := (shO K).subtype) A).2 fun j => ⟨⟨_, (o j).1⟩, rfl⟩
  obtain ⟨B, rfl⟩ := (lifts_iff_coeff_lifts (f := (shO K).subtype) B).2 fun j => ⟨⟨_, (o j).2⟩, rfl⟩
  lift a to shO K using (sh_n1 ha).le
  lift b to shO K using hb.le
  lift c to shO K using hc.le
  lift d to shO K using hd.le
  lift u to shO K using hu.le
  lift t to shO K using ht.le
  simp only [coe_mapRingHom] at *
  have hκ : κ ∈ shO K := by
    have := (A.eval 1 ^ 2 - B.eval 1 ^ 2 * (a + b + c + d)).2
    have e := h 1
    simp only [eval_one_map, one_pow, mul_one, Subring.subtype_apply] at e
    push_cast at this
    rw [e] at this
    change ‖_‖ ≤ 1 at this
    rwa [norm_mul, sh_n1 (mul_mem (pow_mem (show 1 - u.1 ∈ shU K by simpa [shU] using hu) _) (show 1 - t.1 ∈ shU K by simpa [shU] using ht)), mul_one] at this
  lift κ to shO K using hκ
  have e : A ^ 2 - B ^ 2 * (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) = C κ * ((X - C u) ^ (2 * n) * (1 - C t * X)) :=
    map_injective (shO K).subtype Subtype.val_injective (Polynomial.funext fun z => by simpa using h z)
  have a1 : φ a = 1 := by rw [← sub_eq_zero, ← map_one φ, ← map_sub]; exact (hφ _).2 ha
  replace e := congrArg (Polynomial.map φ) e
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one, map_C, map_X, a1, (hφ _).2 hb, (hφ _).2 hc, (hφ _).2 hd, (hφ _).2 hu, (hφ _).2 ht, C_0, C_1] at e
  obtain ⟨b0, α, e1⟩ := sh_one (φ κ) n (A.map φ) (B.map φ * X) (by linear_combination e)
  rw [mul_eq_zero_iff_right X_ne_zero] at b0
  have e2 : φ (A.coeff n) = α := by simpa using congrArg (coeff · n) e1
  have e3 : ¬ ‖(A.coeff n).1‖ < 1 := fun z => by
    rw [← e2, (hφ _).2 z, C_0, zero_mul] at e1
    obtain ⟨j, z | z⟩ := o1
    · have := (hφ _).1 (by simpa using congrArg (coeff · j) e1 : φ (A.coeff j) = 0)
      rw [coeff_map] at z
      exact this.ne ((congrArg norm z).trans norm_one)
    · have := (hφ _).1 (by simpa using congrArg (coeff · j) b0 : φ (B.coeff j) = 0)
      rw [coeff_map] at z
      exact this.ne ((congrArg norm z).trans norm_one)
  have e4 := (hφ (A.eval 1 + B.eval 1 - A.coeff n)).1 (by rw [map_sub, map_add, ← eval_one_map, ← eval_one_map, b0, e1, e2]; simp)
  have e5 := le_antisymm (A.coeff n).2 (not_lt.1 e3)
  change ‖_‖ < 1
  rw [eval_one_map, eval_one_map, coeff_map, Subring.subtype_apply (A.coeff n), div_sub_one (norm_pos_iff.1 (one_pos.trans_eq e5.symm)), norm_div]
  exact (congrArg _ e5).trans_lt ((div_one _).trans_lt e4)
section
variable {f : Cubic K} {x y : K} (o : LiesOnCubicCurve f x y) (h1 : 1 < ‖x‖) (hb : ‖f.b‖ < ‖x‖) (hc : ‖f.c‖ < ‖x‖) (hd : ‖f.d‖ < ‖x‖)
omit [IsUltrametricDist K] in
include h1 in
theorem norm_div_pow_succ_lt_one {a : K} (h : ‖a‖ < ‖x‖) (i : ℕ) : ‖a / x ^ (i + 1)‖ < 1 := by
  rw [norm_div, norm_pow, div_lt_one (pow_pos (one_pos.trans h1) _)]
  exact h.trans_le (le_self_pow₀ h1.le (by omega))
include o h1 hb hc hd
theorem sq_div_cube_mem_principalUnits : y ^ 2 / x ^ 3 ∈ shU K := by
  have x0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
  convert add_mem_principalUnits (add_mem_principalUnits (add_mem_principalUnits (one_mem _) (norm_div_pow_succ_lt_one h1 hb 0)) (norm_div_pow_succ_lt_one h1 hc 1)) (norm_div_pow_succ_lt_one h1 hd 2) using 1
  simp only [o.2.2, Cubic.toPoly, o.1, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  field_simp
  ring
theorem div_dominant_monomial_mem_principalUnits {A B : K[X]} {u t : K} {κ : Kˣ} {n : ℕ} (hu : ‖u‖ < ‖x‖) (ht : ‖t * x‖ < 1) (h : κ.1 • ((X - C u) ^ (2 * n) * (1 - t • X)) = A ^ 2 - B ^ 2 * f.toPoly) : (A.eval x + B.eval x * y) / (A.coeff n * x ^ n) ∈ shU K := by
  classical
  have x0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
  have k := inv_mem_principalUnits (sq_div_cube_mem_principalUnits o h1 hb hc hd)
  have y0 : y ≠ 0 := by rintro rfl; simpa using sh_n1 k
  have e : ∀ z, κ * ((z - u) ^ (2 * n) * (1 - t * z)) = A.eval z ^ 2 - B.eval z ^ 2 * (z ^ 3 + f.b * z ^ 2 + f.c * z + f.d) := fun z => by simpa [Cubic.toPoly, o.1] using congrArg (eval z) h
  obtain ⟨P, hP⟩ : ∃ P, P = A.comp (C x * X) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C y * B.comp (C x * X) := ⟨_, rfl⟩
  obtain ⟨μ, m1, m2⟩ := exists_max_image (P.coeffs ∪ Q.coeffs) norm (by
    by_contra z
    rw [not_nonempty_iff_eq_empty, union_eq_empty, coeffs_empty_iff, coeffs_empty_iff] at z
    have a := congrArg (eval 1) (z.1.symm.trans hP)
    have b := congrArg (eval 1) (z.2.symm.trans hQ)
    simp [y0] at a b
    have := e x
    rw [← a, b, show (0 : K) ^ 2 - 0 ^ 2 * _ = 0 by ring] at this
    exact mul_ne_zero κ.ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 fun z : x = u => hu.ne (by rw [z]))) (sub_ne_zero.2 fun z : 1 = t * x => ht.ne (by rw [← z, norm_one]))) this)
  have m3 : ∃ j, μ ≠ 0 ∧ (P.coeff j = μ ∨ Q.coeff j = μ) := by
    obtain m | m := mem_union.1 m1 <;> obtain ⟨j, a, rfl⟩ := mem_coeffs_iff.1 m
    exacts [⟨j, mem_support_iff.1 a, .inl rfl⟩, ⟨j, mem_support_iff.1 a, .inr rfl⟩]
  obtain ⟨j, μ0, m3⟩ := m3
  have m4 : ∀ (T : K[X]) i, T.coeffs ⊆ P.coeffs ∪ Q.coeffs → (C μ⁻¹ * T).coeff i ∈ shO K := fun T i s => by
    change ‖_‖ ≤ 1
    rw [coeff_C_mul, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 μ0)]
    by_cases z : T.coeff i = 0
    · simp [z]
    · exact m2 _ (s (coeff_mem_coeffs z))
  have s : ∀ {a : K}, ‖a‖ < 1 → ‖a * (y ^ 2 / x ^ 3)⁻¹‖ < 1 := fun a => by rwa [norm_mul, sh_n1 k, mul_one]
  convert sh_dom (κ := κ * x ^ (2 * n) / μ ^ 2) (n := n) (fun i => ⟨m4 P i subset_union_left, m4 Q i subset_union_right⟩) ⟨j, m3.imp (fun z => by simp [z, μ0]) fun z => by simp [z, μ0]⟩ k
    (s (norm_div_pow_succ_lt_one h1 hb 0)) (s (norm_div_pow_succ_lt_one h1 hc 1)) (s (norm_div_pow_succ_lt_one h1 hd 2)) (norm_div_pow_succ_lt_one h1 hu 0) ht fun z => ?_ using 1
  · simp only [hP, hQ, eval_mul, eval_C, eval_comp, eval_X, coeff_C_mul, comp_C_mul_X_coeff, mul_one, ← mul_add, mul_div_mul_left _ _ (inv_ne_zero μ0), mul_comm y]
  · have := e (x * z)
    rw [show x * z - u = x * (z - u / x ^ (0 + 1)) by field_simp; ring, mul_pow] at this
    simp only [hP, hQ, eval_mul, eval_C, eval_comp, eval_X]
    generalize (z - u / x ^ (0 + 1)) ^ (2 * n) = g at this ⊢
    field_simp
    linear_combination (-x ^ 6) * this
end
section
variable {F : Type} [CommRing F] [Algebra K F] {r : ℕ} {x y : F} {γ : Fin r → F} {E : Subfield K} {π : K} (e : π ∈ E) (h1 : ‖π‖ < 1)
include e h1
theorem sh_ev {a : K} (h : a ∈ E) : ∀ᶠ N : ℕ in atTop, π ^ N * a ∈ E.toSubring ⊓ shO K := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).mul_const a).norm.eventually_le_const (u := 1) (by simp)
  exact this.mono fun N k => ⟨mul_mem (pow_mem e N) h, k⟩
theorem sh_sc (L : shL E.toSubring x y γ) : ∀ᶠ N : ℕ in atTop, shL (E.toSubring ⊓ shO K) ((π ^ N) ^ 2 • x) ((π ^ N) ^ 3 • y) fun l => π ^ N • γ l := by
  have k : ∀ a : Fin 4 → K, (∀ t, a t ∈ E.toSubring) → ∀ d : Fin 4 → ℕ, ∀ᶠ N : ℕ in atTop, ∀ t, (π ^ N) ^ d t * (π ^ N * a t) ∈ E.toSubring ⊓ shO K := fun a m d =>
    eventually_all.2 fun t => (sh_ev e h1 (m t)).mono fun N c => mul_mem (pow_mem (pow_mem (show π ∈ E.toSubring ⊓ shO K from ⟨e, h1.le⟩) N) _) c
  refine (eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun n => ?_).and ((eventually_all.2 fun i => ?_).and ((eventually_all.2 fun i => ?_).and ?_))
  · obtain ⟨a, m, z⟩ := L.1 i j n
    exact (k a m ![0, 0, 1, 0]).mono fun N c => ⟨_, c, by simp only [smul_mul_smul_comm, z, Matrix.cons_val]; module⟩
  · obtain ⟨a, m, z⟩ := L.2.1 i
    exact (k a m ![0, 1, 2, 0]).mono fun N c => ⟨_, c, by simp only [smul_mul_smul_comm, z, Matrix.cons_val]; module⟩
  · obtain ⟨a, m, z⟩ := L.2.2.1 i
    exact (k a m ![0, 1, 2, 3]).mono fun N c => ⟨_, c, by simp only [smul_mul_smul_comm, z, Matrix.cons_val, _root_.smul_pow]; module⟩
  · obtain ⟨a, m, z⟩ := L.2.2.2
    exact (k a m ![1, 3, 5, 0]).mono fun N c => ⟨_, c, by simp only [smul_mul_smul_comm, z, Matrix.cons_val, _root_.smul_pow]; module⟩
theorem eventually_smul_mem_integral_poleFiltration {ω : K} (o : ω ∈ E) (o0 : ω ≠ 0) {q n a} (h : a ∈ shR E.toSubring x y γ q n) : ∀ c ∈ E, ∀ᶠ N : ℕ in atTop, (π ^ N * c) • a ∈ shR (E.toSubring ⊓ shO K) (ω ^ 2 • x) (ω ^ 3 • y) (fun l => ω • γ l) q n := by
  have k : ∀ (i : ℕ) a, ω ^ i • a ∈ shR (E.toSubring ⊓ shO K) (ω ^ 2 • x) (ω ^ 3 • y) (fun l => ω • γ l) q n → ∀ c ∈ E, ∀ᶠ N : ℕ in atTop, (π ^ N * c) • a ∈ shR (E.toSubring ⊓ shO K) (ω ^ 2 • x) (ω ^ 3 • y) (fun l => ω • γ l) q n :=
    fun i a m c z => (sh_ev e h1 (div_mem z (pow_mem o i))).mono fun N t => by
      have := smul_mem_of_mem_subring t m
      rwa [smul_smul, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero i o0)] at this
  refine sh_ind (P := fun a => ∀ c ∈ E, ∀ᶠ N : ℕ in atTop, (π ^ N * c) • a ∈ shR (E.toSubring ⊓ shO K) (ω ^ 2 • x) (ω ^ 3 • y) (fun l => ω • γ l) q n) (fun l i a b => k i _ ?_) (fun i b => k (2 * i) _ ?_) (fun i b => k (2 * i + 3) _ ?_)
    (fun a b s t c z => ((s c z).and (t c z)).mono fun N g => by rw [smul_add]; exact add_mem g.1 g.2) (fun d m a s c z => (s _ (mul_mem z m)).mono fun N g => by rwa [smul_smul, mul_assoc]) h
  · rw [← _root_.smul_pow]; exact sh_g a b
  · rw [pow_mul, ← _root_.smul_pow]; exact sh_x b
  · rw [pow_add, pow_mul, ← smul_mul_smul_comm, ← _root_.smul_pow]; exact sh_y b
end
end ProPGrothendieck.CurveTowers.U.V
