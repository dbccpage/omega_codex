import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.SenOperator.Finiteness


noncomputable section

namespace ProPGrothendieck.G2

section
open Finset AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm ProPGrothendieck.SO.G
open scoped Classical
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_map_sub_le_of_monomial_approximation (f : K →+* K) (iso : ∀ y, ‖f y‖ = ‖y‖) (M : Subfield K) {x : K} (mx : x ∈ M) (x0 : 0 < ‖x‖) (x1 : ‖x‖ < 1) (ap : ∀ y ∈ M, ∃ a ∈ M, f a = a ∧ ∃ i : ℕ, ‖y - a * x ^ i‖ ≤ ‖x‖ * ‖y‖) {y : K} (m : y ∈ M) :
    ‖f y - y‖ ≤ ‖f x - x‖ / ‖x‖ * ‖y‖ := by
  have k : ∀ i : ℕ, ‖f x ^ i - x ^ i‖ ≤ ‖f x - x‖ / ‖x‖ * ‖x‖ ^ i := fun i => by
    induction i with
    | zero => simp; positivity
    | succ i h =>
      rw [show f x ^ (i + 1) - x ^ (i + 1) = (f x ^ i - x ^ i) * f x + x ^ i * (f x - x) by ring]
      refine adm_add_le ?_ (le_of_eq ?_)
      · rw [norm_mul, iso, pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h x0.le
      · rw [norm_mul, norm_pow]; field_simp; ring
  refine norm_le_of_approx_norm_le M (f.toAddMonoidHom - .id K) (c := 1) (t := ‖f x - x‖ / ‖x‖) x0.le x1 (by positivity) (fun y => (adm_sub_le (iso y).le le_rfl).trans_eq (one_mul _).symm) (fun y m => ?_) m
  obtain ⟨a, l, e, i, h⟩ := ap y m
  refine ⟨_, mul_mem l (pow_mem mx i), h, ?_⟩
  show ‖f (a * x ^ i) - a * x ^ i‖ ≤ _
  rw [map_mul, e, map_pow, ← mul_sub, norm_mul, norm_mul, norm_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (k i) (norm_nonneg _)

theorem one_le_norm_one_add_of_norm_lt_one {a : K} (h : ‖a‖ < 1) : 1 ≤ ‖1 + a‖ := not_lt.1 fun o => by simpa using adm_sub_lt o h

theorem cyclic_degree_four_trace_norm_bound (σ : K →+* K) (iso : ∀ y, ‖σ y‖ = ‖y‖) (M : Subfield K) (st : ∀ y ∈ M, σ y ∈ M) {x : K} (mx : x ∈ M) (s4 : σ (σ (σ (σ x))) = x) (x0 : 0 < ‖x‖) (x1 : ‖x‖ < 1)
    (ap : ∀ y ∈ M, ∃ a ∈ M, σ a = a ∧ ∃ i : ℕ, ‖y - a * x ^ i‖ ≤ ‖x‖ * ‖y‖) {W : ℝ} (W0 : 0 ≤ W) (hW : ∀ y ∈ M, ‖y + σ (σ y) + σ (y + σ (σ y))‖ * W ≤ ‖y‖) {v : K} (mv : v ∈ M) (hv : v + σ (σ v) = 1)
    (h : ‖(2 : K)‖ * ‖v‖ ^ 2 < 1) : W ^ 3 ≤ ‖v‖ ^ 5 := by
  have v1 : 1 ≤ ‖v‖ := by simpa [hv] using adm_add_le (le_refl ‖v‖) ((iso _).trans (iso v)).le
  have v2 : ‖v‖ ≤ ‖v‖ ^ 2 := le_self_pow₀ v1 two_ne_zero
  have sm : ∀ a : K, ‖a‖ ≤ ‖v‖ ^ 2 → 1 ≤ ‖1 + 2 * a‖ := fun a o => one_le_norm_one_add_of_norm_lt_one (by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left o (norm_nonneg _)).trans_lt h)
  have e : σ (σ v) = 1 - v := eq_sub_of_add_eq' hv
  have n : _ ≤ ‖σ (σ x) - x‖ / ‖x‖ * ‖v‖ := norm_map_sub_le_of_monomial_approximation (σ.comp σ) (fun y => (iso _).trans (iso y)) M mx x0 x1 (fun y m => let ⟨a, l, e, h⟩ := ap y m; ⟨a, l, (congrArg σ e).trans e, h⟩) mv
  rw [RingHom.comp_apply, e, show 1 - v - v = 1 + 2 * -v by ring] at n
  replace n := (sm _ ((norm_neg v).trans_le v2)).trans n
  have m := norm_map_sub_le_of_monomial_approximation σ iso M mx x0 x1 ap mv
  have a := hW _ (neg_mem (mul_mem (sub_mem (st v mv) mv) mv))
  rw [(show ∀ r, r = -((σ v - v) * v) → r + σ (σ r) + σ (r + σ (σ r)) = 1 + 2 * (v ^ 2 + σ v ^ 2 - v - σ v) from fun r o => by simp only [o, map_add, map_neg, map_mul, map_sub, map_one, e]; ring) _ rfl, norm_neg, norm_mul] at a
  replace a := ((le_mul_of_one_le_left W0 (sm _ (adm_sub_le (adm_sub_le (adm_add_le (norm_pow v 2).le (by rw [norm_pow, iso])) v2) ((iso v).trans_le v2)))).trans a).trans (mul_le_mul_of_nonneg_right m (norm_nonneg _))
  have c : x - σ (σ x) ≠ 0 := fun o => by rw [← sub_eq_zero.1 o] at n; norm_num at n
  have b : x - σ x ≠ 0 := fun o => c (by rw [← sub_eq_zero.1 o, o])
  have i : ∀ y : K, y ≠ 0 → σ y ≠ 0 := fun y => (map_ne_zero σ).2
  have b1 := i _ b
  have b2 := i _ b1
  have b3 := i _ b2
  have c1 := i _ c
  simp only [map_sub, s4] at b1 b2 b3 c1
  have d : ‖σ (σ (σ x)) - x‖ = ‖σ x - x‖ := by rw [← iso, map_sub, s4, norm_sub_rev]
  have w := hW _ (div_mem (neg_mem (pow_mem mx 3)) (mul_mem (mul_mem (sub_mem mx (st x mx)) (sub_mem mx (st _ (st x mx)))) (sub_mem (st _ (st _ (st x mx))) mx)))
  rw [(show ∀ r, r = -x ^ 3 / ((x - σ x) * (x - σ (σ x)) * (σ (σ (σ x)) - x)) → r + σ (σ r) + σ (r + σ (σ r)) = 1 from fun r o => by
    simp only [o, map_add, map_neg, map_mul, map_sub, map_div₀, map_pow, s4]
    rw [← neg_sub x (σ (σ x)), ← neg_sub (σ x) (σ (σ (σ x)))]
    field_simp
    ring) _ rfl, norm_one, one_mul, norm_div, norm_neg, norm_pow, norm_mul, norm_mul, d, norm_sub_rev x, norm_sub_rev x] at w
  have p1 : 0 < ‖σ x - x‖ := norm_sub_rev x _ ▸ norm_pos_iff.2 b
  have p2 : 0 < ‖σ (σ x) - x‖ := norm_sub_rev x _ ▸ norm_pos_iff.2 c
  generalize ‖σ x - x‖ = A, ‖σ (σ x) - x‖ = B, ‖x‖ = C, ‖v‖ = V at *
  calc W ^ 3 = W ^ 2 * W * 1 := by ring
    _ ≤ (A / C * V * V) ^ 2 * (C ^ 3 / (A * B * A)) * (B / C * V) := by gcongr
    _ = V ^ 5 := by field_simp
variable {Γ : Type} [Group Γ] [MulSemiringAction Γ K] (iso : ∀ (g : Γ) (y : K), ‖g • y‖ = ‖y‖) (res : ∀ z : K, ‖z‖ = 1 → ∃ a ∈ sen_F K (⊤ : Subgroup Γ), ‖z - a‖ < 1)

variable (K) in
def HasQuadraticLayerTraceNorms (N₀ : Subgroup Γ) {ι : Type} [Fintype ι] (o : ι → Γ) (be : ι → ℝ) : Prop := (∀ q, 0 ≤ be q) ∧ ∀ N, N₀ ≤ N → (∃ x ∈ sen_F K N, 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ∀ y ∈ sen_F K N, ∃ a ∈ sen_F K (⊤ : Subgroup Γ), ∃ i : ℕ, ‖y - a * x ^ i‖ ≤ ‖x‖ * ‖y‖) ∧
  ∀ C s, N ≤ C → s ∈ C → s ∉ N → (∀ g ∈ C, g ∉ N → s⁻¹ * g ∈ N) → ∀ β, β = ∑ q, (if o q ∈ C ∧ o q ∉ N then be q else 0) → (∃ v ∈ sen_F K N, v + s • v = 1 ∧ ‖v‖ ≤ β.exp) ∧ ∀ u ∈ sen_F K N, ‖u + s • u‖ * β.exp ≤ ‖u‖
include iso res

theorem exists_hasQuadraticLayerTraceNorms_bot [Fintype Γ] (disc : ∀ C : Subgroup Γ, ∃ π, sen_U (sen_F K C) π) (ft : ∀ g : Γ, (∀ y : K, g • y = y) → g = 1) : ∃ be, HasQuadraticLayerTraceNorms K ⊥ (fun g : Γ => g) be := by
  obtain ⟨μ, μ1, h⟩ := sen_x iso res disc ft
  refine ⟨fun g => -(μ g).log, fun g => neg_nonneg.2 (Real.log_nonpos (μ1 g).1 (μ1 g).2), fun N _ => ⟨?_, fun C s le s1 s2 s3 β eβ => ?_⟩⟩
  · obtain ⟨x, -, u, -, -, k⟩ := sen_nu iso res disc N
    refine ⟨x, u.1, u.2.1, u.2.2.1, fun y b => ?_⟩
    rcases eq_or_ne y 0 with rfl | n
    · exact ⟨0, zero_mem _, 0, by simp⟩
    obtain ⟨n, e⟩ := u.2.2.2 y b n
    have i : ((N.index : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
    obtain ⟨a, m, l⟩ := k x u.1 y b (n % N.index).toNat (n / N.index) fun _ => by
      rw [e, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ i), ← zpow_add₀ u.2.1.ne', Int.emod_add_mul_ediv]
    exact ⟨a, m, _, l⟩
  obtain ⟨W, a1, a2, a3⟩ := h C
  obtain ⟨w, b1, b2, b3⟩ := h N
  have e : ∏ g ∈ ({g | g ∈ C} : Finset Γ).erase 1, μ g = (∏ g ∈ ({g | g ∈ N} : Finset Γ).erase 1, μ g) * ∏ g with g ∈ C ∧ g ∉ N, μ g := by
    rw [← prod_union (disjoint_left.2 (by simp +contextual))]
    refine prod_congr (Finset.ext fun g => ?_) fun _ _ => rfl
    have := @le g
    by_cases c : g ∈ N <;> by_cases e : g = 1 <;> simp_all
  rw [e] at a2 a3
  have eB : (∏ g with g ∈ C ∧ g ∉ N, μ g) * β.exp = 1 := by
    rw [eβ, ← sum_filter, Real.exp_sum, ← prod_mul_distrib]
    refine prod_eq_one fun g m => ?_
    have : 0 < μ g := (μ1 g).1.lt_of_ne fun z => by rw [prod_eq_zero m z.symm] at a2; simp at a2
    rw [Real.exp_neg, Real.exp_log this, mul_inv_cancel₀ this.ne']
  generalize ∏ g ∈ ({g | g ∈ N} : Finset Γ).erase 1, μ g = t, ∏ g with g ∈ C ∧ g ∉ N, μ g = B at *
  have tr : ∀ y : K, ∑ g with g ∈ C, g • y = ∑ h with h ∈ N, h • y + s • ∑ h with h ∈ N, h • y := fun y => by
    rw [← sum_filter_add_sum_filter_not _ (· ∈ N), filter_filter, filter_filter, smul_sum]
    congr 1
    · exact sum_congr (filter_congr fun g _ => ⟨And.right, fun m => ⟨le m, m⟩⟩) fun _ _ => rfl
    · exact sum_nbij' (s⁻¹ * ·) (s * ·) (by simpa using s3) (fun g m => by
        have m := (mem_filter.1 m).2
        exact mem_filter.2 ⟨mem_univ _, mul_mem s1 (le m), mt (N.mul_mem_cancel_right m).1 s2⟩) (by simp) (by simp) (by simp [mul_smul])
  refine ⟨⟨_, mem_fixedField_iff_forall_smul_eq.2 fun g m => ?_, tr W ▸ a1, (b3 W).trans_eq (by linear_combination β.exp * a2 - t * ‖W‖ * eB)⟩, fun u m => ?_⟩
  · rw [smul_sum]
    exact sum_nbij' (g * ·) (g⁻¹ * ·) (by simp +contextual [mul_mem m]) (by simp +contextual [mul_mem (inv_mem m)]) (by simp) (by simp) (by simp [mul_smul])
  have := a3 (w * u)
  rw [tr, show ∑ h with h ∈ N, h • (w * u) = u by rw [sum_congr rfl (g := fun h => h • w * u) fun h l => by rw [smul_mul', mem_fixedField_iff_forall_smul_eq.1 m h (mem_filter.1 l).2], ← sum_mul, b1, one_mul], norm_mul] at this
  exact (mul_le_mul_of_nonneg_right this β.exp_pos.le).trans_eq (by linear_combination B * β.exp * ‖u‖ * b2 + ‖u‖ * eB)

theorem exists_hasQuadraticLayerTraceNorms_quotient (N₀ : Subgroup Γ) [N₀.Normal] [Fintype (Γ ⧸ N₀)] (disc : ∀ C, N₀ ≤ C → ∃ π, sen_U (sen_F K C) π) (ft : ∀ g : Γ, (∀ y ∈ sen_F K N₀, g • y = y) → g ∈ N₀) : ∃ be, HasQuadraticLayerTraceNorms K N₀ (fun q : Γ ⧸ N₀ => q.out) be := by
  let : MulSemiringAction (Γ ⧸ N₀) (sen_F K N₀) := inferInstanceAs (MulSemiringAction (Γ ⧸ N₀) (FixedPoints.subring K N₀))
  have mm : ∀ (C : Subgroup (Γ ⧸ N₀)) (y : sen_F K N₀), y ∈ sen_F _ C ↔ y.1 ∈ sen_F K (C.comap (QuotientGroup.mk' _)) := fun C y => by
    rw [mem_fixedField_iff_forall_smul_eq, mem_fixedField_iff_forall_smul_eq, QuotientGroup.forall_mk]
    exact forall₂_congr fun g _ => Subtype.ext_iff
  have kc : ∀ C : Subgroup (Γ ⧸ N₀), N₀ ≤ C.comap (QuotientGroup.mk' _) := fun C g m => Subgroup.mem_comap.2 (((QuotientGroup.eq_one_iff g).2 m).symm ▸ one_mem C :)
  have lo : ∀ (C : Subgroup (Γ ⧸ N₀)), ∀ y ∈ sen_F K (C.comap (QuotientGroup.mk' _)), y ∈ sen_F K N₀ := fun C y m => mem_fixedField_iff_forall_smul_eq.2 fun g o => mem_fixedField_iff_forall_smul_eq.1 m g (kc C o)
  obtain ⟨be, b0, b⟩ := exists_hasQuadraticLayerTraceNorms_bot (K := sen_F K N₀) (Γ := Γ ⧸ N₀) (QuotientGroup.forall_mk.2 fun g y => iso g y.1)
    (fun z o => let ⟨a, m, k⟩ := res z.1 o; ⟨⟨a, sen_fixedField_top_le₂ m⟩, (mm ⊤ _).2 m, k⟩)
    (fun C => let ⟨π, m, k1, k2, k3⟩ := disc _ (kc C); ⟨⟨π, lo C π m⟩, (mm C _).2 m, k1, k2, fun y o n => k3 _ ((mm C y).1 o) fun z => n (Subtype.ext z)⟩)
    (QuotientGroup.forall_mk.2 fun g k => (QuotientGroup.eq_one_iff g).2 (ft g fun y m => congrArg Subtype.val (k ⟨y, m⟩)))
  have up : ∀ N, N₀ ≤ N → ∃ C : Subgroup (Γ ⧸ N₀), C.comap (QuotientGroup.mk' _) = N := fun N l => ⟨_, Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' _).trans_le l)⟩
  refine ⟨be, b0, fun N l => ?_⟩
  obtain ⟨N, rfl⟩ := up N l
  obtain ⟨⟨x, m, x0, x1, k⟩, t⟩ := b N bot_le
  refine ⟨⟨x, (mm _ _).1 m, x0, x1, fun y o => let ⟨a, c, i, d⟩ := k ⟨y, lo N y o⟩ ((mm _ _).2 o); ⟨a, (mm ⊤ a).1 c, i, d⟩⟩, fun C s le s1 s2 s3 β e => ?_⟩
  obtain ⟨C, rfl⟩ := up C (l.trans le)
  obtain ⟨⟨v, v1, v2, v3⟩, u⟩ := t C s (QuotientGroup.forall_mk.2 fun g m => le m) s1 s2 (QuotientGroup.forall_mk.2 s3) β (by simpa using e)
  exact ⟨⟨v, (mm _ _).1 v1, congrArg Subtype.val v2, v3⟩, fun y o => u ⟨y, lo N y o⟩ ((mm _ _).2 o)⟩

omit res in
theorem senThetaOperator_sub_smul_mem_vanishing_atEveryPrime (n2 : ‖(2 : K)‖ = 2⁻¹) {N₀ : Subgroup Γ} {ι : Type} [Fintype ι] {o : ι → Γ} {be : ι → ℝ} (I : HasQuadraticLayerTraceNorms K N₀ o be) (T : ℕ → Subgroup Γ) (s : Γ) (n : ℕ) (t0 : ∀ i, N₀ ≤ T i) (t1 : ∀ i, T (i + 1) ≤ T i)
    (t2 : ∀ i, s ^ 2 ^ i ∈ T i) (t3 : ∀ i < n, s ^ 2 ^ i ∉ T (i + 1)) (t4 : ∀ i < n, ∀ g ∈ T i, g ∉ T (i + 1) → (s ^ 2 ^ i)⁻¹ * g ∈ T (i + 1)) (t5 : ∀ i (j : ℕ), ∀ g ∈ T i, (s ^ j)⁻¹ * g * s ^ j ∈ T i)
    (β : ℕ → ℝ) (e : ∀ i < n, β i = ∑ q, if o q ∈ T i ∧ o q ∉ T (i + 1) then be q else 0) : (∀ i, i + 1 < n → min (3 / 2 * β i) (Real.log 2 / 2) ≤ β (i + 1)) ∧
      ∀ y ∈ sen_F K (T n), ∀ c ∈ sen_F K (⊤ : Subgroup Γ), ‖2 ^ n * c‖ * (n * min (β 0) (Real.log 2 / 2)).exp ≤ ‖s • y - y - c‖ := by
  have J := fun i l => (I.2 _ (t0 (i + 1))).2 _ _ (t1 i) (t2 i) (t3 i l) (t4 i l) _ (e i l)
  have st : ∀ i (j : ℕ), ∀ y ∈ sen_F K (T i), s ^ j • y ∈ sen_F K (T i) := fun i j y m => mem_fixedField_iff_forall_smul_eq.2 fun g l => by
    rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul]; exact mem_fixedField_iff_forall_smul_eq.1 m _ (t5 i j g l)
  have sq : ∀ i (y : K), s ^ 2 ^ i • s ^ 2 ^ i • y = s ^ 2 ^ (i + 1) • y := fun i y => by rw [← mul_smul, ← pow_add, pow_succ, mul_two]
  have dn : ∀ i < n, ∀ y ∈ sen_F K (T (i + 1)), y + s ^ 2 ^ i • y ∈ sen_F K (T i) := fun i l y m => mem_fixedField_iff_forall_smul_eq.2 fun g o => by
    have f := mem_fixedField_iff_forall_smul_eq.1 (add_mem m (st _ (2 ^ i) y m))
    by_cases c : g ∈ T (i + 1)
    · exact f g c
    rw [← mul_inv_cancel_left (s ^ 2 ^ i) g, mul_smul, f _ (t4 i l g o c), smul_add, sq, mem_fixedField_iff_forall_smul_eq.1 m _ (t2 _), add_comm]
  have A : ∀ i, i + 1 < n → min (3 / 2 * β i) (Real.log 2 / 2) ≤ β (i + 1) := fun i l => by
    obtain ⟨x, mx, x0, x1, ap⟩ := (I.2 _ (t0 (i + 2))).1
    obtain ⟨⟨v, v1, v2, v3⟩, u⟩ := J _ l
    refine min_le_iff.2 (or_iff_not_imp_right.2 fun c => ?_)
    have := cyclic_degree_four_trace_norm_bound (MulSemiringAction.toRingHom Γ K (s ^ 2 ^ i)) (iso _) _ (st _ _) mx (by simp only [MulSemiringAction.toRingHom_apply, sq]; exact mem_fixedField_iff_forall_smul_eq.1 mx _ (t2 _)) x0 x1
      (fun y m => let ⟨a, b, h⟩ := ap y m; ⟨a, sen_fixedField_top_le₂ b, mem_fixedField_iff_forall_smul_eq.1 b _ trivial, h⟩) (W := (β i + β (i + 1)).exp) (Real.exp_pos _).le (fun y m => by
        simp only [MulSemiringAction.toRingHom_apply, sq]
        rw [Real.exp_add, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right ((J i (by omega)).2 _ (dn _ l y m)) (Real.exp_pos _).le).trans (u y m)) v1 (by simpa only [MulSemiringAction.toRingHom_apply, sq] using v2) (by
        rw [n2, inv_mul_lt_iff₀ two_pos, mul_one]
        refine (pow_le_pow_left₀ (norm_nonneg _) v3 2).trans_lt ?_
        rw [← Real.exp_nat_mul, ← Real.lt_log_iff_exp_lt two_pos]
        push_cast
        linarith)
    replace this := this.trans (pow_le_pow_left₀ (norm_nonneg _) v3 5)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp] at this
    push_cast at this
    linarith
  refine ⟨A, fun y m c mc => ?_⟩
  generalize eθ : min (β 0) (Real.log 2 / 2) = θ
  have B : ∀ i < n, θ ≤ β i := fun i => by
    induction i with
    | zero => exact fun _ => eθ ▸ min_le_left _ _
    | succ i h =>
      intro l
      have : 0 ≤ β i := e i (by omega) ▸ sum_nonneg fun q _ => ite_nonneg (I.1 q) le_rfl
      exact (le_min (by linarith [h (by omega)]) (eθ ▸ min_le_right _ _)).trans (A i l)
  have C : ∀ i ≤ n, ∀ u ∈ sen_F K (T i), ‖∑ j ∈ range (2 ^ i), s ^ j • u‖ * (i * θ).exp ≤ ‖u‖ := fun i => by
    induction i with
    | zero => simp
    | succ i h =>
      intro l u m
      have := h (by omega) _ (dn i l u m)
      rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, Nat.cast_succ, add_mul, one_mul, Real.exp_add, ← mul_assoc,
        sum_congr rfl (g := fun j => s ^ j • (u + s ^ 2 ^ i • u)) fun j _ => by rw [smul_add, add_comm _ j, pow_add, mul_smul]]
      exact (mul_le_mul this (Real.exp_le_exp.2 (B i l)) (Real.exp_pos _).le (norm_nonneg _)).trans ((J i l).2 u m)
  have := C n le_rfl _ (sub_mem (sub_mem (pow_one s ▸ st n 1 y m) m) (sen_fixedField_top_le₂ mc))
  simp only [smul_sub, ← mul_smul, ← pow_succ, mem_fixedField_iff_forall_smul_eq.1 mc _ trivial] at this
  rwa [sum_sub_distrib, sum_range_sub (fun j => s ^ j • y), mem_fixedField_iff_forall_smul_eq.1 m _ (t2 n), pow_zero, one_smul, sub_self, zero_sub, norm_neg, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this

end

section
open Finset AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm ProPGrothendieck.SO.G
open scoped Classical

theorem zmod_two_add_eq_zero_of_ne_zero : ∀ x y : ZMod 2, ¬ x = 0 → ¬ y = 0 → x + y = 0 := by decide

theorem two_mul_sum_ite_eq_card_mul_of_insert_iff_not {J : Type} [Fintype J] (P : Finset J → Prop) (i : J) (h : ∀ T, i ∉ T → (P (insert i T) ↔ ¬ P T)) (e : ℝ) : 2 * ∑ T, (if P T then e else 0) = Fintype.card (Finset J) * e := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← powerset_univ, ← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase _ _), sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, ← two_mul]
  refine congrArg _ (sum_congr rfl fun T m => ?_)
  rw [h T fun o => notMem_erase _ _ (mem_powerset.1 m o)]
  split_ifs <;> simp
variable {K Γ R : Type} [NormedField K] [IsUltrametricDist K] [Group Γ] [MulSemiringAction Γ K] [CommRing R] [IsDomain R] (G : ℕ → Subgroup Γ)

def IsAlmostAdditiveModTwoPowOnFiltration (ψ : Γ → R) : Prop := ∀ k, ∀ g ∈ G k, 2 ^ k ∣ ψ g ∧ ∀ h ∈ G k, 2 ^ (k + k) ∣ ψ (g * h) - ψ g - ψ h

def HasExactTwoAdicOrderAtLevel (ψ : Γ → R) (k n : ℕ) (g : Γ) : Prop := g ∈ G k ∧ 2 ^ n ∣ ψ g ∧ ¬ 2 ^ (n + 1) ∣ ψ g
variable {G} (iso : ∀ (g : Γ) (y : K), ‖g • y‖ = ‖y‖) (n2 : ‖(2 : K)‖ = 2⁻¹) (two : (2 : R) ≠ 0) (par : ∀ (n : ℕ) (a b : R), 2 ^ n ∣ a → 2 ^ n ∣ b → ¬ 2 ^ (n + 1) ∣ a → ¬ 2 ^ (n + 1) ∣ b → 2 ^ (n + 1) ∣ a + b) (an : Antitone G)
include iso n2 two par an

theorem quadratic_layer_trace_norm_growth {N k : ℕ} {ι : Type} [Fintype ι] {o : ι → Γ} {be : ι → ℝ} (I : HasQuadraticLayerTraceNorms K (G N) o be) (l : k + k ≤ N) (k7 : 7 ≤ k) {ψ : Γ → R} (A : IsAlmostAdditiveModTwoPowOnFiltration G ψ) {s : Γ} (m : HasExactTwoAdicOrderAtLevel G ψ k k s) (β : ℕ → ℝ)
    (e : ∀ n, β n = ∑ q, if HasExactTwoAdicOrderAtLevel G ψ k n (o q) then be q else 0) : (∃ v ∈ sen_F K (G (k + 1)), v + s • v = 1 ∧ ‖v‖ ≤ (β k).exp) ∧ min (3 / 2 * β k) (Real.log 2 / 2) ≤ β (k + 1) ∧
      ∃ T : Subgroup Γ, (∀ g ∈ T, g ∈ G k ∧ 2 ^ (k + 7) ∣ ψ g) ∧ ∀ y ∈ sen_F K T, ∀ c ∈ sen_F K (⊤ : Subgroup Γ), ‖2 ^ 7 * c‖ * ((7 : ℕ) * min (β k) (Real.log 2 / 2)).exp ≤ ‖s • y - y - c‖ := by
  have w : ∀ i, (2 : R) ^ (k + min i k) ∣ 2 ^ (k + k) := fun i => pow_dvd_pow _ (by omega)
  have a := fun g m => (A k g m).2
  have a1 : 2 ^ (k + k) ∣ ψ 1 := by simpa using a 1 (one_mem _) 1 (one_mem _)
  have ai : ∀ g ∈ G k, 2 ^ (k + k) ∣ ψ g⁻¹ + ψ g := fun g m => by convert a1.sub (a _ (inv_mem m) g m) using 1; rw [inv_mul_cancel]; ring
  have ap : ∀ j : ℕ, 2 ^ (k + k) ∣ ψ (s ^ j) - j * ψ s := fun j => by
    induction j with
    | zero => simpa using a1
    | succ j h => convert h.add (a _ (pow_mem m.1 j) s m.1) using 1; rw [pow_succ]; push_cast; ring
  let T : ℕ → Subgroup Γ := fun i =>
    { carrier := {g | g ∈ G k ∧ 2 ^ (k + min i k) ∣ ψ g}
      one_mem' := ⟨one_mem _, (w i).trans a1⟩
      mul_mem' := fun {g h} u v => ⟨mul_mem u.1 v.1, by convert (((w i).trans (a g u.1 h v.1)).add u.2).add v.2 using 1; ring⟩
      inv_mem' := fun {g} u => ⟨inv_mem u.1, (dvd_add_left u.2).1 ((w i).trans (ai g u.1))⟩ }
  have mT : ∀ i ≤ 7, ∀ g, g ∈ T i ↔ g ∈ G k ∧ 2 ^ (k + i) ∣ ψ g := fun i u g => by
    show _ ∧ 2 ^ (k + min i k) ∣ _ ↔ _
    rw [min_eq_left (u.trans k7)]
  have t0 : ∀ i, G N ≤ T i := fun i g u => ⟨an (by omega) u, (pow_dvd_pow _ (by omega)).trans (A N g u).1⟩
  have t1 : ∀ i, T (i + 1) ≤ T i := fun i g u => ⟨u.1, (pow_dvd_pow _ (by omega)).trans u.2⟩
  have t2 : ∀ i, s ^ 2 ^ i ∈ T i := fun i => ⟨pow_mem m.1 _, (dvd_sub_left (by
    rw [add_comm, pow_add, Nat.cast_pow, Nat.cast_ofNat]; exact mul_dvd_mul (pow_dvd_pow _ (min_le_left _ _)) m.2.1)).1 ((w i).trans (ap _))⟩
  have t3 : ∀ i < 7, s ^ 2 ^ i ∉ T (i + 1) := fun i u v => m.2.2 (by
    have := (dvd_sub_right v.2).1 ((w _).trans (ap _))
    rwa [min_eq_left (by omega), show k + (i + 1) = i + (k + 1) by ring, pow_add, Nat.cast_pow, Nat.cast_ofNat, mul_dvd_mul_iff_left (pow_ne_zero _ two)] at this)
  have t4 : ∀ i < 7, ∀ g ∈ T i, g ∉ T (i + 1) → (s ^ 2 ^ i)⁻¹ * g ∈ T (i + 1) := fun i u g v n => by
    have x := (mT i u.le _).1 (inv_mem (t2 i))
    rw [mT i u.le] at v
    refine (mT _ u _).2 ⟨mul_mem x.1 v.1, ?_⟩
    convert ((pow_dvd_pow _ (show k + i + 1 ≤ k + k by omega)).trans (a _ x.1 g v.1)).add (par _ _ _ x.2 v.2 (fun z => t3 i u (inv_mem_iff.1 ((mT _ u _).2 ⟨x.1, z⟩))) fun z => n ((mT _ u _).2 ⟨v.1, z⟩)) using 1
    ring
  have eb : ∀ i < 7, β (k + i) = ∑ q, if o q ∈ T i ∧ o q ∉ T (i + 1) then be q else 0 := fun i u => (e _).trans (sum_congr rfl fun q _ => if_congr (by
    rw [mT i u.le, mT _ u, HasExactTwoAdicOrderAtLevel, add_assoc]; tauto) rfl rfl)
  obtain ⟨c1, c2⟩ := senThetaOperator_sub_smul_mem_vanishing_atEveryPrime iso n2 I T s 7 t0 t1 t2 t3 t4 (fun i j g u => by
    have x := pow_mem m.1 j
    refine ⟨mul_mem (mul_mem (inv_mem x) u.1) x, ?_⟩
    convert ((w i).trans (((a _ (mul_mem (inv_mem x) u.1) _ x).add (a _ (inv_mem x) g u.1)).add (ai _ x))).add u.2 using 1
    ring) (fun i => β (k + i)) eb
  obtain ⟨⟨v, v1, v2, v3⟩, -⟩ := (I.2 _ (t0 1)).2 _ _ (t1 0) (t2 0) (t3 0 (by omega)) (t4 0 (by omega)) _ (eb 0 (by omega))
  exact ⟨⟨v, mem_fixedField_iff_forall_smul_eq.2 fun g u => mem_fixedField_iff_forall_smul_eq.1 v1 g ((mT 1 (by omega) g).2 ⟨an k.le_succ u, (A _ g u).1⟩), by simpa using v2, v3⟩, c1 0 (by omega), T 7, fun g => (mT 7 le_rfl g).1, c2⟩

theorem filtration_le_succ_of_coboundary_approximation (res : ∀ z : K, ‖z‖ = 1 → ∃ a ∈ sen_F K (⊤ : Subgroup Γ), ‖z - a‖ < 1) {J : Type} [Fintype J] (L : J → Γ → R) (A : ∀ i, IsAlmostAdditiveModTwoPowOnFiltration G (L i)) (hG : ∀ k g, (∀ i, 2 ^ k ∣ L i g) → g ∈ G k)
    (nm : ∀ k, (G k).Normal) (fi : ∀ k, Finite (Γ ⧸ G k)) (disc : ∀ k C, G k ≤ C → ∃ π, sen_U (sen_F K C) π) (ft : ∀ k (g : Γ), (∀ y ∈ sen_F K (G k), g • y = y) → g ∈ G k)
    (E : ∀ (S : Finset J) k s (T : Subgroup Γ), HasExactTwoAdicOrderAtLevel G (fun g => ∑ i ∈ S, L i g) k k s → (∀ g ∈ T, g ∈ G k ∧ 2 ^ (k + 7) ∣ ∑ i ∈ S, L i g) → ∃ y ∈ sen_F K T, ∃ c ∈ sen_F K (⊤ : Subgroup Γ), ‖2 ^ 7 * c‖ = 1 ∧ ‖s • y - y - c‖ ≤ 2 ^ 2)
    (k₀ : ℕ) (k7 : 7 ≤ k₀) : G k₀ ≤ G (k₀ + 1) := by
  intro s₀ m₀
  by_contra n₀
  obtain ⟨π, -, π0, π1, π2⟩ := disc (k₀ + 1) _ le_rfl
  obtain ⟨ε, eε⟩ : ∃ ε, ε = -Real.log ‖π‖ := ⟨_, rfl⟩
  have ε0 : 0 < ε := eε ▸ neg_pos.2 (Real.log_neg π0 π1)
  obtain ⟨D, eD⟩ : ∃ D : ℝ, D = Fintype.card (Finset J) := ⟨_, rfl⟩
  have D0 : 0 < D := eD ▸ Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨M, hM⟩ := exists_nat_ge (D * Real.log 2 / ε)
  have := nm (k₀ + M + (k₀ + M))
  have := Fintype.ofFinite (Γ ⧸ G (k₀ + M + (k₀ + M)))
  obtain ⟨be, I⟩ := exists_hasQuadraticLayerTraceNorms_quotient iso res _ (disc (k₀ + M + (k₀ + M))) (ft _)
  generalize (fun q : Γ ⧸ G (k₀ + M + (k₀ + M)) => q.out) = o at I
  obtain ⟨ψ, eψ⟩ : ∃ ψ : Finset J → Γ → R, ∀ S, ψ S = fun g => ∑ i ∈ S, L i g := ⟨_, fun _ => rfl⟩
  have A1 : ∀ S, IsAlmostAdditiveModTwoPowOnFiltration G (ψ S) := fun S k g m => eψ S ▸ ⟨dvd_sum fun i _ => (A i k g m).1, fun h u => by simp only [← sum_sub_distrib]; exact dvd_sum fun i _ => (A i k g m).2 h u⟩
  have d2 : ∀ S k, ∀ g ∈ G k, 2 ^ (k + 1) ∣ 2 * ψ S g := fun S k g m => pow_succ' (2 : R) k ▸ mul_dvd_mul_left 2 (A1 S k g m).1
  have A2 : ∀ S T, IsAlmostAdditiveModTwoPowOnFiltration G fun g => ψ S g + 2 * ψ T g := fun S T k g m => ⟨(A1 S k g m).1.add ((A1 T k g m).1.mul_left _), fun h u => by
    convert ((A1 S k g m).2 h u).add (((A1 T k g m).2 h u).mul_left 2) using 1; ring⟩
  have ins : ∀ i T g, i ∉ T → ψ (insert i T) g = L i g + ψ T g := fun i T g n => by simp only [eψ, sum_insert n]
  have tg : ∀ (n : ℕ) (a b : R), 2 ^ n ∣ a → 2 ^ n ∣ b → ¬ 2 ^ (n + 1) ∣ a → (¬ 2 ^ (n + 1) ∣ a + b ↔ 2 ^ (n + 1) ∣ b) := fun n a b u v w => ⟨fun x => by_contra fun y => x (par n a b u v w y), fun x y => w ((dvd_add_left x).1 y)⟩
  obtain ⟨F, eF⟩ : ∃ F : (Γ → R) → ℕ → ℕ → ℝ, ∀ φ k n, F φ k n = ∑ q, if HasExactTwoAdicOrderAtLevel G φ k n (o q) then be q else 0 := ⟨_, fun _ _ _ => rfl⟩
  have l2 := Real.log_pos one_lt_two
  have ex : ∀ S k, 0 < F (ψ S) k k → ∃ s, HasExactTwoAdicOrderAtLevel G (ψ S) k k s := fun S k u => by_contra fun n => u.ne' (eF _ _ _ ▸ sum_eq_zero fun q _ => if_neg fun x => n ⟨_, x⟩)
  have up : ∀ S k, 7 ≤ k → k ≤ k₀ + M → F (ψ S) k k ≤ 2 / 7 * Real.log 2 := fun S k u v => not_lt.1 fun n => by
    obtain ⟨s, m⟩ := ex S k (by linarith)
    obtain ⟨-, -, T, a, b⟩ := quadratic_layer_trace_norm_growth iso n2 two par an I (by omega) u (A1 S) m _ (eF _ k)
    obtain ⟨y, y1, c, c1, c2, c3⟩ := E S k s T (eψ S ▸ m) (by simpa only [eψ] using a)
    have := (b y y1 c c1).trans c3
    rw [c2, one_mul, ← Real.le_log_iff_exp_le (by positivity), Real.log_pow] at this
    push_cast at this
    linarith [lt_min n (show 2 / 7 * Real.log 2 < Real.log 2 / 2 by linarith)]
  have gr : ∀ j ≤ M, ∃ S, ε * (D + j) ≤ D * F (ψ S) (k₀ + j) (k₀ + j) := fun j => by
    induction j with
    | zero =>
      intro _
      obtain ⟨i, n⟩ := not_forall.1 (mt (hG _ _) n₀)
      obtain ⟨⟨v, v1, v2, v3⟩, -⟩ := quadratic_layer_trace_norm_growth iso n2 two par an I (by omega) k7 (A1 {i}) (s := s₀) ⟨m₀, (A1 _ _ _ m₀).1, by simpa [eψ] using n⟩ _ (eF _ k₀)
      have g : 1 < ‖v‖ := not_le.1 fun g => by
        obtain ⟨a, l, k⟩ : ∃ a ∈ sen_F K (⊤ : Subgroup Γ), ‖v - a‖ < 1 := g.eq_or_lt.elim (res v) fun o => ⟨0, zero_mem _, by simpa⟩
        have := adm_add_lt (adm_sub_lt ((iso s₀ _).trans_lt k) k) (show ‖2 * v‖ < 1 by rw [norm_mul, n2]; linarith)
        rw [smul_sub, mem_fixedField_iff_forall_smul_eq.1 l _ trivial, show s₀ • v - a - (v - a) + 2 * v = 1 by linear_combination v2, norm_one] at this
        exact this.false
      obtain ⟨n, e⟩ := π2 v v1 (norm_pos_iff.1 (by linarith))
      have := (zpow_le_zpow_right_of_le_one₀ π0 π1.le (show n ≤ -1 from Int.le_sub_one_of_lt ((one_lt_zpow_iff_right_of_lt_one₀ π0 π1).1 (e ▸ g)))).trans (e ▸ v3)
      rw [zpow_neg_one, ← Real.log_le_iff_le_exp (by positivity), Real.log_inv, ← eε] at this
      exact ⟨{i}, by simpa [mul_comm ε, D0] using this⟩
    | succ j ih =>
      intro l
      obtain ⟨S₀, h₀⟩ := ih (by omega)
      rw [← add_assoc]
      have u : 7 ≤ k₀ + j := by omega
      have v : k₀ + j ≤ k₀ + M := by omega
      generalize k₀ + j = k at *
      obtain ⟨S, mx⟩ := Finite.exists_max fun S => F (ψ S) k k
      replace h₀ := h₀.trans (mul_le_mul_of_nonneg_left (mx S₀) D0.le)
      have b0 : ε ≤ F (ψ S) k k := le_of_mul_le_mul_left (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) D0
      obtain ⟨s, m⟩ := ex S k (by linarith)
      obtain ⟨B, eB⟩ : ∃ B, B = ∑ q, if o q ∈ G k ∧ o q ∉ G (k + 1) then be q else 0 := ⟨_, rfl⟩
      have c1 : 2 * ∑ T, F (ψ T) k k = D * B := by
        simp only [eF, eB]
        rw [sum_comm, mul_sum, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        by_cases x : o q ∈ G k ∧ o q ∉ G (k + 1)
        · obtain ⟨i, n⟩ := not_forall.1 (mt (hG _ _) x.2)
          rw [if_pos x, eD]
          exact two_mul_sum_ite_eq_card_mul_of_insert_iff_not _ i (fun T t => by simp only [HasExactTwoAdicOrderAtLevel, x.1, (A1 _ k _ x.1).1, true_and, not_not]; rw [ins i T _ t]; exact tg _ _ _ (A i k _ x.1).1 (A1 T k _ x.1).1 n) _
        · rw [if_neg x, sum_eq_zero fun T _ => if_neg fun y => x ⟨y.1, fun z => y.2.2 (A1 T _ _ z).1⟩]; simp
      have c2 : 2 * ∑ T, F (fun g => ψ S g + 2 * ψ T g) k (k + 1) = D * (2 * F (ψ S) (k + 1) (k + 1) + B - F (ψ S) k k) := by
        simp only [eF, eB]
        rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        by_cases x : o q ∈ G k
        swap
        · simp [HasExactTwoAdicOrderAtLevel, x, mt (@an _ _ k.le_succ _) x]
        by_cases y : o q ∈ G (k + 1)
        · simp only [HasExactTwoAdicOrderAtLevel, x, y, (A1 S _ _ y).1, dvd_add_left (d2 _ _ _ x), dvd_add_left (d2 _ _ _ y), true_and, not_true, and_false, if_false, sum_const, card_univ, nsmul_eq_mul, eD]
          ring
        by_cases z : 2 ^ (k + 1) ∣ ψ S (o q)
        swap
        · simp [HasExactTwoAdicOrderAtLevel, x, y, z, (A1 S _ _ x).1, dvd_add_left (d2 _ _ _ x)]
        obtain ⟨i, n⟩ := not_forall.1 (mt (hG _ _) y)
        rw [two_mul_sum_ite_eq_card_mul_of_insert_iff_not _ i (fun T t => by
          simp only [HasExactTwoAdicOrderAtLevel, x, z, dvd_add_left (d2 _ _ _ x), true_and, not_not]
          rw [ins i T _ t, mul_add, add_left_comm]
          exact tg _ _ _ (pow_succ' (2 : R) k ▸ mul_dvd_mul_left 2 (A i k _ x).1) (z.add (d2 _ _ _ x)) (by rwa [pow_succ', mul_dvd_mul_iff_left two]))]
        simp [HasExactTwoAdicOrderAtLevel, x, y, z, eD]
      have c3 : ∑ T, F (ψ T) k k ≤ (D - 1) * F (ψ S) k k := by
        rw [← add_sum_erase _ _ (mem_univ ∅), show F (ψ ∅) k k = 0 by simp [eF, eψ, HasExactTwoAdicOrderAtLevel], zero_add]
        refine (sum_le_card_nsmul _ _ _ fun T _ => mx T).trans_eq ?_
        rw [nsmul_eq_mul, cast_card_erase_of_mem (mem_univ _), card_univ, eD]
      have c4 : D * (3 / 2 * F (ψ S) k k) ≤ ∑ T, F (fun g => ψ S g + 2 * ψ T g) k (k + 1) := by
        rw [eD, ← nsmul_eq_mul, ← card_univ]
        refine card_nsmul_le_sum _ _ _ fun T _ => ?_
        have w : ∀ g, HasExactTwoAdicOrderAtLevel G (fun g => ψ S g + 2 * ψ T g) k k g ↔ HasExactTwoAdicOrderAtLevel G (ψ S) k k g := fun g => and_congr_right fun x => by rw [dvd_add_left (d2 _ _ _ x), dvd_add_left ((A1 T k _ x).1.mul_left 2)]
        have := (quadratic_layer_trace_norm_growth iso n2 two par an I (by omega) u (A2 S T) ((w s).2 m) _ (eF _ k)).2.1
        rwa [show F _ k k = F (ψ S) k k by simp only [eF, w], min_eq_left (by linarith [up S k u v])] at this
      exact ⟨S, by push_cast; linarith⟩
  obtain ⟨S, h⟩ := gr M le_rfl
  have := mul_le_mul_of_nonneg_left (up S _ (by omega) le_rfl) D0.le
  rw [div_le_iff₀ ε0] at hM
  nlinarith [mul_pos D0 l2, mul_pos D0 ε0]

end

section
open Finset Polynomial AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma ProPGrothendieck.SO.G
open scoped Classical
variable {K Γ : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K] [Group Γ] [MulSemiringAction Γ K] {p : ℕ}

theorem ax_lemma_exists_fixed_approximation (hp : p.Prime) (np : ‖(p : K)‖ = (p : ℝ)⁻¹) (iso : ∀ (g : Γ) (y : K), ‖g • y‖ = ‖y‖) (n : ℕ) : ∀ (x : K) (O : Finset K), #O = n → (∀ v, v ∈ O ↔ ∃ g : Γ, g • x = v) → ∀ ε : ℝ, (∀ g : Γ, ‖g • x - x‖ ≤ ε) →
    ∃ y, (∀ g : Γ, g • y = y) ∧ ‖x - y‖ ≤ (p : ℝ) ^ (axExponent p n) * ε := by
  induction n using Nat.strong_induction_on with | _ n ih
  rintro x O rfl hO ε h
  have e0 : 0 ≤ ε := by simpa using h 1
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have p0 : (0 : ℝ) < p := by linarith
  by_cases n1 : #O ≤ 1
  · exact ⟨x, fun g => card_le_one.1 n1 _ ((hO _).2 ⟨g, rfl⟩) _ ((hO _).2 ⟨1, one_smul _ _⟩), by simp; positivity⟩
  obtain ⟨q, q1, qn, hc⟩ := exists_norm_choose_eq_one_or_prime_pow (F := K) hp np (not_le.1 n1)
  obtain ⟨z, m, c, b⟩ := exists_hasseDeriv_root_near O x qn e0 fun v m => by obtain ⟨g, rfl⟩ := (hO v).1 m; exact h g
  have st : ∀ g : Γ, g • z ∈ (hasseDeriv q (∏ v ∈ O, (X - C v))).roots := fun g => by
    have e : O.image (g • ·) = O := eq_of_subset_of_card_le (image_subset_iff.2 fun v m => by obtain ⟨t, rfl⟩ := (hO v).1 m; exact (hO _).2 ⟨g * t, mul_smul ..⟩) (card_image_of_injective _ (MulAction.injective g)).ge
    have f : g • ∏ v ∈ O, (X - C v) = ∏ v ∈ O, (X - C v) := by
      conv_rhs => rw [← e, prod_image (MulAction.injective g).injOn]
      simp [smul_prod', smul_sub, smul_C]
    have f' : g • hasseDeriv q (∏ v ∈ O, (X - C v)) = hasseDeriv q (∏ v ∈ O, (X - C v)) := by
      conv_rhs => rw [← f]
      ext i
      rw [coeff_smul, hasseDeriv_coeff, hasseDeriv_coeff, coeff_smul, smul_mul', show g • ((i + q).choose q : K) = _ from map_natCast (MulSemiringAction.toRingHom Γ K g) _]
    rw [mem_roots'] at m ⊢
    exact ⟨m.1, by rw [IsRoot, ← f', smul_eval_smul, m.2, smul_zero]⟩
  let O' := (hasseDeriv q (∏ v ∈ O, (X - C v))).roots.toFinset.filter fun v => ∃ g : Γ, g • z = v
  have d : #O' ≤ #O - q := (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans c.le)
  obtain ⟨y, hy, k⟩ := ih _ (by omega) z O' rfl (fun v => ⟨fun m => (mem_filter.1 m).2, fun ⟨g, e⟩ => mem_filter.2 ⟨Multiset.mem_toFinset.2 (e ▸ st g), g, e⟩⟩) (max ‖x - z‖ ε) fun g => by
    rw [show g • z - z = g • x - x + (x - z) - g • (x - z) by rw [smul_sub]; ring]
    exact adm_sub_le (adm_add_le (le_max_of_le_right (h g)) (le_max_left _ _)) ((iso _ _).trans_le (le_max_left _ _))
  refine ⟨y, hy, le_trans (b := (p : ℝ) ^ (axExponent p #O') * max ‖x - z‖ ε) ?_ ?_⟩
  · rw [← sub_add_sub_cancel x z y]
    exact adm_add_le ((le_max_left _ _).trans (le_mul_of_one_le_left (le_max_of_le_right e0) (Real.one_le_rpow p1 (axExponent_nonneg hp.one_lt _)))) k
  have d0 : #O - q ≠ 0 := by omega
  rcases hc with hc | ⟨k, hn, hq, hc⟩
  · rw [hc, one_mul, pow_le_pow_iff_left₀ (norm_nonneg _) e0 d0] at b
    rw [max_eq_right b]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le p1 (axExponent_mono hp.one_lt (by omega))) e0
  rw [hc, inv_mul_le_iff₀ p0, ← Real.rpow_inv_natCast_pow p0.le d0, ← mul_pow, pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) d0] at b
  refine (mul_le_mul_of_nonneg_left (max_le b (le_mul_of_one_le_left e0 (Real.one_le_rpow p1 (by positivity)))) (by positivity)).trans ?_
  rw [← mul_assoc, ← Real.rpow_add p0]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le p1 ?_) e0
  rw [hq, hn] at d ⊢
  rw [add_comm, ← one_div]
  exact axExponent_step hp.two_le k _ d

end

section
open Finset Filter Topology AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SO.G
open scoped Classical

theorem norm_map_sub_sub_sum_matrix_entries_div_le_one {ι C : Type} [Fintype ι] [DecidableEq ι] [NormedField C] [IsUltrametricDist C] (σ : C →+* C) (iso : ∀ y, ‖σ y‖ = ‖y‖) {P : GL ι C} {R M : Matrix ι ι C} (h : M * P.1.map σ = P) (k : R.map σ = R) {p n : ℕ} {r : ℝ}
    (r0 : 0 < r) (np : ‖(p : C)‖ = r) (a : ∀ i j, ‖(R * P⁻¹.1 - 1) i j‖ ≤ r ^ 7) (b : ∀ i j, ‖(M - 1) i j‖ ≤ r ^ n) (l : Finset (ι × ι)) {z : C} (hz : ‖(∑ i ∈ l, (R * P⁻¹.1) i.1 i.2) / p ^ (n + 7) - z‖ ≤ 1) :
    ‖σ z - z - (∑ i ∈ l, (M - 1) i.1 i.2) / p ^ (n + 7)‖ ≤ 1 := by
  have e : (R * P⁻¹.1).map σ = R * P⁻¹.1 * M := by
    have : (P⁻¹.1).map σ = P⁻¹.1 * M := by rw [eq_comm, Units.inv_mul_eq_iff_eq_mul, ← h, mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ σ.map_zero σ.map_one, mul_one]
    rw [Matrix.map_mul, this, mul_assoc, k]
  generalize R * P⁻¹.1 = Y at *
  have f : ∀ i j, ‖σ (Y i j) - Y i j - (M - 1) i j‖ ≤ r ^ 7 * r ^ n := fun i j => by
    have := norm_mul_apply_le_of_ultrametric (by positivity) (by positivity) a b i j
    rwa [sub_mul, mul_sub, ← e, mul_one, one_mul] at this
  have g : ‖(∑ i ∈ l, (σ (Y i.1 i.2) - Y i.1 i.2 - (M - 1) i.1 i.2)) / p ^ (n + 7)‖ ≤ 1 := by
    rw [norm_div, norm_pow, np, div_le_iff₀ (by positivity)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => (f _ _).trans_eq (by ring)
  convert adm_sub_le (adm_add_le g hz) ((iso _).trans_le hz) using 2
  simp only [map_sub, map_div₀, map_sum, map_natCast, map_pow, sum_sub_distrib]
  ring
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (padicInertiaSubgroup p)} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p])

theorem exists_open_subgroup_matrix_entries_approx_coboundary (P : GL ι ℂ_[p]) (o : IsOpen (H : Set (padicInertiaSubgroup p))) (c : Continuous ρ) (h : ∀ᶠ s : H in 𝓝 1, SurfaceGroupOuterActions.bc (ρ s) * P.1.map (s.1 • ·) = P) : ∃ G : Subgroup H, IsOpen (G : Set H) ∧ (∀ s ∈ G, ∀ i j, ‖ρ s i j‖ ≤ 1) ∧ ∀ (l : Finset (ι × ι)) k, ∃ z : PadicAlgCl p, ∀ s ∈ G,
    (∀ i j, ‖(ρ s - 1) i j‖ ≤ (p : ℝ)⁻¹ ^ k) → ‖s • z - z - algebraMap ℚ_[p] _ ((∑ i ∈ l, (ρ s - 1) i.1 i.2) / p ^ (k + 7))‖ ≤ 1 := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen o).isCompact
  have dn : DenseRange (algebraMap (PadicAlgCl p) ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  obtain ⟨R, hR⟩ := sen_R dn P (pow_pos p0 7)
  have e1 : ∀ᶠ s : H in 𝓝 1, ∀ i j, s • R i j = R i j := eventually_all.2 fun i => eventually_all.2 fun j => by
    have := ((continuous_subtype_val.comp continuous_subtype_val).tendsto (1 : H)).eventually (padicAbsGalois_eventually_apply_eq (R i j) 1)
    exact this
  have e2 : ∀ᶠ s : H in 𝓝 1, ∀ i j, ‖(ρ s - 1) i j‖ < 1 := eventually_all.2 fun i => eventually_all.2 fun j => (show Continuous fun s => ‖(ρ s - 1) i j‖ by fun_prop).continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨U, u1, u2, u3⟩ := mem_nhds_iff.1 ((e1.and e2).and h)
  obtain ⟨G, hG⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one u2 u3
  refine ⟨G.toSubgroup, G.isOpen, fun s m i j => ?_, fun l k => ?_⟩
  · have := adm_add_le ((u1 (hG m)).1.2 i j).le (show ‖(1 : Matrix ι ι ℚ_[p]) i j‖ ≤ 1 by rw [Matrix.one_apply]; split_ifs <;> simp)
    simpa using this
  obtain ⟨z, hz⟩ := dn.exists_dist_lt ((∑ i ∈ l, (R.map (algebraMap _ ℂ_[p]) * P⁻¹.1) i.1 i.2) / p ^ (k + 7)) one_pos
  refine ⟨z, fun s m b => ?_⟩
  obtain ⟨⟨a1, -⟩, a3⟩ := u1 (hG m)
  have e : ∀ i j, (SurfaceGroupOuterActions.bc (ρ s) - 1) i j = algebraMap ℚ_[p] ℂ_[p] ((ρ s - 1) i j) := fun i j => by by_cases q : i = j <;> simp [Matrix.one_apply, q]
  rw [dist_eq_norm] at hz
  have mc : ∀ a : PadicAlgCl p, galoisExtendCompletion s.1.1 (algebraMap _ ℂ_[p] a) = algebraMap _ ℂ_[p] (s • a) := galoisExtendCompletion_coe _
  have := norm_map_sub_sub_sum_matrix_entries_div_le_one (galoisExtendCompletion s.1.1) (galoisExtendCompletion_norm _) (P := P) (R := R.map (algebraMap _ ℂ_[p])) (M := SurfaceGroupOuterActions.bc (ρ s)) a3 (Matrix.ext fun i j => by rw [Matrix.map_apply, Matrix.map_apply, mc, a1]) p0 padicComplex_norm_prime₄ (fun i j => (hR i j).le)
    (fun i j => by rw [e, padicComplex_norm_algebraMap]; exact b i j) l hz.le
  rw [← adm_j_norm, map_sub, map_sub, ← IsScalarTower.algebraMap_apply]
  simp only [e, mc] at this
  simp only [map_div₀, map_sum, map_natCast, map_pow]
  exact this

theorem ax_lemma_exists_fixed_norm_sub_le_prime_sq {G : Subgroup H} (C : Subgroup G) (z : PadicAlgCl p) (h : ∀ g ∈ C, ‖g • z - z‖ ≤ 1) : ∃ y : PadicAlgCl p, (∀ g ∈ C, g • y = y) ∧ ‖z - y‖ ≤ p ^ 2 := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have i : IsIntegral ℚ_[p] z := Algebra.IsIntegral.isIntegral z
  obtain ⟨y, a, b⟩ := ax_lemma_exists_fixed_approximation (Γ := C) hp.out adm_norm_p (fun g => isom_bar _) _ z (((minpoly ℚ_[p] z).aroots (PadicAlgCl p)).toFinset.filter fun v => ∃ g : C, g • z = v) rfl
    (fun v => ⟨fun m => (mem_filter.1 m).2, fun ⟨g, e⟩ => mem_filter.2 ⟨Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨minpoly.ne_zero i, e ▸
      (Polynomial.aeval_algHom_apply g.1.1.1.1 z _).trans (by rw [minpoly.aeval, map_zero])⟩), g, e⟩⟩) _ fun g => h g.1 g.2
  exact ⟨y, fun g m => a ⟨g, m⟩, b.trans ((mul_one _).trans_le ((Real.rpow_le_rpow_of_exponent_le p1.le (AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.axExponent_le_two _ _)).trans_eq (Real.rpow_two _)))⟩

theorem sen_finiteness_eventually_eq_one_of_admissible : ∀ (H : Subgroup (padicInertiaSubgroup p)) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p]) (P : GL ι ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) → Continuous ρ →
  (∀ᶠ s : H in 𝓝 1, SurfaceGroupOuterActions.bc (ρ s) * P.1.map (s.1 • ·) = P) → ∀ᶠ s in 𝓝 1, ρ s = 1 := by
  intro H ι _ _ ρ P o c h
  by_cases p2 : p = 2
  swap
  · exact eventually_eq_one_of_senOperator_zero_of_odd p2 o ρ c ⟨P, h.mono fun s e l _ _ => by rw [smul_zero, NormedSpace.exp_zero, one_mul]; exact e⟩
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have r1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  have t : ∀ (A : Type) [AddCommMonoidWithOne A], (2 : A) = p := fun A _ => (Nat.cast_ofNat (n := 2)).symm.trans (congrArg _ p2.symm)
  obtain ⟨G, oG, b, hz⟩ := exists_open_subgroup_matrix_entries_approx_coboundary ρ P o c h
  have op : ∀ k, IsOpen (sen_G ρ b k : Set H) := fun k => Subgroup.isOpen_of_mem_nhds _ (g := 1) (Eventually.and (oG.mem_nhds G.one_mem) (eventually_all.2 fun i => eventually_all.2 fun j =>
    ((show Continuous fun s => ‖(ρ s - 1) i j‖ by fun_prop).continuousAt.eventually_lt continuousAt_const (by simp; positivity)).mono fun _ => le_of_lt))
  have dv : ∀ (a : ℤ_[p]) (n : ℕ), 2 ^ n ∣ a ↔ ‖(a : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := fun a n => by
    rw [t, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, inv_pow]; rfl
  obtain ⟨L, eL⟩ : ∃ L : ι × ι → G → ℤ_[p], ∀ i g, (L i g : ℚ_[p]) = (ρ g - 1) i.1 i.2 :=
    ⟨fun i g => ⟨_, adm_sub_le (b g g.2 i.1 i.2) (show ‖(1 : Matrix ι ι ℚ_[p]) i.1 i.2‖ ≤ 1 by rw [Matrix.one_apply]; split_ifs <;> simp)⟩, fun _ _ => rfl⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen o).isCompact
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen oG).isCompact
  have oq : ∀ k (C : Subgroup G), (sen_G ρ b k).subgroupOf G ≤ C → IsOpen (((C.map G.subtype).map H.subtype : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := fun k C l =>
    o.isOpenMap_subtype_val _ (Subgroup.isOpen_mono (G := H) (H₁ := sen_G ρ b k) (fun s m => ⟨⟨s, m.1⟩, l m, rfl⟩) (op k))
  have mm : ∀ (C : Subgroup G) (y : PadicAlgCl p), y ∈ sen_F _ C ↔ y ∈ AbsoluteGrothendieck.InertiaProjectiveLifting.InertiaFixedElements₂ p ((C.map G.subtype).map H.subtype) := fun C y =>
    mem_fixedField_iff_forall_smul_eq.trans ⟨fun h => by rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩; exact h g m, fun h g m => h _ ⟨_, ⟨g, m, rfl⟩, rfl⟩⟩
  have nq : ∀ a : ℚ_[p], ‖algebraMap ℚ_[p] (PadicAlgCl p) a‖ = ‖a‖ := PadicAlgCl.norm_extends p
  have k := filtration_le_succ_of_coboundary_approximation (K := PadicAlgCl p) (G := fun k => (sen_G ρ b k).subgroupOf G) (fun g => isom_bar _) (by rw [t, t ℝ]; exact adm_norm_p) two_ne_zero ?_
    (fun i j l s m => ⟨m.1, fun u v => (m.2 u v).trans (pow_le_pow_of_le_one (by positivity) r1.le l)⟩) (fun z e => ?_) L
    (fun i k g m => ⟨(dv _ _).2 (eL i g ▸ m.2 _ _), fun s u => (dv _ _).2 ?_⟩) (fun k g m => ⟨g.2, fun i j => eL (i, j) g ▸ (dv _ _).1 (m (i, j))⟩) (fun k => ⟨fun s m g => ⟨(g * s * g⁻¹).2, fun i j => ?_⟩⟩)
    (fun k => Subgroup.quotient_finite_of_isOpen _ ((op k).preimage continuous_subtype_val)) (fun k C l => ?_) (fun k g h => ?_) fun S k s T m l => ?_
  · have al : ∀ j, sen_G ρ b 7 ≤ sen_G ρ b (j + 7) := fun j => by
      induction j with
      | zero => exact le_rfl
      | succ j i => exact fun s m => Nat.add_right_comm j 7 1 ▸ k (j + 7) (by omega) (show (⟨s, m.1⟩ : G) ∈ (sen_G ρ b (j + 7)).subgroupOf G from i m)
    refine mem_of_superset ((op 7).mem_nhds (one_mem _)) fun s m => sub_eq_zero.1 (Matrix.ext fun i j => norm_le_zero_iff.1 ?_)
    exact ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) r1).comp (tendsto_add_atTop_nat 7)) fun k => (al k m).2 i j
  · rintro n _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    simp only [← mul_add, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n (two_ne_zero' ℤ_[p]))]
    simp only [t ℤ_[p], ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_add]
    generalize PadicInt.toZMod x = x, PadicInt.toZMod y = y
    subst p2
    exact zmod_two_add_eq_zero_of_ne_zero x y
  · obtain ⟨a, m, k⟩ := AbsoluteGrothendieck.InertiaProjectiveLifting.Disc.exists_primeToPRootOfUnity_norm_sub_lt_one p z e
    exact ⟨a, mem_fixedField_iff_forall_smul_eq.2 fun g _ => padicInertiaSubgroup_fix_K0 g.1.1 a (IntermediateField.subset_adjoin _ _ m), k⟩
  · rw [PadicInt.coe_sub, PadicInt.coe_sub, eL, eL, eL, sub_sub, Subgroup.coe_mul, map_mul, pow_add]
    exact sen_p2 (by positivity) m.2 u.2 _ _
  · have := norm_mul_apply_le_of_ultrametric (by positivity) zero_le_one (norm_mul_apply_le_of_ultrametric zero_le_one (by positivity) (b g g.2) m.2) (b _ g⁻¹.2) i j
    rwa [one_mul, mul_one, mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, ← Subgroup.coe_mul G g g⁻¹, mul_inv_cancel, Subgroup.coe_one, map_one] at this
  · obtain ⟨π, a, b, c, d⟩ := AbsoluteGrothendieck.InertiaProjectiveLifting.Disc.existsUniformizerFixedField_holds p _ (oq k C l)
    exact ⟨π, (mm C π).2 a, b, c, fun y m => d y ((mm C y).1 m)⟩
  · have := InfiniteGalois.fixingSubgroup_fixedField (k := ℚ_[p]) (K := PadicAlgCl p) ⟨((((sen_G ρ b k).subgroupOf G).map G.subtype).map H.subtype).map (padicInertiaSubgroup p).subtype,
      (padicInertiaSubgroup_closed p).isClosedMap_subtype_val _ (Subgroup.isClosed_of_isOpen (G := padicInertiaSubgroup p) _ (oq k _ le_rfl))⟩
    obtain ⟨_, ⟨_, ⟨t, m, rfl⟩, rfl⟩, e⟩ := this.le (show g.1.1.1 ∈ _ from fun y => h y.1 ((mm _ _).2 fun s m => y.2 ⟨s.1, s, m, rfl⟩))
    exact (Subtype.ext (Subtype.ext (Subtype.ext e)) : t = g) ▸ m
  obtain ⟨z, hz⟩ := hz S k
  have nn : ∀ g : G, ‖algebraMap ℚ_[p] (PadicAlgCl p) ((∑ i ∈ S, (ρ g - 1) i.1 i.2) / p ^ (k + 7))‖ = ‖((∑ i ∈ S, L i g : ℤ_[p]) : ℚ_[p])‖ / (p : ℝ)⁻¹ ^ (k + 7) := fun g => by
    simp only [nq, norm_div, norm_pow, Padic.norm_p, PadicInt.coe_sum, eL]
  obtain ⟨y, y1, y2⟩ := ax_lemma_exists_fixed_norm_sub_le_prime_sq T z fun g u => by
    have := adm_add_le (hz g g.2 (l g u).1.2) ((nn g).trans_le ((div_le_one (by positivity)).2 ((dv _ _).1 (l g u).2)))
    rwa [sub_add_cancel] at this
  refine ⟨y, mem_fixedField_iff_forall_smul_eq.2 y1, algebraMap ℚ_[p] _ ((∑ i ∈ S, (ρ s - 1) i.1 i.2) / p ^ (k + 7)), mem_fixedField_iff_forall_smul_eq.2 fun g _ => AlgEquiv.commutes _ _, ?_, ?_⟩
  · obtain ⟨-, ⟨x, e⟩, n⟩ := m
    beta_reduce at e n
    rw [e, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero), t, ← PadicInt.norm_lt_one_iff_dvd] at n
    rw [norm_mul, nn, e, ← PadicInt.norm_def, norm_mul, x.norm_le_one.eq_of_not_lt n, t, t ℤ_[p], norm_pow, norm_pow, adm_norm_p, PadicInt.norm_p, pow_add]
    field_simp
  rw [t ℝ, show ∀ c, s • y - y - c = s • z - z - c + (z - y) - s • (z - y) from fun c => by rw [smul_sub]; ring]
  exact adm_sub_le (adm_add_le ((hz s s.2 m.1.2).trans (one_le_pow₀ p1.le)) y2) ((isom_bar _ _).trans_le y2)

end

end ProPGrothendieck.G2

open Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal in
theorem ProPGrothendieck.SO.G.sen_finiteness_of_senOperator_zero_atEveryPrime {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) {H : Subgroup (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)} (o : IsOpen (H : Set (padicInertiaSubgroup p))) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p]) (c : Continuous ρ)
    (h : ProPGrothendieck.SurfaceGroupOuterActions.IsSenOperatorAtEveryPrime ρ 0) : ∀ᶠ s in 𝓝 1, ρ s = 1 := by
  obtain ⟨P, h⟩ := h
  refine G2.sen_finiteness_eventually_eq_one_of_admissible H ι ρ P o c ((h.and (((((inertiaCyclotomicChar_cont (p := p)).comp continuous_subtype_val).sub (continuous_const (y := 1))).norm).continuousAt.eventually_lt (continuousAt_const (y := (p : ℝ)⁻¹ ^ 2))
    (by simpa using SenTheoryCharts.inv_prime_pow_two_pos (p := p)))).mono fun s a => ?_)
  obtain ⟨t, t1, t2, -⟩ := SenTheoryCharts.exp_log_atEveryPrime SenTheoryCharts.ex_holds₂_atEveryPrime hp (SenTheoryCharts.prime_sq_dvd_iff_norm_le_inv_prime_pow_two.2 a.2.le)
  simpa using a.1 t t1 ((SenTheoryCharts.exp_zC_eq_zC_iff_atEveryPrime SenTheoryCharts.ex_holds₂_atEveryPrime hp t1).2 t2)
