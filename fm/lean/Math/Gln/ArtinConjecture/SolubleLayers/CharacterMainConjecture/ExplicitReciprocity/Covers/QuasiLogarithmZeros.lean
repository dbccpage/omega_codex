import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main

open Filter Topology Polynomial

namespace ArtinSoluble.C.Rec.TateModuleBases
variable {p : ℕ} [hp : Fact p.Prime] {π : ℂ_[p]} {Q : ℕ}

theorem root_norm {P : ℂ_[p][X]} {a b : ℂ_[p]} (e : ‖a‖ = ‖b‖) (h : ‖P.eval a‖ ≠ ‖P.eval b‖) : ∃ r, P.eval r = 0 ∧ ‖b‖ = ‖r‖ := by
  contrapose! h
  change normHom (P.eval a) = normHom (P.eval b)
  simp only [(IsAlgClosed.splits P).eval_eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map]
  refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun r hr => ?_))
  have n : ‖b‖ ≠ ‖-r‖ := by simpa using h r (isRoot_of_mem_roots hr)
  simp [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm n,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (e.trans_ne n), e]

theorem root_near {P : ℂ_[p][X]} {z} (h : ‖P.derivative.eval z‖ = 1) : ∃ r ∈ P.roots, ‖z - r‖ ≤ ‖P.eval z‖ := by
  by_cases e : P.eval z = 0
  · exact ⟨z, mem_roots'.2 ⟨by rintro rfl; simp at h, e⟩, by simp⟩
  have k := congrArg norm ((IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero e)
  have := norm_pos_iff.2 e
  by_contra! n
  rw [norm_div, h] at k
  exact k.not_gt (Multiset.sum_induction (‖·‖ < 1 / ‖P.eval z‖) _ (fun _ _ => Ser.add_lt') (by simpa)
    (Multiset.forall_mem_map_iff.2 fun r hr => by simpa using inv_strictAnti₀ this (n r hr)))

theorem pow_near (h : ‖(p : ℂ_[p])‖ ≤ ‖π‖) (h1 : ‖π‖ ≤ 1) (a b : padicComplexIntegers₄ p) (e : ‖a.1 - b‖ ≤ ‖π‖) (m : ℕ) :
    ‖a.1 ^ p ^ m - b.1 ^ p ^ m‖ ≤ ‖π‖ ^ (m + 1) := by
  let u : padicComplexIntegers₄ p := ⟨π, h1⟩
  have d : ∀ x : padicComplexIntegers₄ p, ‖x.1‖ ≤ ‖π‖ → u ∣ x := fun x hx => ⟨⟨_, IsRingOfIntegersOfClosed.div _ x.2 _ u.2 hx⟩,
    Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.1 (Ser.norm_p_pos.trans_le h))).symm⟩
  obtain ⟨c, hc⟩ : u ^ (m + 1) ∣ a ^ p ^ m - b ^ p ^ m := by
    induction m with
    | zero => simpa using d (a - b) e
    | succ m ih =>
      rw [pow_succ p, pow_mul, pow_mul, ← geom_sum₂_mul, pow_succ']
      exact mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub ((dvd_pow_self _ m.succ_ne_zero).trans ih)).2 ((d p h).mul_right _)) ih
  rw [show a.1 ^ p ^ m - b.1 ^ p ^ m = π ^ (m + 1) * c from congrArg Subtype.val hc, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) c.2

theorem bernoulli {x : ℝ} (hx : 2 ≤ x) {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ 1) : 1 < (x - 1) * -i + x ^ i := by
  obtain h | h : i ≤ -1 ∨ 2 ≤ i := by omega
  · have : (i : ℝ) ≤ -1 := by exact_mod_cast h
    nlinarith [zpow_pos (two_pos.trans_le hx) i]
  clear h0 h1
  induction i, h using Int.le_induction with
  | base => rw [zpow_two]; push_cast; nlinarith
  | succ i h ih =>
    rw [zpow_add_one₀ (by positivity)]; push_cast
    nlinarith [one_le_zpow₀ (one_le_two.trans hx) (zero_le_two.trans h)]

theorem exists_filter {Y : Type} {g : Y → ℤ → ℂ_[p]} {q : Y → ℂ_[p]} (π0 : π ≠ 0) (π1 : ‖π‖ < 1) (Q2 : 2 ≤ Q)
    (hQ : ‖(Q : ℂ_[p])‖ ≤ ‖π‖) (pow : ∀ x i (j : ℕ), g x (i + j) = g x i ^ Q ^ j) (nm : ∀ x i, ‖g x i‖ = ‖g x 0‖ ^ (Q : ℝ) ^ i)
    (surj : ∀ i z, ‖z‖ < 1 → ∃ x, g x i = z) (lt : ∀ x i, ‖g x i‖ < 1) (hq : ∀ x, HasSum (fun i => π ^ (-i) * g x i) (q x)) :
    (∃ x, q x ≠ 0) ∧ ∃ l > 0, ∃ U : Ultrafilter {x // ‖g x 0‖ = l}, Tendsto (q ·.1) U.1 (𝓝 0) ∧ ∀ k : ℕ, ∃ r, ∀ᶠ x in U.1, ‖g x.1 (-k) - r‖ ≤ ‖π‖ := by
  have pos := norm_pos_iff.2 π0
  obtain ⟨l, l0, hl⟩ : ∃ l > 0, l ^ (Q - 1) = ‖π‖ := ⟨_, Real.rpow_pos_of_pos pos _, Real.rpow_inv_natCast_pow pos.le (by omega)⟩
  have l1 : l < 1 := (pow_lt_one_iff_of_nonneg l0.le (by omega)).1 (hl.trans_lt π1)
  let S := {x // ‖g x 0‖ = l}
  have ng : ∀ (x : S) i, ‖g x i‖ = l ^ (Q : ℝ) ^ i := fun x i => by rw [nm, x.2]
  have two : ∀ c : ℂ_[p], ‖c‖ = 1 → ∃ x : S, ‖q x - g x 0 * (1 + c)‖ < l := fun c hc => by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (π * c) (n := Q - 1) (by omega)
    have e : ‖t‖ = l := (pow_left_inj₀ (n := Q - 1) (norm_nonneg _) l0.le (by omega)).1 (by rw [← norm_pow, ht, hl]; simp [hc])
    obtain ⟨x, rfl⟩ := surj 0 t (e ▸ l1)
    refine ⟨⟨x, e⟩, ?_⟩
    rw [mul_one_add]
    refine Ser.hasSum_norm_lt ((hq x).sub ((hasSum_ite_eq 0 _).add (hasSum_ite_eq 1 _))) fun i => ?_
    obtain rfl | a := eq_or_ne i 0; · simpa
    obtain rfl | b := eq_or_ne i 1
    · have : g x 1 = π * (g x 0 * c) := (pow x 0 1).trans (by rw [pow_one, ← pow_sub_one_mul (by omega), ht]; ring)
      simpa [this, π0]
    rw [if_neg a, if_neg b, add_zero, sub_zero, norm_mul, norm_zpow, nm, e, ← hl, ← Real.rpow_natCast,
      ← Real.rpow_mul_intCast l0.le, ← Real.rpow_add l0, Nat.cast_pred (by omega), Int.cast_neg]
    exact Real.rpow_lt_self_of_lt_one l0 l1 (bernoulli (by exact_mod_cast Q2) a b)
  obtain ⟨x₁, h₁⟩ := two (-1) (by simp)
  rw [add_neg_cancel, mul_zero, sub_zero] at h₁
  obtain ⟨x₂, h₂⟩ : ∃ x : S, ¬ ‖q x‖ < l := by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ_[p]) two_pos
    have one : ∀ c : ℂ_[p], c ^ 3 = 1 → ‖c‖ = 1 := fun c h => (isOfFinOrder_iff_pow_eq_one.2 ⟨3, three_pos, h⟩).norm_eq_one
    refine (two _ (one ((c - 1) / 2) (by linear_combination (c - 3) / 8 * hc))).imp fun x a b => (Ser.sub_lt' a b).ne ?_
    rw [sub_sub_cancel_left, ← mul_neg, norm_mul, x.2, one _ (by linear_combination -(c + 3) / 8 * hc), mul_one]
  have key : ∀ k : ℕ, ∃ P : ℂ_[p][X], ∀ x : S, ‖P.derivative.eval (g x (-k))‖ = 1 ∧
      ‖q x - π ^ k * P.eval (g x (-k))‖ < ‖π‖ ^ (k + 1) := fun k => by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (Nat.cofinite_eq_atTop ▸ NormedAddGroup.tendsto_nhds_zero.1
      ((hq x₁).summable.tendsto_cofinite_zero.comp (Function.Injective.tendsto_cofinite (f := fun j : ℕ => (-k + j : ℤ))
        fun _ _ => by simp)) _ (pow_pos pos (k + 1)))
    refine ⟨∑ j ∈ .range (M + 1), monomial (Q ^ j) (π ^ j)⁻¹, fun x => ⟨?_, ?_⟩⟩
    · have : ∀ a b : ℂ_[p], b = 1 → ‖a‖ < 1 → ‖a + b‖ = 1 := fun a b e h => by
        rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;> simp [h.le, h.ne]
      rw [derivative_sum, eval_finset_sum, Finset.sum_range_succ']
      refine this _ _ (by simp [derivative_monomial]) (Finset.sum_induction _ (‖·‖ < 1) (fun _ _ => Ser.add_lt') (by simp) fun j _ => ?_)
      simp only [derivative_monomial, eval_monomial, norm_mul, norm_inv, Nat.cast_pow, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_right (inv_mul_le_one_of_le₀ (by gcongr) (by positivity)) (by positivity)
        (pow_lt_one₀ (norm_nonneg _) (lt _ _) (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow j.succ_ne_zero Q2)))
    let s := (Finset.range (M + 1)).image fun j : ℕ => (-k + j : ℤ)
    have := nonempty_subtype.2 (Infinite.exists_notMem_finset s)
    refine lt_of_eq_of_lt ?_ (Ser.hasSum_norm_lt (s.hasSum_iff_compl.1 (hq x)) fun ⟨i, hi⟩ => ?_)
    · rw [Finset.sum_image fun _ _ _ _ => by simp, eval_finset_sum, Finset.mul_sum]
      refine congrArg (‖q x - ·‖) (Finset.sum_congr rfl fun j _ => ?_)
      simp [pow, zpow_add₀ π0]; ring
    obtain h | h := le_or_gt (-k : ℤ) i
    · obtain ⟨j, rfl⟩ := Int.le.dest h
      simpa only [Function.comp, norm_mul, ng] using hM j (le_of_lt (by simpa [s] using hi))
    · rw [norm_mul, norm_zpow, ← zpow_natCast]
      exact (mul_lt_of_lt_one_right (by positivity) (lt _ _)).trans_le (zpow_le_zpow_right_of_le_one₀ pos π1.le (by dsimp only; omega))
  choose P P1 P2 using key
  have sm : ∀ k (x : S) e, ‖π‖ ^ (k + 1) ≤ e → (‖q x‖ < e ↔ ‖π‖ ^ k * ‖(P k).eval (g x (-k))‖ < e) := fun k x e h =>
    ⟨fun a => by simpa using Ser.sub_lt' a ((P2 k x).trans_le h),
      fun a => by rw [← norm_pow, ← norm_mul] at a; simpa using Ser.add_lt' ((P2 k x).trans_le h) a⟩
  have : (comap (fun x : S => q x) (𝓝 0)).NeBot := (Metric.nhds_basis_ball.comap _).neBot_iff.2 fun {e} he => by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min he l0) π1
    obtain ⟨a, b⟩ := le_min_iff.1 ((pow_le_pow_of_le_one pos.le π1.le k.le_succ).trans hk.le)
    rw [sm k _ _ b] at h₁ h₂
    obtain ⟨r, r0, hr⟩ := root_norm (P := P k) ((ng x₁ (-k)).trans (ng x₂ _).symm) fun e => h₂ (e ▸ h₁)
    obtain ⟨x, rfl⟩ := surj (-k) r (hr ▸ lt _ _)
    have m : ‖g x 0‖ = ‖g x₂ 0‖ := by
      generalize x₂.1 = y at hr
      rw [← neg_add_cancel (k : ℤ), pow, pow, norm_pow, norm_pow, hr]
    exact ⟨⟨x, m.trans x₂.2⟩, by simpa [r0] using (P2 k ⟨x, m.trans x₂.2⟩).trans_le a⟩
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (comap (fun x : S => q x) (𝓝 0))
  have t := tendsto_iff_comap.2 hU
  refine ⟨⟨x₂, fun e => h₂ (by simpa [e])⟩, l, l0, U, t, fun k =>
    ((Ultrafilter.eventually_exists_mem_iff (P k).roots.finite_toSet).1 ?_).imp fun _ => And.right⟩
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 t _ (pow_pos pos (k + 1))] with x hx
  obtain ⟨r, a, b⟩ := root_near (P1 k x)
  rw [Set.mem_setOf_eq, sm k x _ le_rfl, pow_succ] at hx
  exact ⟨r, a, b.trans (le_of_mul_le_mul_left hx.le (pow_pos pos k))⟩

theorem coe_ppow (l : ℤ) : (ppow p l : ℚ) = p ^ l := rfl

theorem T_ppow (t : AddChar (PInvertedNaturals p) ℂ_[p]) (l : ℤ) (m : ℕ) : t (ppow p (l + m)) = t (ppow p l) ^ p ^ m := by
  rw [← t.map_nsmul_eq_pow]
  exact congrArg t (Subtype.ext (by simp [coe_ppow, Ser.coe_nat, zpow_add₀, hp.out.ne_zero, mul_comm]))

theorem T_lt (t : AddChar (PInvertedNaturals p) ℂ_[p]) (l : ℤ) : ‖t (ppow p l)‖ < 1 ↔ ‖t 1‖ < 1 := by
  rw [norm_addChar]; exact Real.rpow_lt_one_iff' (norm_nonneg _) (Rat.cast_pos.2 (zpow_pos (Nat.cast_pos.2 hp.out.pos) l))

theorem exists_lim {Y : Type} {F : Filter Y} [F.NeBot] {t : Y → AddChar (PInvertedNaturals p) ℂ_[p]} (lt : ∀ x, ‖t x 1‖ < 1)
    (h : ‖(p : ℂ_[p])‖ ≤ ‖π‖) (h1 : ‖π‖ < 1) (c : ∀ l, ∃ k ≤ l, ∃ r, ∀ᶠ x in F, ‖t x (ppow p k) - r‖ ≤ ‖π‖) :
    ∃ s : AddChar (PInvertedNaturals p) ℂ_[p], ∀ b, Tendsto (t · b) F (𝓝 (s b)) := by
  have a : ∀ l, ∃ s, Tendsto (t · (ppow p l)) F (𝓝 s) := fun l => cauchy_map_iff_exists_tendsto.1 <|
    Metric.cauchy_iff.2 ⟨inferInstance, fun e he => by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he h1
      obtain ⟨k, hk, r, hr⟩ := c (l - n)
      obtain ⟨m, rfl⟩ := Int.le.dest (show k ≤ l by omega)
      refine ⟨_, image_mem_map hr, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [dist_eq_norm, T_ppow]
      exact ((pow_near h h1.le ⟨_, ((T_lt _ k).2 (lt x)).le⟩ ⟨_, ((T_lt _ k).2 (lt y)).le⟩ (by simpa using Ser.sub_le' hx hy) m).trans
        (pow_le_pow_of_le_one (norm_nonneg _) h1.le (by omega))).trans_lt hn⟩
  have : ∀ b, ∃ s, Tendsto (t · b) F (𝓝 s) := fun b => by
    obtain ⟨n, m, e⟩ := b.2
    obtain rfl : b = m • ppow p (-n) := Subtype.ext (by simp [coe_ppow, Ser.coe_nat, ← e, hp.out.ne_zero])
    simp only [AddChar.map_nsmul_eq_pow]
    exact ⟨_, (a _).choose_spec.pow m⟩
  choose s hs using this
  exact ⟨⟨s, tendsto_nhds_unique (hs 0) (by simp), fun a b => tendsto_nhds_unique (hs _)
    (by simpa only [AddChar.map_add_eq_mul] using (hs a).mul (hs b))⟩, hs⟩

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

theorem exists_zero {G : Cover p K (Fin 1)} {U : Unif p K} (h : G.IsStd U) (τ : Emb p K) :
    (∃ x, G.q τ x ≠ 0) ∧ ∃ v, 0 < G.D.rad v ∧ G.q τ v = 0 := by
  have h1 : ‖τ U.π‖ < 1 := (norm_emb τ _).trans_lt U.lt
  have h2 : ‖(p : ℂ_[p])‖ ≤ ‖τ U.π‖ := by
    have := U.max p
    simp only [← norm_emb τ, map_natCast] at this; exact this Ser.norm_p_lt
  have f0 := U.f_pos
  obtain ⟨ne, l, l0, F, t, c⟩ := exists_filter (g := fun x i => G.D.T x 0 (ppow p (U.d τ + U.f * i))) (q := G.q τ) (Q := p ^ U.f)
    ((_root_.map_ne_zero τ).2 U.ne) h1 (Nat.one_lt_pow f0.ne' hp.out.one_lt)
    (by rw [Nat.cast_pow, norm_pow]; exact (pow_le_of_le_one (norm_nonneg _) Ser.norm_p_lt.le f0.ne').trans h2)
    (fun x i j => by rw [← pow_mul, ← T_ppow, Nat.cast_mul, mul_add, add_assoc])
    (fun x i => by
      rw [norm_addChar, norm_addChar _ (ppow _ _), ← Real.rpow_mul (norm_nonneg _)]
      simp [coe_ppow, zpow_add₀, hp.out.ne_zero, zpow_mul])
    (fun i z hz => by
      obtain ⟨t, rfl⟩ := Ser.exists_addChar (d := ppow p (U.d τ + U.f * i))
        (fun e => zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero) (congrArg Subtype.val e)) z
      exact (G.D.surj (fun _ => t) fun _ => (T_lt _ _).1 hz).imp fun x e => by rw [e])
    (fun x i => (T_lt _ _).2 (G.D.lt _ _)) fun x => by simpa using h τ x
  obtain ⟨s, hs⟩ := exists_lim (F := F.1) (t := fun x => G.D.T x.1 0) (fun _ => G.D.lt _ _) h2 h1 fun l =>
    ⟨_, by nlinarith [Int.self_le_toNat (U.d τ - l), Int.natCast_nonneg (U.d τ - l).toNat], c (U.d τ - l).toNat⟩
  have e : ‖s (ppow p (U.d τ + U.f * 0))‖ = l := tendsto_nhds_unique (hs _).norm (tendsto_const_nhds.congr fun x => x.2.symm)
  obtain ⟨x⟩ := F.1.nonempty_of_neBot
  obtain ⟨v, hv⟩ := G.D.surj (fun _ => s) fun _ => (T_lt _ _).1 ((e.trans x.2.symm).trans_lt ((T_lt _ _).2 (G.D.lt _ _)))
  refine ⟨ne, v, (norm_pos_iff.2 fun z => l0.ne' ?_).trans_le (Ser.norm_T_le v 0),
    tendsto_nhds_unique (Disc.tendsto_of_T (Disc.mem_hol (G.q_mem τ)) (by rw [hv]; exact Fin.forall_fin_one.2 hs)) t⟩
  rw [hv] at z
  rw [← e, norm_addChar]; simp [z, coe_ppow, hp.out.ne_zero]

end ArtinSoluble.C.Rec.TateModuleBases
