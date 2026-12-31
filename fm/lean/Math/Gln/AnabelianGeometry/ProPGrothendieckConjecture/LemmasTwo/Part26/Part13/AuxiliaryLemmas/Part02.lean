import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Polynomial
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (RotatesByRootOfOrder)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_add_lt_one_of_norm_lt_one {x y : Qb p} (a : ‖x‖ < 1) (b : ‖y‖ < 1) : ‖x + y‖ < 1 := (PadicAlgCl.isNonarchimedean p x y).trans_lt (max_lt a b)
theorem norm_pow_sub_pow_lt_one₆ {x y : Qb p} (a : ‖y‖ ≤ 1) (b : ‖x - y‖ < 1) (j : ℕ) : ‖x ^ j - y ^ j‖ < 1 := by
  have c : ‖x‖ ≤ 1 := by simpa using (PadicAlgCl.isNonarchimedean p (x - y) y).trans (max_le b.le a)
  induction j with
  | zero => simp
  | succ j h =>
    rw [show x ^ (j + 1) - y ^ (j + 1) = (x ^ j - y ^ j) * x + (x - y) * y ^ j by ring]
    refine norm_add_lt_one_of_norm_lt_one ?_ ?_ <;> rw [norm_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h c
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) b (norm_pow y j ▸ pow_le_one₀ (norm_nonneg _) a)
theorem eq_one_of_pow_eq_one_of_norm_sub_one_lt₂ {z : Qb p} {n : ℕ} (o : ¬ p ∣ n) (a : z ^ n = 1) (b : ‖z - 1‖ < 1) : z = 1 :=
  H.eq_one_of_pow_eq_one_of_val_sub_one_lt (w := NormedField.toAbsoluteValue (Qb p)) (PadicAlgCl.isNonarchimedean p) a b (show ‖(n : Qb p)‖ = 1 by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 o)])
theorem near_primitiveRoot_iff_norm_pow_sub_one_lt {x : Qb p} {n : ℕ} (o : ¬ p ∣ n) : (∃ ω, IsPrimitiveRoot ω n ∧ ‖x - ω‖ < 1) ↔ ∀ j, ‖x ^ j - 1‖ < 1 ↔ n ∣ j := by
  have n0 : n ≠ 0 := by rintro rfl; simp at o
  have k : ∀ ω : Qb p, ω ^ n = 1 → ‖x - ω‖ < 1 → ∀ j, ‖x ^ j - 1‖ < 1 ↔ ω ^ j = 1 := fun ω a b j => by
    have c := norm_pow_sub_pow_lt_one₆ ((pow_eq_one_iff_of_nonneg (norm_nonneg ω) n0).1 (by rw [← norm_pow, a, norm_one])).le b j
    refine ⟨fun d => eq_one_of_pow_eq_one_of_norm_sub_one_lt₂ o (by rw [← pow_mul, mul_comm, pow_mul, a, one_pow]) ?_, fun d => by rwa [d] at c⟩
    rw [norm_sub_rev] at c
    simpa only [sub_add_sub_cancel] using norm_add_lt_one_of_norm_lt_one c d
  refine ⟨fun ⟨ω, a, b⟩ j => (k ω a.1 b j).trans (a.pow_eq_one_iff_dvd j), fun h => ?_⟩
  have := NeZero.mk n0
  obtain ⟨η, e⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n
  have q := congrArg (fun f => ‖eval x f‖) (X_pow_sub_one_eq_prod n0.bot_lt e)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C, norm_prod] at q
  obtain ⟨ω, m, b⟩ : ∃ ω ∈ nthRootsFinset n (1 : Qb p), ‖x - ω‖ < 1 := by
    by_contra! c
    exact ((h n).2 dvd_rfl).not_ge ((Finset.one_le_prod₀ c).trans q.ge)
  have a := (mem_nthRootsFinset n0.bot_lt _).1 m
  exact ⟨ω, ⟨a, fun j d => (h j).1 ((k ω a b j).2 d)⟩, b⟩
theorem pow_eq_prime_zpow_iff_dvd_iff_exists_coprime {r : ℝ} (r0 : 0 < r) {n : ℕ} (o : ¬ p ∣ n) : (∀ j, (∃ (k : ℕ) (u : ℤ), r ^ (j * p ^ k) = (p : ℝ) ^ u) ↔ n ∣ j) ↔ ∃ (k : ℕ) (u : ℤ), IsCoprime u n ∧ r ^ (n * p ^ k) = (p : ℝ) ^ u := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have n0 : n ≠ 0 := by rintro rfl; simp at o
  have l : ∀ (m : ℕ) (u : ℤ), r ^ m = (p : ℝ) ^ u ↔ Real.logb p r * m = u := fun m u => by
    conv_lhs => rw [← Real.rpow_logb (by positivity) p1.ne' r0, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_intCast, Real.rpow_right_inj (by positivity) p1.ne']
  simp only [l, Nat.cast_mul]
  generalize Real.logb p r = t
  refine ⟨fun h => ?_, fun ⟨k, u, c, e⟩ j => ⟨fun ⟨k', u', e'⟩ => ?_, fun ⟨i, d⟩ => ⟨k, u * i, by rw [d, Int.cast_mul, ← e]; push_cast; ring⟩⟩⟩
  · obtain ⟨k, u, e⟩ := (h n).2 dvd_rfl
    refine ⟨k, u, Int.isCoprime_iff_gcd_eq_one.2 ?_, e⟩
    obtain ⟨u', a⟩ := Int.gcd_dvd_left u n
    obtain ⟨n', b⟩ := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right u n)
    generalize u.gcd n = g at a b
    have g0 : g ≠ 0 := by rintro rfl; simp [n0] at b
    have := (h n').1 ⟨k, u', mul_left_cancel₀ (Nat.cast_ne_zero.2 g0 : (g : ℝ) ≠ 0) (by rw [a, b] at e; push_cast at e ⊢; rw [← e]; ring)⟩
    have n1 : n' ≠ 0 := by rintro rfl; simp [n0] at b
    rw [b] at this
    exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_right n1.bot_lt (by rwa [one_mul]))
  · have q : u * (j * p ^ k' : ℕ) = n * (p ^ k * u') := Int.cast_injective (α := ℝ) (by push_cast at e e' ⊢; rw [← e, ← e']; ring)
    exact ((hp.out.coprime_iff_not_dvd.2 o).pow_left k').symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 (c.symm.dvd_of_dvd_mul_left ⟨_, q⟩))
variable {X : Fr p} {N : Subfield X.T.KK} {θ : RingAut X.T.KK} {c : MulAut X.P}
theorem Md_exists_value_generator (h : X.IsModelOverPadicField N) {y} (m : y ∈ N) (y0 : y ≠ 0) : ∃ π ∈ N, π ≠ 0 ∧ (∀ a ∈ N, a ≠ 0 → ∃ z : ℤ, X.v a = X.v π ^ z) ∧ ∃ i : ℕ, X.v y = X.v π ^ i := by
  classical
  obtain ⟨-, ⟨B, e⟩, l, -⟩ := h
  obtain ⟨M, ϖ, -, b, -, d⟩ := X.gd.2.2.2.1.2.1 (B.subtype _)
  have k : ∀ a ∈ N, a ≠ 0 → ∃ z : ℤ, X.v a = ‖ϖ‖ ^ z := by
    let _ := X.v.toNormedField
    have s : N ≤ M.topologicalClosure := e ▸ Subfield.closure_le.2 (by
      rintro a (q | ⟨t, rfl⟩)
      · exact M.le_topologicalClosure (b ⟨a, l ▸ subset_adjoin _ _ (e ▸ Subfield.subset_closure (.inl q))⟩ (Finset.mem_subtype.2 q))
      · refine Metric.mem_closure_iff.2 fun ε ε0 => ?_
        obtain ⟨r, u⟩ := Padic.rat_dense p t ε0
        refine ⟨r, SubfieldClass.ratCast_mem M r, ?_⟩
        rw [dist_eq_norm]
        show X.v _ < ε
        rwa [← map_ratCast (algebraMap (Qb p) _), ← map_ratCast (algebraMap ℚ_[p] (Qb p)), ← map_sub, X.gd.2.1, ← map_sub, norm_algebraMap'])
    intro a q a0
    obtain ⟨a', u, w⟩ := Metric.mem_closure_iff.1 (s q) _ (X.v.pos a0)
    rw [dist_comm, dist_eq_norm] at w
    have := H.nonarchimedean_add_eq_left_of_lt X.gd.1 (show X.v (a' - a) < X.v a from w)
    rw [add_sub_cancel] at this
    exact this ▸ (d a' u).1 fun z => a0 (X.v.eq_zero.1 (by rw [← this, z, map_zero]))
  have ϖ0 : ‖ϖ‖ ≠ 0 := fun z => by
    obtain ⟨a, b⟩ := H.val_prime_pos_and_lt_one (tower_value_normalized (X := X))
    obtain ⟨i, u⟩ := k p (natCast_mem N p) (X.v.pos_iff.1 a)
    rw [u, z, zero_zpow_eq] at a b
    split_ifs at a b <;> simp at a b
  obtain ⟨z, u⟩ := Int.subgroup_cyclic ⟨⟨⟨{z | ∃ a ∈ N, X.v a = ‖ϖ‖ ^ z}, fun ⟨a, q, s⟩ ⟨a', q', s'⟩ => ⟨_, mul_mem q q', by rw [map_mul, s, s', zpow_add₀ ϖ0]⟩⟩, 1, one_mem _, by simp⟩,
    fun ⟨a, q, s⟩ => ⟨_, inv_mem q, by rw [map_inv₀, s, zpow_neg]⟩⟩
  obtain ⟨π, q, s⟩ := u.ge (AddSubgroup.subset_closure rfl)
  have π0 : π ≠ 0 := X.v.ne_zero_iff.1 (s ▸ zpow_ne_zero _ ϖ0)
  have f : ∀ a ∈ N, a ≠ 0 → ∃ z : ℤ, X.v a = X.v π ^ z := fun a w a0 => by
    obtain ⟨i, t⟩ := k a w a0
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (u.le ⟨a, w, t⟩)
    exact ⟨j, by rw [t, s, ← zpow_mul, smul_eq_mul, mul_comm]⟩
  obtain ⟨i, t⟩ := f y m y0
  obtain ⟨j, rfl | rfl⟩ := i.eq_nat_or_neg
  · exact ⟨π, q, π0, f, j, by simpa using t⟩
  · exact ⟨π⁻¹, inv_mem q, inv_ne_zero π0, fun a w a0 => let ⟨i, t⟩ := f a w a0; ⟨-i, by simpa using t⟩, j, by simpa using t⟩
theorem Th_value_map_eq (h : X.IsTameGenerator N θ c) (a) : X.v (θ a) = X.v a := by
  obtain ⟨q0, q1⟩ := H.val_prime_pos_and_lt_one (tower_value_normalized (X := X))
  have S := abv_apply_le_of_maps_unit_ball X.v θ (map_natCast θ p) q0 q1 fun a o => by simpa using (X.gd.1 (θ a - a) a).trans (max_le ((h.2 a).1 o).le o)
  refine le_antisymm (S a) ?_
  by_cases a0 : a = 0
  · simp [a0]
  have := S a⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀] at this
  exact (inv_le_inv₀ (X.v.pos ((_root_.map_ne_zero _).2 a0)) (X.v.pos a0)).1 this
theorem inertia_value_act_sub_lt {g} (m : g ∈ X.TowerInertiaSet X.v) {a} (a0 : a ≠ 0) : X.v (X.T.af g a - a) < X.v a := by
  obtain ⟨b, b0, e⟩ := H.hasValueOfConstant_tower X (GoodReductionTowerFrames.Gs_v_x X) a a0
  have := m (a / algebraMap _ _ b) (by rw [map_div₀, X.gd.2.1, e, div_self (norm_ne_zero_iff.2 b0)])
  rwa [map_div₀, X.T.lin.1, ← sub_div, map_div₀, X.gd.2.1, div_lt_one (norm_pos_iff.2 b0), ← e] at this
theorem Th_map_mul_inv_mem_inertia (h : X.IsTameGenerator N θ c) {d} (m : d ∈ X.DecompositionSet₂ X.v) : c d * d⁻¹ ∈ X.TowerInertiaSet X.v := fun a o => by
  obtain ⟨b, e⟩ := θ.surjective (X.T.af d⁻¹ a)
  have k : X.v b ≤ 1 := by rwa [← Th_value_map_eq h, e, X.towerDecompositionSubgroup.inv_mem m]
  rw [towerAction_mul_apply, ← e, ← RingAut.mul_apply, ← h.1.2.2.1, RingAut.mul_apply, ← X.af_apply_af_inv d a, ← e, ← sub_add_sub_cancel _ (X.T.af d b), ← map_sub]
  exact (X.gd.1 _ _).trans_lt (max_lt ((h.2 _).1 ((m b).trans_le k)) (by rw [m, X.v.map_sub]; exact (h.2 _).1 k))
theorem Md_map_constant_eq_constant (h : X.IsModelOverPadicField N) (t : ∀ a ∈ N, θ a = a) (b : Qb p) : ∃ b' : Qb p, θ (algebraMap _ _ b) = algebraMap _ _ b' := by
  obtain ⟨f, f0, e⟩ := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) b
  obtain ⟨-, ⟨B, rfl⟩, -⟩ := h
  have i : IsIntegral (Qb p) (θ (algebraMap _ _ b)) := ⟨f.map (algebraMap _ _), f0.map _, by
    have := congrArg (θ.toRingHom.comp (algebraMap (Qb p) X.T.KK)) e
    rw [hom_eval₂, map_zero] at this
    rw [eval₂_map, ← this]
    congr 1
    exact RingHom.ext fun x => (t _ (Subfield.subset_closure (.inr ⟨x, rfl⟩))).symm⟩
  exact (minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i))).imp fun _ => Eq.symm
theorem sizesAndRootsOfUnity_of_inertiaProPTameLayersGood (tg : InertiaProPTameLayersGood) (pp : T1.G.PP) : SizesAndRootsOfUnity := by
  intro p hp X ζ z N θ c md h z1
  have inj := (algebraMap (Qb p) X.T.KK).injective
  have z2 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  refine ⟨fun g m q => ⟨(pp p X N θ c md h.1).2 g q, fun a => ⟨fun o => ?_, fun o => (h.2 a).2 ?_⟩⟩, fun V y o => ?_, ?_, ?_⟩
  · rw [RingAut.mul_apply, ← sub_add_sub_cancel _ (θ a)]
    exact (X.gd.1 _ _).trans_lt (max_lt (m _ ((Th_value_map_eq h a).trans_le o)) ((h.2 a).1 o))
  · have := inertia_value_act_sub_lt m (a := θ a) (X.v.pos_iff.1 (by rw [Th_value_map_eq h]; exact (X.v.nonneg _).trans_lt o))
    rw [← sub_add_sub_cancel _ (X.T.af g (θ a))]
    exact (X.gd.1 _ _).trans_lt (max_lt (by rwa [X.v.map_sub, ← Th_value_map_eq h a]) o)
  · have := V.isNormal'
    obtain ⟨d, m, a, b⟩ := (tg p X).2 ⟨V.toOpenSubgroup ⊓ V.toOpenSubgroup.comap c.toMonoidHom h.1.2.1, Subgroup.normal_inf_normal V.toSubgroup (V.toSubgroup.comap c.toMonoidHom)⟩ (fun q => by
      change p ∣ (V.toSubgroup ⊓ V.toSubgroup.comap c.toMonoidHom).index at q
      rw [← Subgroup.relIndex_mul_index inf_le_right, Subgroup.inf_relIndex_right, Subgroup.index_comap_of_surjective _ c.surjective] at q
      exact o ((hp.out.dvd_mul.1 q).elim (·.trans (Subgroup.relIndex_dvd_index_of_normal _ _)) id)) |>.2 y
    have := mul_mem (mul_mem (show c (y * d⁻¹) ∈ V.toSubgroup from b) (GoodReductionTowerFrames.mem_tame_subgroup_of_mem_inertia o (Th_map_mul_inv_mem_inertia h m))) (inv_mem (show y * d⁻¹ ∈ V.toSubgroup from a))
    show _ ∈ V.toOpenSubgroup
    simpa [mul_assoc] using this
  · rintro a (⟨n, n0, e⟩ | ⟨k, rfl⟩)
    · by_cases a0 : a = 0
      · simp [a0]
      obtain ⟨b, f⟩ := Md_map_constant_eq_constant md h.1.1 a
      have q1 := Nat.one_lt_pow n0 hp.out.one_lt
      have e1 : a ^ (p ^ n - 1) = 1 := mul_right_cancel₀ a0 (by rw [pow_sub_one_mul (by omega), e, one_mul])
      have a1 := (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by omega)).1 ((norm_pow _ _).symm.trans (e1 ▸ norm_one))
      rw [f, (div_eq_one_iff_eq a0).1 (eq_one_of_pow_eq_one_of_norm_sub_one_lt₂ (z := b / a) (n := p ^ n - 1) (fun d => hp.out.not_dvd_one ((Nat.dvd_sub_iff_right q1.le (dvd_pow_self p n0)).1 d)) ?_ ?_)]
      · rw [div_pow, e1, div_one]
        exact inj (by rw [map_pow, ← f, ← map_pow, ← map_pow, e1, map_one, map_one])
      · rw [div_sub_one a0, norm_div, a1, div_one, ← X.gd.2.1, map_sub, ← f]
        exact (h.2 _).1 (by rw [X.gd.2.1, a1])
    · induction k with
      | zero => rw [show ζ 0 = 1 by simpa using (z 0).1, map_one, map_one]
      | succ k ih =>
        have y0 : algebraMap _ X.T.KK (ζ (k + 1)) ≠ 0 := (_root_.map_ne_zero _).2 ((z _).1.ne_zero (pow_ne_zero _ hp.out.ne_zero))
        rw [← (z k).2, map_pow, map_pow] at ih
        generalize algebraMap _ X.T.KK (ζ (k + 1)) = y at ih y0
        have e1 : (θ y / y) ^ p = 1 := by rw [div_pow, ih, div_self (pow_ne_zero _ y0)]
        obtain ⟨i, -, e⟩ := (z2.map_of_injective inj).eq_pow_of_pow_eq_one e1
        have s : ∀ j, (θ ^ j) y = (θ y / y) ^ j * y := fun j => by
          induction j with
          | zero => simp
          | succ j w => rw [pow_succ', RingAut.mul_apply, w, map_mul, map_pow, h.1.1 (θ y / y) (e ▸ pow_mem z1 i), pow_succ, mul_assoc, div_mul_cancel₀ _ y0]
        obtain ⟨j, o, w⟩ := h.1.2.2.2 y
        exact (div_eq_one_iff_eq y0).1 ((pow_eq_one_iff_of_coprime (hp.out.coprime_iff_not_dvd.2 o)).1 ⟨e1, mul_right_cancel₀ y0 (by rw [← s, w, one_mul])⟩)
  obtain ⟨π, m, π0, f, i, e⟩ := Md_exists_value_generator md (inv_mem (sub_mem z1 (one_mem _))) (inv_ne_zero (sub_ne_zero.2 ((z2.map_of_injective inj).ne_one hp.out.one_lt)))
  have e1 : X.v π ^ (i * (p - 1)) = p := by rw [pow_mul, ← e, map_inv₀, ← map_one (algebraMap (Qb p) X.T.KK), ← map_sub, X.gd.2.1, inv_pow, ← C.norm_prime_eq_norm_primitiveRoot_sub_one_pow z2, C.norm_natCast_prime_eq_inv₂, inv_inv]
  obtain ⟨s, e', o, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i) (by rintro rfl; exact hp.out.one_lt.ne (by simpa [eq_comm] using e1.symm)) p hp.out.ne_one
  have o' : ¬ p ∣ e' * (p - 1) := fun d => (hp.out.dvd_mul.1 d).elim o fun d => hp.out.not_dvd_one ((Nat.dvd_sub_iff_right hp.out.one_le dvd_rfl).1 d)
  refine ⟨_, o', dvd_mul_left _ _, fun b n b0 q => ?_⟩
  rw [mul_assoc] at e1
  generalize e' * (p - 1) = E at e1 o'
  have K : ∀ b b' : Qb p, b ≠ 0 → θ (algebraMap _ _ b) = algebraMap _ _ b' → (‖b' / b - 1‖ < 1 ↔ ∃ (k : ℕ) (u : ℤ), (‖b‖ ^ p ^ k) ^ E = (p : ℝ) ^ u) := fun b b' b0 t => by
    have b1 := norm_pos_iff.2 b0
    refine ⟨fun l => ?_, fun ⟨k, u, l⟩ => AbsoluteGenusZero.norm_sub_one_lt_one_of_pow_prime_pow₅ k ?_⟩
    · obtain ⟨k, a, w, r⟩ := (h.2 (algebraMap _ _ b)).2 (by rwa [t, ← map_sub, X.gd.2.1, X.gd.2.1, ← div_lt_one b1, ← norm_div, ← div_sub_one b0])
      rw [X.gd.2.1] at r
      obtain ⟨u, g⟩ := f a w (X.v.pos_iff.1 (r ▸ pow_pos b1 _))
      exact ⟨k + s, u, by rw [pow_add, pow_mul, r, g, ← pow_mul, ← e1, ← zpow_natCast, ← zpow_natCast, zpow_comm]⟩
    · have r : ‖b ^ p ^ k‖ = X.v ((π ^ p ^ s) ^ u) := (pow_left_inj₀ (norm_nonneg _) (X.v.nonneg _) (n := E) (by rintro rfl; simp at o')).1 (by
        rw [norm_pow, l, ← e1, map_zpow₀, map_pow, pow_mul, ← zpow_natCast _ E, ← zpow_natCast _ E, zpow_comm])
      have b2 := pow_ne_zero (p ^ k) b0
      have := (h.2 (algebraMap _ _ (b ^ p ^ k) / (π ^ p ^ s) ^ u)).1 (by rw [map_div₀, X.gd.2.1, ← r, div_self (norm_ne_zero_iff.2 b2)])
      rwa [map_div₀, h.1.1 _ (zpow_mem (pow_mem m _) u), ← sub_div, map_div₀, ← r, map_pow, map_pow, t, ← map_pow, ← map_pow, ← map_sub, X.gd.2.1, ← norm_div, ← div_sub_one b2, ← div_pow] at this
  obtain ⟨b', t⟩ := Md_map_constant_eq_constant md h.1.1 b
  have : RotatesByRootOfOrder X θ b n ↔ ∃ ω, IsPrimitiveRoot ω n ∧ ‖b' / b - ω‖ < 1 := ⟨fun ⟨_, ω, a, l⟩ => ⟨ω, inj (a.symm.trans t) ▸ l⟩, fun ⟨ω, l⟩ => ⟨b', ω, t, l⟩⟩
  rw [this, near_primitiveRoot_iff_norm_pow_sub_one_lt q]
  convert pow_eq_prime_zpow_iff_dvd_iff_exists_coprime (pow_pos (norm_pos_iff.2 b0) E) q using 3 with j k u
  · rw [div_pow, K _ (b' ^ j) (pow_ne_zero j b0) (by rw [map_pow, map_pow, t, map_pow])]
    simp only [norm_pow, ← pow_mul, mul_comm E]
  · simp only [← pow_mul, mul_left_comm E, mul_assoc]
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
