import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField Polynomial ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_add_mul_of_mem_adjoin_pair {k F : Type} [Field k] [Field F] [Algebra k F] {x y s : F} (h : y ^ 2 ∈ k⟮x⟯) (m : s ∈ adjoin k {x, y}) : ∃ A ∈ k⟮x⟯, ∃ B ∈ k⟮x⟯, s = A + B * y := by
  induction m using adjoin_induction with
  | mem z o =>
    obtain rfl | rfl := o
    exacts [⟨_, mem_adjoin_simple_self k _, 0, zero_mem _, by simp⟩, ⟨0, zero_mem _, 1, one_mem _, by simp⟩]
  | algebraMap c => exact ⟨_, _root_.algebraMap_mem _ c, 0, zero_mem _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨A, a1, B, a2, rfl⟩ := a
    obtain ⟨C, b1, E, b2, rfl⟩ := b
    exact ⟨_, add_mem a1 b1, _, add_mem a2 b2, by ring⟩
  | mul _ _ _ _ a b =>
    obtain ⟨A, a1, B, a2, rfl⟩ := a
    obtain ⟨C, b1, E, b2, rfl⟩ := b
    exact ⟨_, add_mem (mul_mem a1 b1) (mul_mem (mul_mem a2 b2) h), _, add_mem (mul_mem a1 b2) (mul_mem a2 b1), by ring⟩
  | inv _ _ a =>
    obtain ⟨A, a1, B, a2, rfl⟩ := a
    by_cases n : A - B * y = 0
    · exact ⟨_, inv_mem (add_mem a1 a1), 0, zero_mem _, by rw [← sub_eq_zero.1 n]; simp⟩
    have N := sub_mem (pow_mem a1 2) (mul_mem (pow_mem a2 2) h)
    refine ⟨_, div_mem a1 N, _, div_mem (neg_mem a2) N, ?_⟩
    rw [div_mul_eq_mul_div, ← add_div, show A ^ 2 - B ^ 2 * y ^ 2 = (A - B * y) * (A + B * y) by ring, neg_mul, ← sub_eq_add_neg, div_mul_cancel_left₀ n]
theorem elliptic_first_statement_holds : W.BestShiftCoordinate := by
  intro p hp F _ _ v D L p2 na vc s f x y sm on ad
  have s0 := (s0_holds p F v D L p2 na vc s sm).2
  obtain ⟨⟨sL, s1, -⟩, vg, -, d0, db⟩ := id sm
  have σ0 := v.pos d0
  have le : ∀ {a b : F} {r}, v a ≤ r → v b ≤ r → v (a + b) ≤ r := fun a b => (na _ _).trans (max_le a b)
  have lt : ∀ {a b : F} {r}, v a < r → v b < r → v (a + b) < r := fun a b => (na _ _).trans_lt (max_lt a b)
  have xL : ∀ c, x - algebraMap (Qb p) F c ∈ L := fun c => sub_mem (ad ▸ subset_adjoin _ _ (by simp)) (_root_.algebraMap_mem _ c)
  have ev : ∀ {K : Type} [Field K] {g : Cubic K} {u w : K}, LiesOnCubicCurve g u w → w ^ 2 = u ^ 3 + g.b * u ^ 2 + g.c * u + g.d := fun h => by simp [h.2.2, Cubic.toPoly, h.1]
  have ey : y ^ 2 = x ^ 3 + algebraMap _ F f.b * x ^ 2 + algebraMap _ F f.c * x + algebraMap _ F f.d := ev on
  obtain ⟨a, ha⟩ : ∃ a, v (D s) ≤ v (D x / (x - algebraMap (Qb p) F a)) := by
    by_contra! n
    have m : ∀ a b : F, v (D a / a) < v (D s) → v (D b / b) < v (D s) → v (D (a * b) / (a * b)) < v (D s) := fun a b i j => by
      by_cases o : a * b = 0
      · simpa [o] using σ0
      have := left_ne_zero_of_mul o
      have := right_ne_zero_of_mul o
      rw [show D (a * b) / (a * b) = D a / a + D b / b by rw [D.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring]
      exact lt i j
    have q : ∀ r : (Qb p)[X], v (D (aeval x r) / aeval x r) < v (D s) := fun r => by
      refine Submonoid.closure_induction (motive := fun r _ => v (D (aeval x r) / aeval x r) < v (D s)) ?_ (by simpa using σ0) (fun a b _ _ i j => map_mul (aeval x) a b ▸ m _ _ i j) (IsAlgClosed.splits r)
      rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · simpa using σ0
      · simpa using n (-c)
    have k : ∀ a ∈ (Qb p)⟮x⟯, ∀ M, 0 < M → v a ≤ M → v (D a / D s) < M := fun a o M M0 l => by
      by_cases z : a = 0
      · simpa [z] using M0
      have : v (D a / a) < v (D s) := by
        obtain ⟨r, t, rfl⟩ := (mem_adjoin_simple_iff _ _).1 o
        have t0 := (div_ne_zero_iff.1 z).2
        rw [div_eq_mul_inv (aeval x r)]
        refine m _ _ (q r) ?_
        rw [show D (aeval x t)⁻¹ / (aeval x t)⁻¹ = -(D (aeval x t) / aeval x t) by rw [D.leibniz_inv, smul_eq_mul]; field_simp, v.map_neg]
        exact q t
      rw [map_div₀, div_lt_comm₀ (v.pos z) σ0, ← map_div₀] at this
      exact this.trans_le l
    have xm := mem_adjoin_simple_self (Qb p) x
    have ym : y ^ 2 ∈ (Qb p)⟮x⟯ := ey ▸ add_mem (add_mem (add_mem (pow_mem xm 3) (mul_mem (_root_.algebraMap_mem _ _) (pow_mem xm 2))) (mul_mem (_root_.algebraMap_mem _ _) xm)) (_root_.algebraMap_mem _ _)
    obtain ⟨β, b1, γ, c1, e⟩ : ∃ β ∈ (Qb p)⟮x⟯, ∃ γ ∈ (Qb p)⟮x⟯, γ = s * s + β * s := by
      obtain ⟨A, a1, B, a2, rfl⟩ := exists_add_mul_of_mem_adjoin_pair ym (ad.ge sL)
      exact ⟨_, neg_mem (add_mem a1 a1), _, sub_mem (mul_mem (pow_mem a2 2) ym) (pow_mem a1 2), by ring⟩
    have v2 : v 2 = 1 := by
      rw [← map_ofNat (algebraMap (Qb p) F), vc, ← map_ofNat (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 p2)
    obtain ⟨M, hM⟩ : ∃ M, M = max 1 (max (v β) (v γ)) := ⟨_, rfl⟩
    have M0 : 0 < M := hM ▸ lt_max_of_lt_left one_pos
    have ms : ∀ {a}, v a < M → v (a * s) < M := fun o => (v.map_mul _ _).trans_lt ((mul_le_of_le_one_right (v.nonneg _) s1).trans_lt o)
    have k1 := (v.map_neg _).trans_lt (k β b1 M M0 (by simp [hM]))
    have k2 := lt (k γ c1 M M0 (by simp [hM])) (ms k1)
    rw [show D γ / D s + -(D β / D s) * s = s + s + β by rw [e, map_add, D.leibniz, D.leibniz]; simp only [smul_eq_mul]; field_simp; ring] at k2
    have k3 := lt (((map_div₀ v _ _).trans_le ((div_le_iff₀ σ0).2 (db _ (add_mem (add_mem sL sL) (ad.le (adjoin.mono _ _ _ (by simp) b1)))).2)).trans_lt k2) k1
    rw [show D (s + s + β) / D s + -(D β / D s) = 2 by rw [map_add, map_add]; field_simp; ring, v2] at k3
    have k4 := (v.map_neg _).trans_lt (s1.trans_lt k3)
    have k5 : v β < M := by simpa [add_assoc] using lt k4 (lt k4 k2)
    exact (hM.trans_lt (max_lt k3 (max_lt k5 (e ▸ lt (ms (s1.trans_lt k3)) (ms k5))))).false
  have a0 : x - algebraMap (Qb p) F a ≠ 0 := fun o => σ0.not_ge (by simpa [o] using ha)
  obtain ⟨b, hb⟩ : ∃ b : Qb p, ‖b‖ = v (x - algebraMap (Qb p) F a) := by
    obtain ⟨N, ϖ, -, i, -, j⟩ := vg {⟨_, xL a⟩}
    obtain ⟨n, e⟩ := (j _ (i _ (Finset.mem_singleton_self _))).1 a0
    exact ⟨ϖ ^ n, (norm_zpow _ _).trans e.symm⟩
  have b0 : 0 < ‖b‖ := hb ▸ v.pos a0
  rw [map_div₀, le_div_iff₀' (v.pos a0), ← hb] at ha
  have up : ∀ c, v (D x) ≤ v (x - algebraMap (Qb p) F c) * v (D s) := fun c => by simpa using (db _ (xL c)).2
  have mn : ∀ c, ‖b‖ ≤ v (x - algebraMap (Qb p) F c) := fun c => le_of_mul_le_mul_right (ha.trans (up c)) σ0
  have vs : ∀ z, v (b⁻¹ • z) = v z / ‖b‖ := fun z => by rw [Algebra.smul_def, map_mul, vc, norm_inv, div_eq_inv_mul]
  obtain ⟨-, r1, r2⟩ := s0 _ (L.smul_mem (xL a) (x := b⁻¹))
  refine ⟨a, b, r2 ((r1 (by rw [vs, ← hb, div_self b0.ne'])).2 ?_), mn, fun B u w B1 x1 f1 f2 f3 o => ?_⟩
  · rw [D.map_smul, vs, map_sub, D.map_algebraMap, sub_zero, le_antisymm (hb ▸ up a) ha, mul_div_cancel_left₀ _ b0.ne']
  have ew := congrArg (algebraMap _ F) (ev o)
  simp only [map_add, map_mul, map_pow] at ew
  have bd : ∀ {z t : F} {R}, t ^ 2 = z ^ 3 + algebraMap _ F f.b * z ^ 2 + algebraMap _ F f.c * z + algebraMap _ F f.d → B ≤ R → v z ≤ R → v t ≤ R ^ 2 := fun {z t R} e l i => by
    have R1 := B1.trans l
    have R0 := zero_le_one.trans R1
    have g : ∀ (c : Qb p) n, n ≤ 3 → ‖c‖ ≤ B → v (algebraMap _ F c * z ^ n) ≤ (R ^ 2) ^ 2 := fun c n j q => by
      rw [map_mul, map_pow, vc, ← pow_mul]
      exact (mul_le_mul (q.trans l) (pow_le_pow_left₀ (v.nonneg _) i n) (by positivity) R0).trans (pow_succ' R n ▸ pow_le_pow_right₀ R1 (by omega))
    refine (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [← map_pow, e]
    exact le (le (le (by simpa using g 1 3 le_rfl (by simpa)) (g _ 2 (by omega) f1)) (by simpa using g _ 1 (by omega) f2)) (by simpa using g _ 0 (by omega) f3)
  have y1 := bd ey le_rfl x1
  have n0 := b0.trans_le (mn u)
  have b1 : ‖b‖ ≤ B := (mn 0).trans (by simpa using x1)
  rcases le_or_gt (v (algebraMap _ F u)) B with l | l
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, ph, map_div₀, div_mul_eq_mul_div, div_le_iff₀ n0]
    exact mul_le_mul (le y1 (bd ew le_rfl l)) (mn u) b0.le (by positivity)
  have w1 := bd ew l.le le_rfl
  refine ⟨-w / u, ?_⟩
  rw [map_div₀, map_neg]
  generalize algebraMap _ F u = U at *
  generalize algebraMap _ F w = Z at *
  have U0 : 0 < v U := by linarith
  have := v.ne_zero_iff.1 U0.ne'
  have := v.ne_zero_iff.1 n0.ne'
  have ge : v U ≤ v (x - U) := not_lt.1 fun o => by simpa using lt (x1.trans_lt l) ((v.map_neg _).trans_lt o)
  rw [show ph x y U Z - -Z / U = (y * U + x * Z) / (U * (x - U)) by rw [ph]; field_simp; ring, sq, map_div₀, map_mul]
  refine mul_le_mul ((div_le_iff₀ (by positivity)).2 ((le (r := B * v U ^ 2) ?_ ?_).trans ?_)) b1 b0.le (by linarith)
  · rw [map_mul, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (y1.trans (by nlinarith)) U0.le
  · rw [map_mul]
    exact mul_le_mul x1 w1 (v.nonneg _) (by linarith)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ge U0.le) (by linarith)
end ProPGrothendieck.CurveTowers.U
