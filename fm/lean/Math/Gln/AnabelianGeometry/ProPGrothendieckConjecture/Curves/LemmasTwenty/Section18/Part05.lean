import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part07
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.R
open IntermediateField Polynomial ProPGrothendieck.CurveTowers.R ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {x y : Qb p} {r : ℝ}
theorem exists_teichmuller_prime_pow_root (h : PadicElementCondition x) (e : ℕ) : ∃ s, PadicElementCondition s ∧ s ^ p ^ e = x := by
  obtain ⟨n, n0, o⟩ := h
  have : ∀ i, x ^ p ^ (n * i) = x := fun i => by
    induction i with
    | zero => simp
    | succ i k => rw [mul_add_one, pow_add, pow_mul, k, o]
  exact ⟨x ^ p ^ (n * e - e), ⟨n, n0, by rw [pow_right_comm, o]⟩, by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left e n0.bot_lt), this]⟩
theorem valuation_ge_one_add_pow_prime_pow_sub (h : ValuationAtLeast₂ x 0) (k : ValuationAtLeast₂ y 0) (e : ℕ) : ValuationAtLeast₂ ((x + y) ^ p ^ e - x ^ p ^ e - y ^ p ^ e) 1 := by simpa using Vg_add_pow_pow_sub h k e
theorem valuation_ge_one_sum_pow_prime_pow_sub {f : ℕ → Qb p} (e n : ℕ) (h : ∀ i < n, ValuationAtLeast₂ (f i) 0) : ValuationAtLeast₂ ((∑ i ∈ Finset.range n, f i) ^ p ^ e - ∑ i ∈ Finset.range n, f i ^ p ^ e) 1 := by
  induction n with
  | zero => simpa [hp.out.ne_zero] using cl_z 1
  | succ n i =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    convert cl_add (i fun j o => h j (by omega)) (valuation_ge_one_add_pow_prime_pow_sub (cl_sum (t := Finset.range n) fun j o => h j (by have := Finset.mem_range.1 o; omega)) (h n (by omega)) e) using 1
    ring
theorem vg_sub_of_vg_pow_prime_pow_sub (h : ValuationAtLeast₂ x 0) (k : ValuationAtLeast₂ y 0) (e : ℕ) (o : ValuationAtLeast₂ (x ^ p ^ e - y ^ p ^ e) r) (l : r ≤ 1) : ValuationAtLeast₂ (x - y) (r / p ^ e) := by
  have := cl_p (p := p)
  refine cl_root (NeZero.ne (p ^ e)) ?_
  convert cl_sub o (cl_mono (valuation_ge_one_add_pow_prime_pow_sub (cl_sub h k) k e) l) using 1
  · rw [sub_add_cancel]; ring
  · push_cast; field
theorem valuation_ge_pow_sub_pow (h : ValuationAtLeast₂ x 0) (k : ValuationAtLeast₂ y 0) (o : ValuationAtLeast₂ (x - y) r) (n : ℕ) : ValuationAtLeast₂ (x ^ n - y ^ n) r := by
  rw [← geom_sum₂_mul]
  simpa using cl_mul (cl_sum (r := 0) fun j _ => by simpa using cl_mul (cl_pow h j) (cl_pow k (n - 1 - j))) o
theorem exists_mul_eq_one_add_prime_mul {n : ℕ} (h : ¬ p ∣ n) : ∃ a b : ℕ, n * a = 1 + p * b := by
  obtain ⟨b, hb⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun (e : n = 0) => h (e ▸ dvd_zero p)))).1 (Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.2 h).symm).symm
  rw [← mul_pow_sub_one (Nat.totient_pos.2 hp.out.pos).ne'] at hb
  exact ⟨_, b, hb⟩
variable {K : IntermediateField ℚ_[p] (Qb p)} {E : ℕ} {ϖ : Qb p} (ba : Ba K E ϖ) {F F₁ : IntermediateField K (Qb p)} {l : ℝ}
include ba
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem not_norm_pow_div_pow_sub_one_lt_of_tame (df : HasSmallDifferent K E F₁ l) (le : F₁ ≤ F) {d A : ℕ} (rk : Module.finrank K F = Module.finrank K F₁ * d) (pd : ¬ p ∣ d * A) (l1 : l < 1) {u} (m : u ∈ F) : ¬ ‖ϖ ^ A / u ^ p - 1‖ < (p : ℝ) ^ (-l) := fun h => by
  obtain ⟨l0, key⟩ := nonneg_and_not_norm_div_pow_sub_one_lt ba df
  have := df.1
  have r0 := cl_ps (p := p) (-l)
  have r1 : (p : ℝ) ^ (-l) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos cl_p.le (by linarith)
  have e : Module.finrank F₁ (extendScalars le) = d := by
    rw [← finrank_bot_mul_relfinrank le, relfinrank_eq_finrank_of_le le] at rk
    exact mul_left_cancel₀ (Module.finrank_pos (R := K) (M := F₁)).ne' rk
  have : FiniteDimensional F₁ (extendScalars le) := Module.finite_of_finrank_pos (e ▸ Nat.pos_of_ne_zero fun o => pd (by simp [o]))
  have wF : ϖ ∈ F₁ := F₁.algebraMap_mem ⟨ϖ, ba.2.2.2.1⟩
  have a5 : ∏ σ : extendScalars le →ₐ[F₁] Qb p, σ (algebraMap F₁ _ ⟨ϖ, wF⟩ ^ A / ⟨u, m⟩ ^ p) ∈ caN p r0 r1 := prod_mem fun σ _ => by
    show ‖_ - 1‖ < _
    rw [← map_one σ, ← map_sub]
    exact (norm_algHom_apply_eq (F := F) ⟨σ.toRingHom, fun c => σ.commutes (algebraMap K F₁ c)⟩ _).trans_lt h
  simp only [map_div₀, map_pow, AlgHom.commutes, Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ, AlgHom.card, e, ← Algebra.norm_eq_prod_embeddings] at a5
  obtain ⟨a, b, hb⟩ := exists_mul_eq_one_add_prime_mul pd
  generalize Algebra.norm F₁ (⟨u, m⟩ : extendScalars le) = v at a5
  refine key l1 _ (div_mem (pow_mem v.2 a) (pow_mem wF b)) (lt_of_eq_of_lt (congrArg (‖· - 1‖) ?_) (pow_mem a5 a))
  show _ = ((ϖ ^ d) ^ A / v.1 ^ p) ^ a
  rw [div_pow ((ϖ ^ d) ^ A), ← pow_mul ϖ d, ← pow_mul ϖ (d * A), hb, div_pow, div_div_eq_mul_div]; ring
variable [FiniteDimensional K F]
theorem exists_nearest_prime_power {U} (m : U ∈ F) (h : ∀ a ∈ F, (p : ℝ) ^ (-l) ≤ ‖U - a ^ p‖) : ∃ a ∈ F, ∀ a' ∈ F, ‖U - a ^ p‖ ≤ ‖U - a' ^ p‖ := by
  obtain ⟨-, E0, -, -, -, w2⟩ := ba
  have p1 := cl_p (p := p)
  have n0 := Module.finrank_pos (R := K) (M := F)
  set b : ℝ := p ^ (-(1 / (E * Module.finrank K F) : ℝ)) with hb
  have b0 : 0 < b := by positivity
  have b1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 (by positivity))
  have hK : ∀ a ∈ K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = b ^ (Module.finrank K F * k) := fun a m o => (w2 a m o).imp fun k e => e.trans (by
    rw [hb, ← Real.rpow_mul_intCast (by positivity)]; congr 1; push_cast; field_simp)
  have v : ∀ a ∈ F, ∃ k : ℤ, ‖U - a ^ p‖ = b ^ k := fun a o => exists_norm_eq_zpow_of_finrank b0 hK ⟨_, sub_mem m (pow_mem o p)⟩ fun e => ((cl_ps _).trans_le (h a o)).ne' (norm_eq_zero.2 (congrArg Subtype.val e))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (cl_ps (p := p) (-l)) b1
  obtain ⟨k, ⟨a, o, e⟩, g⟩ := Int.exists_greatest_of_bdd (P := fun k => ∃ a ∈ F, ‖U - a ^ p‖ = b ^ k) ⟨N, fun k ⟨a, o, e⟩ =>
    ((zpow_lt_zpow_iff_right_of_lt_one₀ b0 b1).1 ((zpow_natCast b N).trans_lt (hN.trans_le ((h a o).trans_eq e)))).le⟩ ((v 0 (zero_mem F)).imp fun _ e => ⟨0, zero_mem F, e⟩)
  refine ⟨a, o, fun c q => ?_⟩
  obtain ⟨j, f⟩ := v c q
  rw [e, f]
  exact zpow_le_zpow_right_of_le_one₀ b0 b1.le (g j ⟨c, q, f⟩)
theorem exists_norm_sub_pow_lt_of_coprime_first_exponent {U} (m : U ∈ F) {μ δ : ℝ} (u : HasValuationEq U μ) (μ0 : 0 < μ) (μ1 : μ ≤ l) (d : 0 < δ) (d1 : δ ≤ 1) {J : Finset ℕ} {s : ℕ → Qb p} {n : ℕ → ℕ} {j} (jJ : j ∈ J) (ts : ∀ i ∈ J, PadicElementCondition (s i)) (s0 : s j ≠ 0)
    (pn : ¬ p ∣ n j) (lt : ∀ i ∈ J, i ≠ j → n j < n i) (bd : n j * l < δ) (O : ∑ i ∈ J, s i * U ^ n i ∈ clO F 1 ba.1 d d1) : ∃ a ∈ F, ‖U - a ^ p‖ < (p : ℝ) ^ (-l) := by
  by_contra! h
  have p0 := hp.out.ne_zero
  have n1 : n j ≠ 0 := fun o => pn (o ▸ dvd_zero p)
  have n2 : (1 : ℝ) ≤ n j := by exact_mod_cast n1.bot_lt
  have U0 := cl_ne u
  obtain ⟨a, o, mn, c⟩ : ∃ a ∈ F, (∀ a' ∈ F, ‖U - a ^ p‖ ≤ ‖U - a' ^ p‖) ∧ (a = 0 ∨ ‖a ^ p - U‖ < ‖U‖) := by
    obtain ⟨a, o, mn⟩ := exists_nearest_prime_power ba m h
    obtain e | e := (mn 0 (zero_mem F)).eq_or_lt
    · exact ⟨0, zero_mem F, e ▸ mn, .inl rfl⟩
    · exact ⟨a, o, mn, .inr (by simpa [p0, norm_sub_rev] using e)⟩
  obtain ⟨ε, e⟩ := cl_ex (norm_pos_iff.1 ((cl_ps _).trans_le (h a o)))
  have e1 : ε ≤ l := neg_le_neg_iff.1 ((Real.rpow_le_rpow_left_iff cl_p).1 ((h a o).trans_eq e))
  have va : ValuationAtLeast₂ (a ^ p) μ := c.elim (fun c => by simpa [c, p0] using cl_z μ) fun c => ((norm_eq_of_norm_sub_lt_norm₃ c).trans u).le
  have a0 : ValuationAtLeast₂ a 0 := cl_root p0 (cl_mono va (by simpa using μ0.le))
  have e0 : μ ≤ ε := cl_le (cl_sub u.le va) e
  suffices ∃ c ∈ F, HasValuationEq (c ^ p) ε by
    obtain ⟨c, q, f⟩ := this
    obtain ⟨N, t, t1, t2, t3⟩ := exists_teichmuller_rootOfUnity_near (x := (U - a ^ p) / c ^ p) (by rw [norm_div, e, f, div_self (cl_ps _).ne'])
    obtain ⟨t, t4, rfl⟩ := exists_teichmuller_prime_pow_root (Te_of_pow_eq_one t1 t2) 1
    rw [pow_one, div_sub' (cl_ne f), norm_div, div_lt_one (norm_pos_iff.2 (cl_ne f)), f, ← e] at t3
    have g := cl_lt (valuation_ge_one_add_pow_prime_pow_sub a0 (y := c * t) (by simpa using cl_mul (cl_root p0 (cl_mono f.le (by linarith))) (cl_te' t4)) 1) e (by nlinarith)
    refine (mn (a + c * t) (add_mem o (mul_mem q (F.algebraMap_mem ⟨t, ba.2.2.1 t t4⟩)))).not_gt (lt_of_eq_of_lt (congrArg norm ?_) (padicAlgCl_norm_sub_le_max.trans_lt (max_lt t3 g)))
    rw [pow_one]; ring
  have r0 : ValuationAtLeast₂ (a ^ p / U) 0 := by simpa [div_eq_mul_inv] using cl_mul va (cl_inv u).le
  have G : HasValuationEq (∑ i ∈ Finset.range (n j), (a ^ p / U) ^ i) 0 := by
    obtain rfl | c := c
    · simp [p0, n1, cl_e0]
    obtain ⟨r, r1, r2⟩ : ∃ r > 0, ValuationAtLeast₂ (a ^ p / U - 1) r := ⟨ε - μ, sub_pos.2 (lt_of_le_of_ne e0 fun q => c.ne (by rw [norm_sub_rev, e, u, q])), by
      convert cl_mul (cl_neg e.le) (cl_inv u).le using 1
      · field
      skip⟩
    refine cl_near (hasValuationEq_natCast_zero_of_not_dvd pn) (r := r) ?_ r1
    convert cl_sum (t := Finset.range (n j)) fun i _ => valuation_ge_pow_sub_pow r0 (cl_0.2 norm_one.le) r2 i using 1
    simp
  have q : ∀ i, s i * U ^ n i - s i * (a ^ p ^ 1) ^ n i = s i * U ^ n i * (∑ k ∈ Finset.range (n i), (a ^ p / U) ^ k) * ((U - a ^ p) * U⁻¹) := fun i => by
    rw [← div_eq_mul_inv, sub_div, div_self U0, mul_assoc (s i * _), geom_sum_mul_neg, div_pow, pow_one]
    field
  obtain ⟨-, y, ym, W⟩ := sub_mem O (sum_mem (t := J) fun i k => mul_mem (show s i ∈ clO F 1 ba.1 d d1 from ⟨cl_te' (ts i k), cl_Pt ba.2.2.1 (ts i k) _⟩)
    (pow_mem (show a ^ p ^ 1 ∈ clO F 1 ba.1 d d1 from ⟨by simpa using cl_pow a0 p, nearPower_pow_prime_pow o le_rfl _⟩) (n i)))
  rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ jJ] at W
  simp only [q] at W
  replace W := cl_neg W
  rw [neg_sub, pow_one] at W
  have w := cl_near (a := y ^ p) (cl_near (Ve_mul (Ve_mul (Ve_mul (hasValuationEq_zero_of_padicElementCondition (ts j jJ) s0) (cl_epow u (n j))) G) (Ve_mul e (cl_inv u))) (r := n j * μ + ε) (by
    rw [add_sub_cancel_right]
    refine cl_sum fun i k => cl_mono (cl_mul (cl_mul (cl_mul (cl_te' (ts i (Finset.mem_of_mem_erase k))) (cl_pow u.le (n i))) (cl_sum (r := 0) fun k _ => by simpa using cl_pow r0 k)) (Ve_mul e (cl_inv u)).le) ?_
    have : (n j + 1 : ℝ) ≤ n i := by exact_mod_cast lt i (Finset.mem_of_mem_erase k) (Finset.ne_of_mem_erase k)
    nlinarith) (by linarith)) W (by nlinarith)
  obtain rfl | c := c
  · obtain rfl : ε = μ := le_antisymm (cl_le (by simpa [p0, ValuationAtLeast₂] using e.le) u) e0
    obtain ⟨α, β, k⟩ := exists_mul_eq_one_add_prime_mul pn
    refine ⟨y ^ α / U ^ β, div_mem (pow_mem ym _) (pow_mem m _), ?_⟩
    convert Ve_mul (cl_epow w α) (cl_inv (cl_epow u (β * p))) using 1
    · ring
    · have : (n j * α : ℝ) = 1 + p * β := by exact_mod_cast k
      push_cast; linear_combination -ε * this
  · have v : HasValuationEq (a ^ p) μ := (norm_eq_of_norm_sub_lt_norm₃ c).trans u
    refine ⟨y * a / a ^ n j, div_mem (mul_mem ym o) (pow_mem o _), ?_⟩
    convert Ve_mul (Ve_mul w v) (cl_inv (cl_epow v (n j))) using 1 <;> ring
omit ba [FiniteDimensional K F] hp in
theorem curveStatement_holds : NP := by
  intro p hp K E ϖ F₁ F d f f' A i κ T l l' γ ω w g χ t ba df le rk pd tω ω0 wm gm l0 vw vg g1 g2 vχ ht κT tκ nκ fi b1 b2 y ym vy
  have := df.1
  have : FiniteDimensional K F := Module.finite_of_finrank_pos (rk ▸ mul_pos Module.finrank_pos (Nat.pos_of_ne_zero fun o => pd (by simp [o])))
  have p1 := cl_p (p := p)
  have tK : ∀ {a}, PadicElementCondition a → a ∈ F := fun t => F.algebraMap_mem ⟨_, ba.2.2.1 _ t⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt fi
  have κ0 : 0 ≤ κ * l := by positivity
  have q1 : (1 : ℝ) ≤ p ^ (f + f') := one_le_pow₀ p1.le
  have b3 : (κ + 1) * l < l' / p ^ (f + f') := by
    rw [lt_div_iff₀' (by positivity), ← mul_assoc]
    refine lt_of_le_of_lt ?_ b1
    gcongr
    exact p1.le
  have b4 : 0 < l' := lt_of_le_of_lt (by positivity) b1
  have b5 := div_le_self b4.le q1
  obtain ⟨a, ha⟩ := ((hp.out.odd_of_ne_two ba.1).pow (n := f + f' + j + 1)).add_one.two_dvd
  have vu := cl_near (a := ω + w) (hasValuationEq_zero_of_padicElementCondition tω ω0) (by simpa [ValuationAtLeast₂] using vw.le) l0
  have u0 := cl_ne vu
  have one : HasValuationEq (1 : Qb p) 0 := cl_e0.2 norm_one
  obtain ⟨h, hm, V, hV, v1⟩ : ∃ h ∈ F, ∃ V, V = ϖ ^ (A * a) * h ^ p ∧ ValuationAtLeast₂ (V ^ p ^ f - (ω + w)) γ := by
    refine ⟨(g ^ a / (ω + w)) ^ p ^ (f' + j), pow_mem (div_mem (pow_mem gm _) (add_mem (tK tω) wm)) _, _, rfl, ?_⟩
    convert cl_mul (valuation_ge_pow_sub_pow (cl_near one vg (by linarith)).le one.le vg a) vu.le using 1
    · rw [mul_pow, ← pow_mul (_ / _), ← pow_mul (_ / _), show p ^ (f' + j) * p * p ^ f = p ^ (f + f' + j + 1) by ring, div_pow _ (_ ^ 2), ← pow_mul (ω + w) 2, ← ha, pow_succ (ω + w), div_pow]
      generalize p ^ (f + f' + j + 1) = Q
      generalize ω + w = u at u0
      field
    · simp
  have v2 : HasValuationEq V 0 := hasValuationEq_of_pow (NeZero.ne (p ^ f)) (by simpa using cl_near vu v1 (by linarith))
  obtain ⟨ω, t1, rfl⟩ := exists_teichmuller_prime_pow_root tω f
  obtain ⟨U, rfl⟩ : ∃ U, V = U + ω := ⟨V - ω, by simp⟩
  have Um : U ∈ F := by simpa [← hV] using sub_mem (mul_mem (pow_mem (show ϖ ∈ F from F.algebraMap_mem ⟨ϖ, ba.2.2.2.1⟩) (A * a)) (pow_mem hm p)) (tK t1)
  have U0 : ValuationAtLeast₂ U 0 := by simpa using cl_sub v2.le (cl_te' t1)
  have U1 : ValuationAtLeast₂ (U ^ p ^ f - w) γ := by convert cl_sub v1 (cl_mono (valuation_ge_one_add_pow_prime_pow_sub U0 (cl_te' t1) f) (by linarith)) using 1; ring
  have U2 : HasValuationEq U (l / p ^ f) := hasValuationEq_of_pow (NeZero.ne (p ^ f)) (by convert cl_near vw U1 (by linarith) using 1; push_cast; field)
  choose! s s1 s2 using fun m (o : m ≤ T) => exists_teichmuller_prime_pow_root (ht m o).1 (f + f')
  have w0 := cl_mono vw.le l0.le
  have z0 : ∀ m < T + 1, ValuationAtLeast₂ (s m * U ^ (m / p ^ f')) 0 := fun m o => by simpa using cl_mul (cl_te' (s1 m (by omega))) (cl_pow U0 _)
  have c1 : ValuationAtLeast₂ (χ.eval w - ∑ m ∈ Finset.range (T + 1), (s m * U ^ (m / p ^ f')) ^ p ^ (f + f')) γ := by
    rw [eval_eq_sum_range' (n := T + 1 + χ.natDegree) (by omega), Finset.sum_range_add, add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine cl_add (cl_sum fun m o => ?_) (cl_sum fun m _ => cl_mono (cl_mul (cl_0.2 (vχ _)) (cl_pow vw.le _)) (by push_cast; nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]))
    replace o : m ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 o)
    have k := cl_mul (ht m o).2.1 (cl_pow w0 m)
    rw [mul_zero, add_zero] at k
    rw [mul_pow, s2 m o]
    by_cases z : t m = 0
    · simpa [z] using k
    rw [← pow_mul, pow_add, mul_left_comm, Nat.div_mul_cancel ((ht m o).2.2 z), pow_mul]
    convert cl_sub k (zero_add γ ▸ cl_mul (cl_te' (ht m o).1) (valuation_ge_pow_sub_pow (by simpa using cl_pow U0 (p ^ f)) w0 U1 m)) using 1
    ring
  have y1 := cl_near one vy b4
  have y0 : y ^ p ^ (f + f' + j + 1) ≠ 0 := fun o => cl_ne y1 (by rw [o, div_zero])
  have y2 : ValuationAtLeast₂ (y ^ p ^ (f + f' + j + 1)) 0 := by
    rw [cl_e0, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 y0)] at y1
    exact y1.ge.trans (cl_ev (fun m => cl_0.2 (vχ m)) w0)
  have S0 := cl_sum fun m o => z0 m (Finset.mem_range.1 o)
  have c2 := vg_sub_of_vg_pow_prime_pow_sub S0 (y := y ^ p ^ (j + 1)) (by simpa using cl_pow (cl_root (a := y) (r := 0) (NeZero.ne (p ^ (f + f' + j + 1))) (by simpa only [mul_zero] using y2)) (p ^ (j + 1))) (f + f') (r := l') (by
    convert cl_add (cl_sub (cl_mono (valuation_ge_one_sum_pow_prime_pow_sub (f + f') _ z0) (by linarith)) (cl_mono c1 (by linarith))) (add_zero l' ▸ cl_mul vy y2) using 1
    rw [sub_mul, div_mul_cancel₀ _ y0, ← pow_mul, ← pow_add, add_comm (j + 1)]
    ring) (by linarith)
  let J := (Finset.range (T + 1)).filter fun m => t m ≠ 0 ∧ ¬ p ^ (f' + 1) ∣ m
  have hJ : ∀ {m}, m ∈ J → m ≤ T ∧ t m ≠ 0 ∧ ¬ p ^ (f' + 1) ∣ m := fun o => ⟨Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 o).1), (Finset.mem_filter.1 o).2⟩
  have κJ : κ ∈ J := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), tκ, nκ⟩
  obtain ⟨k, kJ, mk⟩ := J.exists_min_image id ⟨κ, κJ⟩
  have dv : ∀ {m}, m ∈ J → p ^ f' ∣ m := fun o => (ht _ (hJ o).1).2.2 (hJ o).2.1
  have d0 : 0 < l' / p ^ (f + f') := by positivity
  have d1 : l' / p ^ (f + f') ≤ 1 := by linarith
  obtain ⟨c, cm, c3⟩ := exists_norm_sub_pow_lt_of_coprime_first_exponent ba Um U2 (by positivity) (div_le_self l0.le (one_le_pow₀ p1.le)) d0 d1 (s := s) (n := (· / p ^ f')) kJ (fun m o => s1 m (hJ o).1)
    (fun o => (hJ kJ).2.1 (by rw [← s2 k (hJ kJ).1, o, zero_pow (NeZero.ne _)])) (fun o => (hJ kJ).2.2 (pow_succ p f' ▸ (Nat.dvd_div_iff_mul_dvd (dv kJ)).1 o))
    (fun m o n => Nat.div_lt_div_of_lt_of_dvd (dv o) (lt_of_le_of_ne (mk m o) n.symm)) (by
      have : ((k / p ^ f' : ℕ) : ℝ) ≤ κ := by exact_mod_cast (Nat.div_le_self _ _).trans (mk κ κJ)
      nlinarith) (by
      refine Set.mem_of_eq_of_mem (eq_sub_of_add_eq (Finset.sum_filter_add_sum_filter_not _ _ _)) ((clO F 1 ba.1 d0 d1).sub_mem ⟨S0, nearPower_of_valuation_ge_sub (nearPower_pow_prime_pow ym (by omega) _) c2⟩ (sum_mem fun m o => ?_))
      obtain ⟨o, n⟩ := Finset.mem_filter.1 o
      replace o : m ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 o)
      by_cases z : t m = 0
      · rw [pow_eq_zero_iff (NeZero.ne _) |>.1 ((s2 m o).trans z), zero_mul]; exact zero_mem _
      obtain ⟨e, rfl⟩ := not_not.1 (not_and.1 n z)
      rw [show p ^ (f' + 1) * e / p ^ f' = p ^ 1 * e by rw [pow_add, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)], pow_mul U]
      exact (clO F 1 ba.1 d0 d1).mul_mem ⟨cl_te' (s1 _ o), cl_Pt ba.2.2.1 (s1 _ o) _⟩ ((clO F 1 ba.1 d0 d1).pow_mem ⟨by simpa using cl_pow U0 p, nearPower_pow_prime_pow Um le_rfl _⟩ _))
  obtain ⟨ω, t2, rfl⟩ := exists_teichmuller_prime_pow_root t1 1
  have c4 : ValuationAtLeast₂ c 0 := cl_root hp.out.ne_zero (by simpa using cl_sub U0 (cl_mono c3.le l0.le))
  have c5 : ‖U + ω ^ p ^ 1 - (c + ω) ^ p‖ < (p : ℝ) ^ (-l) := lt_of_eq_of_lt (congrArg norm (by rw [pow_one]; ring))
    (padicAlgCl_norm_sub_le_max.trans_lt (max_lt c3 ((cl_lt (valuation_ge_one_add_pow_prime_pow_sub c4 (cl_te' t2) 1) vw (by linarith)).trans_eq vw)))
  have c6 := cl_near (a := (c + ω) ^ p) v2 (by simpa only [neg_sub] using cl_neg c5.le) l0
  refine not_norm_pow_div_pow_sub_one_lt_of_tame ba df le rk (A := A * a) (fun o => ?_) (by linarith) (div_mem (add_mem cm (tK t2)) hm) ?_
  · rw [← mul_assoc, hp.out.dvd_mul, or_iff_right pd] at o
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_pow_self p (by omega))).1 (ha ▸ o.mul_left 2)))
  · rw [div_pow, div_div_eq_mul_div, ← hV]
    exact norm_div_sub_one_lt_of_norm_sub_lt (by rwa [cl_e0.1 c6, mul_one])
omit ba [FiniteDimensional K F] hp in
theorem ramification_statement_holds : NP := curveStatement_holds
end ProPGrothendieck.CurveTowers.T.R
