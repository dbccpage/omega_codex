import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Subgroup ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem abv_eq_and_abv_add_div_pow_sub_lt_one {F : Type} [Field F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {p q n M g : ℕ} (hp : p.Prime) (o : Odd (p ^ n)) (p1 : w p < 1) {μ ξ X δ c ϖ κ κ' : F} (x1 : w X = 1) (δ0 : δ ≠ 0) (ϖ0 : ϖ ≠ 0)
    (a : HasSameLeadingTerm₂ w (μ ^ p ^ (q + n)) (κ' * ((ϖ * X) ^ (M - g : ℤ) * (ϖ * δ) ^ p ^ q) ^ p ^ n)) (b : HasSameLeadingTerm₂ w (ξ ^ p ^ q) (κ * ((ϖ * X) ^ (-g : ℤ) * (ϖ * δ) ^ p ^ q))) (e : ϖ ^ (M * p ^ n) * κ' = -κ ^ p ^ n) (e' : c ^ p ^ q * ϖ ^ g = -κ * ϖ ^ p ^ q) :
    w μ = w (δ * c) ∧ w ξ = w (δ * c) ∧ w (((μ + ξ) / (δ * c)) ^ p ^ (q + n) * X ^ (g * p ^ n) - (X ^ (M * p ^ n) - 1)) < 1 := by
  have X0 : X ≠ 0 := w.pos_iff.1 (x1 ▸ one_pos)
  have κ0 := left_ne_zero_of_mul b.ne
  have c1 : c ^ p ^ q = -κ * ϖ ^ p ^ q / ϖ ^ g := eq_div_of_mul_eq (pow_ne_zero _ ϖ0) e'
  have c0 : δ * c ≠ 0 := mul_ne_zero δ0 fun z => by simp [z, hp.ne_zero, κ0, ϖ0] at e'
  have r : HasSameLeadingTerm₂ w _ _ := .rf (mul_ne_zero (pow_ne_zero (p ^ (q + n)) (inv_ne_zero c0)) (pow_ne_zero (g * p ^ n) X0))
  have A : HasSameLeadingTerm₂ w ((μ / (δ * c)) ^ p ^ (q + n) * X ^ (g * p ^ n)) (X ^ (M * p ^ n)) := by
    convert a.mul na r using 1
    · rw [div_eq_mul_inv, mul_pow, mul_assoc]
    rw [eq_div_of_mul_eq (pow_ne_zero _ ϖ0) ((mul_comm _ _).trans e), ← o.neg_pow, pow_add, pow_mul, pow_mul, pow_mul, pow_mul, ← div_pow, ← mul_pow, ← mul_pow, ← mul_pow, inv_pow, mul_pow δ, c1, zpow_sub₀ (mul_ne_zero ϖ0 X0)]
    congr 1
    simp only [zpow_natCast, mul_pow]; field_simp
  have B : HasSameLeadingTerm₂ w ((ξ / (δ * c)) ^ p ^ (q + n) * X ^ (g * p ^ n)) (-1) := by
    convert (b.pow na (p ^ n)).mul na r using 1
    · rw [div_eq_mul_inv, mul_pow, mul_assoc, pow_add, pow_mul ξ]
    rw [← o.neg_one_pow, pow_add, pow_mul, pow_mul, ← mul_pow, ← mul_pow, inv_pow, mul_pow δ, c1]
    congr 1
    simp only [zpow_neg, zpow_natCast, mul_pow]; field_simp
  have k : ∀ {x y}, HasSameLeadingTerm₂ w ((x / (δ * c)) ^ p ^ (q + n) * X ^ (g * p ^ n)) y → w y = 1 → w (x / (δ * c)) = 1 := fun h u => by
    have := (h.eq na).trans u
    rwa [map_mul, map_pow, map_pow, x1, one_pow, mul_one, pow_eq_one_iff_of_nonneg (w.nonneg _) (pow_ne_zero _ hp.ne_zero)] at this
  have A1 := k A (by simp [x1])
  have B1 := k B (by simp)
  have f := U.frobenius_absValue_add_pow_prime_pow_sub_le na hp (q + n) A1.le B1.le
  rw [map_div₀, div_eq_one_iff_eq (w.ne_zero c0)] at A1 B1
  refine ⟨A1, B1, ?_⟩
  replace f := f.trans_lt (show _ < (1 : ℝ) by simpa using p1)
  rw [← mul_one (w _), ← one_pow (g * p ^ n), ← x1, ← map_pow, ← map_mul, map_pow w X, x1, one_pow] at f
  convert et_alt na (et_alt na (A.trans_eq (show _ = 1 by simp [x1])) (B.trans_eq (by simp))) f using 2
  rw [add_div]; ring
theorem tendsto_nhdsLT_one_of_pow_mul_eq_one {p M : ℕ} (pp : p.Prime) (M0 : M ≠ 0) {R : ℝ} (R1 : 1 < R) {f : ℕ → ℝ} (f0 : ∀ i, 0 ≤ f i) (n1 : ∀ i, f i ^ (M * p ^ i) * R = 1) : Tendsto f atTop (𝓝[<] 1) := by
  have lt : ∀ i, f i < 1 := fun i => not_le.1 fun o => (one_lt_mul_of_le_of_lt (one_le_pow₀ o) R1).ne' (n1 i)
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a o => ?_, fun a o => .of_forall fun i => (lt i).trans o⟩, .of_forall lt⟩
  refine (((tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right a 0) (max_lt o one_pos)).mul_const R).eventually_lt_const (by simp : _ < (1 : ℝ))).mono fun i k => not_le.1 fun b => k.not_ge ?_
  rw [← n1 i]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one (f0 _) (lt i).le ((Nat.lt_pow_self pp.one_lt).le.trans (Nat.le_mul_of_pos_left _ M0.bot_lt))).trans (pow_le_pow_left₀ (f0 _) (b.trans (le_max_left _ _)) _)) (by positivity)
theorem hasSameLeadingTerm_mul_pow {F : Type} [Field F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {n q : ℕ} (n0 : n ≠ 0) {P μ y a b k k' t : F} (P0 : P ≠ 0) (h : HasSameLeadingTerm₂ w (μ ^ n) (y ^ (n - 1) * (b / P))) (r : HasSameLeadingTerm₂ w y (a / P))
    (u : HasSameLeadingTerm₂ w (a ^ q) (k * t)) (u' : HasSameLeadingTerm₂ w (b ^ q) (k' * t)) : HasSameLeadingTerm₂ w ((P * μ) ^ (q * n)) (k ^ (n - 1) * k' * t ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n0
  have := ((HasSameLeadingTerm₂.rf (w := w) (pow_ne_zero (m + 1) P0)).mul na (h.tr na ((r.pow na _).mul na (.rf (right_ne_zero_of_mul h.ne))))).pow na q
  rw [← mul_pow, ← pow_mul, mul_comm _ q, add_tsub_cancel_right, show P ^ (m + 1) * ((a / P) ^ m * (b / P)) = a ^ m * b by rw [div_pow, pow_succ]; field_simp, mul_pow (a ^ _), pow_right_comm] at this
  convert this.tr na ((u.pow na _).mul na u') using 1
  rw [add_tsub_cancel_right]; ring
theorem le_pow_four_mul_of_le_sq_mul {β a b c d e P : ℝ} (β1 : 1 < β) (w0 : 0 ≤ a) (i1 : b ≤ β ^ 2 * a) : (c < β * b → c ≤ β ^ 4 * a) ∧ (0 ≤ e → 0 < P → e * (P * d) ≤ β * b → c < β * d → e * c * P ≤ β ^ 4 * a) := by
  have β0 : 0 < β := by linarith
  exact ⟨fun h => by nlinarith [mul_le_mul_of_nonneg_left i1 β0.le, mul_nonneg (pow_pos β0 3).le w0], fun x y h k => by
    nlinarith [mul_le_mul_of_nonneg_left k.le (mul_nonneg x y.le), mul_le_mul_of_nonneg_left h β0.le, mul_le_mul_of_nonneg_left i1 (pow_pos β0 2).le]⟩
theorem sizedCircleLeadLemma_of_passageToBoundary (lu : SmoothLayersFormModPower) (dv : K.FormDivisionLemma) (mi : NormLiftsInCyclicLayer) (ri : PassageToBoundary) : SizedCircleLeadLemma := by
  intro q
  obtain ⟨c, c1, mi⟩ := mi q
  obtain ⟨β, β1, β2⟩ := ((((continuous_const_mul (max c 0)).comp (continuous_pow 4)).tendsto 1).eventually_lt_const (show _ < (1 : ℝ) by simpa using c1)).exists_gt
  refine ⟨β, β1, ?_⟩
  rintro p hp Y T v D ζ U s na cv z sm W dk iv rfl K O ξ C M g ρ s1 oU kO fr h v2 v1 ρ1 ρβ M0
  obtain ⟨r1, r2⟩ := ri p Y T v D ζ U s na cv z sm W dk iv
  choose xs κ h hL h1 h2 using h
  choose O' e kO' _ ke le using xs
  have pp := hp.out
  have q0 := pow_ne_zero C pp.ne_zero
  have vs : v s = 1 := le_antisymm sm.1.2.1 (by simpa [pp.ne_zero] using sm.1.2.2 0 (zero_mem _))
  let n : Fin 3 → ℤ := fun i => if i = 2 then -g else M - g
  let t i := algebraMap _ T.KK (κ i) * (s ^ n i * D s ^ p ^ C)
  have vt : ∀ i, v (t i) = ‖κ i‖ := fun i => by simp [t, cv, vs, s1]
  have t0 : ∀ i, t i ≠ 0 := fun i => v.pos_iff.1 (vt i ▸ (v.nonneg _).trans_lt (h2 i))
  have vh : ∀ i, v (h i) = 1 := fun i => by
    have a : W.valuation (h i) = 1 := by simpa using W.valuation.map_one_add_of_lt (h1 i)
    have b := dk.1.1 _ ((W.W.valuation_le_one_iff (h i)⁻¹).1 (by rw [map_inv₀]; exact (inv_eq_one.2 a).le))
    rw [map_inv₀, inv_le_one₀ (v.pos fun o => by simp [o] at a)] at b
    exact le_antisymm (dk.1.1 _ ((W.W.valuation_le_one_iff _).1 a.le)) b
  have th : ∀ i, κ i • (h i * s ^ n i * D s ^ p ^ C) = h i * t i := fun i => by rw [Algebra.smul_def]; ring
  have vk : ∀ i, v (ξ i) ^ p ^ C = ‖κ i‖ := fun i => by rw [← map_pow, HasSameLeadingTerm₂.eq na (b := h i * t i) (by rw [HasSameLeadingTerm₂, map_mul, vh, vt, one_mul, ← th]; exact h2 i), map_mul, vh, vt, one_mul]
  have x0 : ∀ i, 0 < v (ξ i) := fun i => v.pos fun o => t0 i (v.eq_zero.1 (by rw [vt, ← vk, o, map_zero, zero_pow q0]))
  have ls : ∀ O : OpenSubgroup Y.Q, O.toSubgroup ≤ U → ∃ s, IsSmoothWithCoordinate v D (fx _ T.af O) s := fun O h => ((lu p Y T v D ζ U _ na cv z sm).2.2.1 O h).1
  let A := O ⊓ (O' 0 ⊓ O' 1 ⊓ O' 2)
  have lA : ∀ i, A.toSubgroup ≤ (O' i).toSubgroup := fun i d m => by fin_cases i; exacts [m.2.1.1, m.2.1.2, m.2.2]
  obtain ⟨sA, hA⟩ := ls A fun d m => oU m.1
  have l := fun i => lead_comp_inclusion₂ na cv z (lA i) hA (le i ()).2
  simp only [one_mul] at l
  have v01 : v (ξ 0) < v (ξ 1) := v1 ▸ lt_mul_of_one_lt_left (x0 0) ρ1
  have zr : ∀ i ρ, v (ξ i) < ρ → IsLeadApproximation T v D ζ ((e i).comp (inclusion (lA i))) 0 ρ := fun i ρ h => ⟨(l i).1, (l i).2.mono fun m a y k => by simpa using et_alt na ((a y k).trans h) h⟩
  obtain ⟨j, hj⟩ := (dv p Y T v D ζ A _ na cv z hA _ _ (v (ξ 1)) (β * v (ξ 1)) (fun ρ h => ⟨zr 0 ρ (v01.trans h), zr 1 ρ h⟩) (x0 1) (lt_mul_of_one_lt_left (x0 1) β1)).exists
  let V : OpenSubgroup Y.Q := ⟨_, B.isOpen_Lk (l 0).1 j⟩ ⊓ ⟨_, B.isOpen_Lk (l 1).1 j⟩
  have lV : V.toSubgroup ≤ A.toSubgroup := fun d m => ((B.mem_Lk_iff _ j d).1 m.1).1
  have kA : K ≤ A.toSubgroup := fun d m => ⟨kO m, ⟨kO' 0 m, kO' 1 m⟩, kO' 2 m⟩
  have kz : ∀ i (d : A.toSubgroup), d.1 ∈ K → (e i).comp (inclusion (lA i)) d = 1 := fun i d m => (ke i).2.2 _ m
  have kV : K ≤ V.toSubgroup := fun d m => ⟨(B.mem_Lk_iff _ j d).2 ⟨kA m, by simp [kz 0 ⟨d, kA m⟩ m]⟩, (B.mem_Lk_iff _ j d).2 ⟨kA m, by simp [kz 1 ⟨d, kA m⟩ m]⟩⟩
  have VO : V ≤ O := fun d m => (lV m).1
  have VU : V.toSubgroup ≤ U := fun d m => oU (VO m)
  obtain ⟨s', hs'⟩ := ls V VU
  replace hj := hj V s' (fun d => ⟨fun m => ⟨⟨d, lV m⟩, rfl, ((B.mem_Lk_iff _ j d).1 m.1).2, ((B.mem_Lk_iff _ j d).1 m.2).2⟩, by rintro ⟨o, rfl, a, b⟩; exact ⟨(B.mem_Lk_iff _ j _).2 ⟨o.2, a⟩, (B.mem_Lk_iff _ j _).2 ⟨o.2, b⟩⟩⟩) hs'
  replace l := fun i => lead_comp_inclusion₂ na cv z lV hs' (l i)
  obtain ⟨f, fc, e0⟩ := g2_div (l 0).1 j fun d => ((B.mem_Lk_iff _ j _).1 d.2.1).2
  obtain ⟨f', fc', e1⟩ := g2_div (l 1).1 j fun d => ((B.mem_Lk_iff _ j _).1 d.2.2).2
  obtain ⟨on, N, H', kN, NH, HV, fk, kl, on'⟩ := fr V VO kV
  have kf : ∀ {f : V.toSubgroup →* Multiplicative ℤ_[p]} {i}, Continuous f → f ^ p ^ j = ((e i).comp (inclusion (lA i))).comp (inclusion lV) → ClassKillsSubgroup N f := fun {f i} c o => kl f ⟨kV, c, fun d m =>
    (mul_eq_zero.1 ((toAdd_pow_prime_pow_apply f j d).symm.trans (by rw [o]; exact kz i _ m))).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 pp.ne_zero))⟩
  obtain ⟨sH, hH⟩ := ls H' fun d m => VU (HV m)
  have d0 := v.pos hs'.2.2.2.1
  choose ρ' ρ2 ρ3 using fun i => (r2 V VU).2 _ _ _ (l i)
  have mx : ∀ i, max (ρ' i) (v (ξ i) / β) < v (ξ i) := fun i => max_lt (ρ2 i) (div_lt_self (x0 i) β1)
  have m0 : ∀ i, 0 < max (ρ' i) (v (ξ i) / β) := fun i => lt_max_of_lt_right (div_pos (x0 i) (by linarith))
  have R := ((r2 H' fun d m => VU (HV m)).1 (fr H' (HV.trans VO) (kN.trans NH)).1 _ hH _ (lt_add_one _)).and (((r2 V VU).1 on _ hs' _ (lt_mul_of_one_lt_left d0 β1)).and (eventually_all.2 fun i => (ρ3 i).and
    (((r1 (ξ i)).1 _ (lt_mul_of_one_lt_left (x0 i) β1)).and (((r1 (ξ i)⁻¹).1 _ (by rw [map_inv₀]; exact inv_strictAnti₀ (m0 i) (mx i))).and (((r1 (h i - 1)).2 (sub_mem (hL i) (one_mem _)) (h1 i)).and
      ((r1 ((ξ i ^ p ^ C - h i * t i) / t i)).1 1 (by rw [map_div₀, gt_iff_lt, div_lt_one (v.pos (t0 i)), vt, ← th]; exact h2 i)))))))
  have k0 : ∀ i, κ i ≠ 0 := fun i o => t0 i (by simp [t, o])
  choose ϖ hϖ using fun i => IsAlgClosed.exists_pow_nat_eq (-κ 2 ^ p ^ i / (κ 0 ^ (p ^ i - 1) * κ 1)) (n := M * p ^ i) (by have := pp.pos; positivity)
  have n1 : ∀ i, ‖ϖ i‖ ^ (M * p ^ i) * ρ ^ p ^ C = 1 := fun i => by
    have := (x0 0).ne'
    rw [← norm_pow, hϖ, norm_div, norm_neg, norm_mul, norm_pow, norm_pow, ← vk, ← vk, ← vk, v1, v2, mul_pow, ← pow_sub_one_mul (pow_ne_zero i pp.ne_zero) (v (ξ 0) ^ p ^ C)]
    field_simp
  have td := tendsto_nhdsLT_one_of_pow_mul_eq_one pp M0 (one_lt_pow₀ ρ1 q0) (fun i => norm_nonneg _) n1
  have vp := absoluteValue_prime_pos_le_half cv
  filter_upwards [td.eventually R, eventually_pow_mul_lt (v := v) (vp.2.trans_lt two_inv_lt_one) (p ^ j * D s') (div_pos (x0 0) (mul_pos (one_pos.trans β1) (one_pos.trans β1)))] with i Ri big
  have ϖ0 : ϖ i ≠ 0 := fun o => by simpa [o, M0, pp.ne_zero] using n1 i
  obtain ⟨c', hc⟩ := IsAlgClosed.exists_pow_nat_eq (-κ 2 * ϖ i ^ p ^ C / ϖ i ^ g) q0.bot_lt
  rw [eq_div_iff (pow_ne_zero _ ϖ0)] at hc
  refine ⟨ϖ i, c', n1 i, by simpa [← vk, v2, mul_pow] using congrArg norm hc, fun w X ck hX => ?_⟩
  obtain ⟨⟨a1, -⟩, -, s'', a2, a3⟩ := And.intro (Ri.1 _ w rfl ck) (Ri.2.1 _ w rfl ck)
  choose b1 b2 b3 b4 b5 using Ri.2.2
  obtain ⟨nw, cw, -⟩ := id ck
  have cw' := fun c => (cw c).1
  have wp : w p = v p := (s0_nat cw' p).trans (s0_nat cv p).symm
  have P0 := pow_pos vp.1 j
  have pj : (p : T.KK) ^ j ≠ 0 := pow_ne_zero _ (v.pos_iff.1 vp.1)
  have g3 : ∀ i, max (ρ' i) (v (ξ i) / β) < w (ξ i) := fun i => by
    have := b3 i _ w rfl ck
    rwa [map_inv₀, inv_lt_inv₀ (w.pos (v.pos_iff.1 (x0 i))) (m0 i)] at this
  have g1 := fun i => lead_mono_radius (b1 i _ w rfl ck) ((le_max_left _ _).trans (g3 i).le)
  have g2 : ∀ i, v (ξ i) < w (ξ i) * β := fun i => (div_lt_iff₀ (by linarith)).1 ((le_max_right _ _).trans_lt (g3 i))
  have g4 : ∀ i, HasSameLeadingTerm₂ w (ξ i ^ p ^ C) (t i) := fun i => by
    have := et_alt nw (b5 i _ w rfl ck) (b4 i _ w rfl ck)
    rwa [show (ξ i ^ p ^ C - h i * t i) / t i + (h i - 1) = (ξ i ^ p ^ C - t i) / t i by have := t0 i; field_simp; ring, map_div₀, div_lt_one (w.pos (t0 i))] at this
  have dn : ∀ {f : V.toSubgroup →* Multiplicative ℤ_[p]} {x}, IsLeadApproximation T w D ζ (f ^ p ^ j) x (w x) → IsLeadApproximation T w D ζ f (x / p ^ j) (w (x / p ^ j)) := fun {f x} o => (lead_pow_prime_pow_iff cw' z j).1 (by rwa [← map_pow, ← map_mul, mul_div_cancel₀ _ pj])
  obtain ⟨y, ky⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z V f fc i
  have u0 := g2 0
  have u1 := g2 1
  have u2 := b2 0 _ w rfl ck
  have u3 := b2 1 _ w rfl ck
  have w0 := w.nonneg (ξ 0)
  have ry : HasSameLeadingTerm₂ w (p ^ i * D y / y) (ξ 0 / p ^ j) := (leadApproximation_restrict_subgroup nw cw' z lu le_rfl a2 (dn (e0 ▸ g1 0)) (w.pos (div_ne_zero (v.pos_iff.1 (x0 0)) pj))).1 _ i y a2 (by
    rw [map_mul, map_mul, map_pow, map_pow, lt_div_iff₀ (by positivity)] at big
    rw [map_mul, map_div₀, map_pow, map_pow, wp, lt_div_iff₀ P0]
    have := mul_lt_mul_of_pos_left a3 (mul_pos (mul_pos (pow_pos vp.1 i) P0) (one_pos.trans β1))
    exact lt_of_mul_lt_mul_right (a := β) (by linarith) (by linarith)) ky
  obtain ⟨S, S1, S2⟩ := g2_op fc i
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have := S.quotient_finite_of_isOpen S1
  have := finiteIndex_of_finite_quotient (H := S)
  have cb : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ β ^ 4 * b → c * a ≤ b := fun {a b} x y o => (mul_le_mul (le_max_left c 0) o x (le_max_right _ _)).trans (by rw [← mul_assoc]; exact mul_le_of_le_one_left y β2.le)
  have β0 : 0 < β := by linarith
  have i1 : v (ξ 1) ≤ β ^ 2 * w (ξ 0) := by rw [v1, sq, mul_assoc, mul_comm β (w _)]; exact mul_le_mul ρβ u0.le (x0 0).le β0.le
  obtain ⟨ρ'', x1, x2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ p ^ i = w (p ^ i * D y / y) ^ (p ^ i - 1) * w (ξ 1 / p ^ j) := by
    have := mul_pos (pow_pos (ry.eq nw ▸ w.pos ry.ne) (p ^ i - 1)) (w.pos (div_ne_zero (v.pos_iff.1 (x0 1)) pj))
    exact ⟨_, Real.rpow_pos_of_pos this _, Real.rpow_inv_natCast_pow this.le (pow_ne_zero _ pp.ne_zero)⟩
  obtain ⟨-, -, -, e', μ, -, -, k1, k2, k3⟩ := mi p Y T w D ζ V s'' nw cw' z a2 rfl N i f' _ _ _ ρ'' S y ((tower_mem_fixedField_iff T _ _).2 fun d m => (g2_kf z ky ⟨d, HV (NH m)⟩).2 (by simp [(kf fc e0).2.2 ⟨d, HV (NH m)⟩ m])) fk (pow_mem_fixedField_of_kummerRoot z ky) rfl
    (fun d => (S2 d).trans (g2_kf z ky d).symm) (kf fc' e1) (dn (e1 ▸ g1 1)) le_rfl (cb (w.nonneg _) (w.nonneg _) (by
      rw [ry.eq nw, map_div₀, map_div₀, ← mul_div_assoc]; exact div_le_div_of_nonneg_right ((le_pow_four_mul_of_le_sq_mul (d := 0) (e := 0) (P := 0) β1 w0 i1).1 u3) (w.nonneg _))) (cb (w.nonneg _) (w.nonneg _) (by
      rw [ry.eq nw, map_div₀, map_div₀, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (w.nonneg _)
      exact (u2.trans (mul_lt_mul_of_pos_left (v01.trans u1) β0)).le.trans (by rw [mul_comm (w _), ← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ β1.le (by norm_num)) (w.nonneg _)))) (by
      rw [mul_assoc]
      refine cb (by positivity) (w.nonneg _) ?_
      rw [map_mul, map_pow] at hj
      rw [ry.eq nw, map_div₀, map_pow, wp, ← mul_div_assoc, le_div_iff₀ P0]
      exact (le_pow_four_mul_of_le_sq_mul β1 w0 i1).2 (norm_nonneg _) P0 hj a3) x1 x2
  have rμ : HasSameLeadingTerm₂ w (μ ^ p ^ i) ((p ^ i * D y / y) ^ (p ^ i - 1) * (ξ 1 / p ^ j)) := k3.trans_eq (by rw [x2, map_mul, map_pow])
  obtain rfl : ρ'' = w μ := (pow_left_inj₀ x1.le (w.nonneg _) (pow_ne_zero i pp.ne_zero)).1 (by rw [x2, ← map_pow w μ, rμ.eq nw, map_mul, map_pow])
  subst hX
  have dX : D X ≠ 0 := fun o => by simp [o] at s1
  obtain ⟨y1, y2, y3⟩ := abv_eq_and_abv_add_div_pow_sub_lt_one nw (μ := p ^ j * μ) (ξ := ξ 2) (X := X) (M := M) (c := algebraMap _ _ c') (κ' := algebraMap _ _ (κ 0 ^ (p ^ i - 1) * κ 1)) pp (pp.odd_of_ne_two Y.odd).pow (wp ▸ vp.2.trans_lt two_inv_lt_one)
    (by simpa [Algebra.smul_def, cw', ϖ0] using (cw 0).2) dX ((map_ne_zero (algebraMap (Qb p) T.KK)).2 ϖ0) (by
      simpa only [t, n, Derivation.map_smul, ← Algebra.smul_def (ϖ i), map_mul, map_pow, Fin.reduceEq, if_false, pow_add] using hasSameLeadingTerm_mul_pow nw (pow_ne_zero i pp.ne_zero) pj rμ ry (g4 0) (g4 1)) (by simpa only [t, n, if_true, Derivation.map_smul, ← Algebra.smul_def (ϖ i)] using g4 2) (by rw [← map_pow, hϖ, ← map_mul, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (k0 0)) (k0 1)), map_neg, map_pow])
    (by simpa using congrArg (algebraMap _ T.KK) hc)
  let H : OpenSubgroup Y.Q := ⟨S.map V.toSubgroup.subtype, V.isOpen.isOpenMap_subtype_val _ S1⟩
  have lH : H.toSubgroup ≤ V.toSubgroup := map_subtype_le _
  obtain ⟨⟨I, I1, I2, -⟩, -, I3, -⟩ := lu p Y T w D ζ V _ nw cw' z a2
  obtain ⟨s₃, h₃⟩ := (I3 H lH).1
  have L := w_sc (w_ad nw cw' z h₃ (lead_mono_radius ((lead_pow_prime_pow_iff (O := H) cw' z j).2 k2) (by rw [← map_pow, ← map_mul, y1])) (lead_mono_radius (lead_comp_inclusion₂ nw cw' z lH h₃ (g1 2)) y2.le)) (inv_ne_zero dX)
  refine ⟨H, fun d m => VO (lH m), _, _, ⟨kN.trans k1.1, L.1, fun d m => ?_⟩, fun U' g τ kτ b => I1 ▸ on' I I2 (I1 ▸ a1) (H ⊓ ⟨_, B.isOpen_Lk kτ.2.1 b⟩) (fun d m => ⟨k1.1 m, (B.mem_Lk_iff _ b d).2 ⟨g (VO (HV (NH m))), ?_⟩⟩) fun d m => lH m.1, ?_, y3⟩
  · rw [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.pow_apply, k1.2.2 d (kN m), one_pow, one_pow, one_mul]; exact kz 2 _ m
  · rw [show τ ⟨d, _⟩ = 1 from (kl (τ.comp (inclusion fun d m => g (VO m))) ⟨kV, kτ.2.1.comp (continuous_subtype_val.subtype_mk _), fun d m => kτ.2.2 _ m⟩).2.2 ⟨d, HV (NH m)⟩ m]; simp
  have c0 : algebraMap _ T.KK c' ≠ 0 := right_ne_zero_of_mul (w.pos_iff.1 (y2 ▸ (m0 2).trans (g3 2)))
  convert L using 1
  · rw [Algebra.smul_def]; field_simp
  · rw [← map_mul, inv_mul_cancel_left₀ dX, cw']
theorem cuspidalCircleLeadLemma_of_sized (h : SizedCircleLeadLemma) : CuspidalCircleLeadLemma := fun q => (h q).imp fun _ k => ⟨k.1, fun p _ Y T v D ζ U s na cv z sm W dk iv e K O ξ C M g ρ a b c d f h i j l m => (k.2 p Y T v D ζ U s na cv z sm W dk iv e K O ξ C M g ρ a b c d f h i j l m).mono
  fun _ ⟨x, y, n, o, r⟩ => ⟨x, y, n, o, fun w X t u => let ⟨H, a, e, μ, c, d, f⟩ := r w X t u; ⟨H, a, e, μ, c, d U b, f⟩⟩⟩
end ProPGrothendieck.CurveTowers.W
