import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial IsUltrametricDist
open ProPGrothendieck.CurveTowers.O (norm_eq_of_norm_sub_lt_norm₂ padicComplex_norm_sub_le_max₄)
open ProPGrothendieck.CurveTowers.C (c6_add c6_tr c6_le exists_unique_zero_of_limit)
open AbsoluteGrothendieck.L0 (Qb)
theorem d6_of : LayersAreSmooth → OrdinaryKummerFormExists → OrdinaryDiscs → OrdinaryDiscPointsLemma → SheetsOfOneRadius → RemovalOfPoles → OrdinaryKummerRootsExist → OrdinaryDiscEquivariance → C2 → C3 → D6 := by
  intro _ _ _ pt _ mx ky _ _ c3 p _ Y T v D x h1 h2 h3 h4 h5 ζ O₀ gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm N P O l j b c₀ k₀ n m' d E u U r K ϖ β Ψ R a cl le jb uu UU sv ba od pk md hn hj es ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le jb
  obtain ⟨g1, ⟨M, M0, g2⟩, g3, g4⟩ := norm_eval_sub_le_max_of_isOrdinaryFormApproximation pt mx ky c3 p Y T v D x h1 h2 h3 h4 h5 ζ O₀ gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm O l j k u U cl uu UU
  obtain ⟨c1, c3⟩ := c3 p Y T v D x h1 h2 h3 h4 h5 ζ O₀ gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm
  obtain ⟨-, -, -, u4, -⟩ := (c3 j uu.1).2 u uu
  obtain ⟨-, -, -, U4, U5, -⟩ := (c3 _ UU.1).2 U UU
  have q0 := fun ω h => (r1_holds p K E ϖ ⊤ _ m' d β _ _ _ ba ⟨inferInstance, fun _ => ⟨0, by simp⟩⟩ (md ω h)).2
  have q1 := fun ω h => (q0 ω h).1
  have q2 := fun ω h => (q0 ω h).2
  obtain ⟨c0, cg, -, -, y0, -, -, hβ, nE, -⟩ := md 1 (one_pow _)
  have bb : ∀ ρ : Qb p, ‖ρ‖ < 1 → ‖β * Ψ.eval ρ‖ = ‖β‖ := fun ρ h => by
    have := r1_unit (fun i => (cg i).2.2.2) y0 h
    rw [C_1, one_mul] at this
    rw [norm_mul, this, mul_one]
  have ku : ‖(k₀ : Qb p)‖ = 1 := by rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 pk)]
  have ev : ∀ ρ, ((X ^ p ^ c₀) ^ k₀ + (C β * Ψ) ^ k₀).eval ρ = (ρ ^ p ^ c₀) ^ k₀ + (β * Ψ.eval ρ) ^ k₀ := fun ρ => by simp
  have ew : ∀ ω ρ, (X ^ p ^ c₀ + C β * (C ω * Ψ)).eval ρ = ρ ^ p ^ c₀ + ω * (β * Ψ.eval ρ) := fun ω ρ => by simp [mul_left_comm]
  clear q0
  obtain ⟨r₀, r0, es⟩ := es
  have hp : p.Prime := Fact.out
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.one_lt
  have p0 : (0 : ℝ) < p := zero_lt_one.trans p1
  have e0 : (0 : ℝ) < E := Nat.cast_pos.2 (Nat.pos_of_ne_zero ba.2.1)
  have m1 : (m' / E : ℝ) < 1 := (div_lt_one e0).2 (Nat.cast_lt.2 (by omega))
  have m0 : (0 : ℝ) ≤ m' / E := by positivity
  have b1 : (1 : ℝ) < p ^ (j + k) := one_lt_pow₀ p1 UU.1
  have b2 : (1 : ℝ) < p ^ c₀ := one_lt_pow₀ p1 c0
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (pow_pos hp.pos (j + k))
  have π1 : ‖π‖ = (p : ℝ) ^ (-(1 / p ^ (j + k)) : ℝ) := (pow_left_inj₀ (norm_nonneg _) (by positivity) (pow_ne_zero (j + k) hp.ne_zero)).1 (by
    rw [← norm_pow, hπ, padicComplex_norm_prime₄, ← Real.rpow_mul_natCast p0.le, ← Real.rpow_neg_one]; congr 1; push_cast; field_simp)
  have π2 : ∀ (i : ℕ) (e : ℝ), e = i → (p : ℝ) ^ (-(e / p ^ (j + k))) = ‖π‖ ^ i := fun i e h => by rw [π1, h, ← Real.rpow_mul_natCast p0.le]; congr 1; ring
  have π3 : 0 < ‖π‖ := by rw [π1]; positivity
  have π4 : ‖π‖ < 1 := π1 ▸ Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 (by positivity))
  have mo : ∀ {i i' : ℕ}, i ≤ i' → ‖π‖ ^ i' ≤ ‖π‖ ^ i := pow_le_pow_of_le_one π3.le π4.le
  have π5 : ∀ t, ‖π‖ ^ (n + 2) ≤ t → (p : ℝ)⁻¹ ≤ t ^ p ^ k := fun t h => by
    refine .trans ?_ (pow_le_pow_left₀ (by positivity) h _)
    rw [← padicComplex_norm_prime₄, ← hπ, norm_pow, ← pow_mul, pow_add]
    exact mo (Nat.mul_le_mul_right _ (by nlinarith [hp.pos]))
  unfold HasValuationEq at hβ
  rw [Nat.add_sub_cancel_left] at es ha
  rw [mul_div_assoc (k₀ : ℝ)] at es
  generalize (m' / E : ℝ) = μ at *
  rw [mul_div_right_comm, ← lt_div_iff₀ (by positivity)] at hn
  have w1 : ‖π‖ ^ n < (p : ℝ) ^ (-(μ / (p ^ c₀ - 1))) := π2 n n rfl ▸ (Real.rpow_lt_rpow_left_iff p1).2 (neg_lt_neg hn)
  have w2 : ‖π‖ ^ n ≤ (p : ℝ) ^ (-(μ / p ^ c₀)) := w1.le.trans ((Real.rpow_le_rpow_left_iff p1).2 (neg_le_neg (div_le_div_of_nonneg_left m0 (by linarith) (by linarith))))
  have w3 : (‖π‖ ^ n) ^ (p ^ c₀ - 1) < ‖β‖ := (pow_lt_pow_left₀ w1 (by positivity) (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow c0 hp.one_lt))).trans_eq (by
    rw [hβ, ← Real.rpow_mul_natCast p0.le, Nat.cast_pred (pow_pos hp.pos _), Nat.cast_pow, neg_mul, div_mul_cancel₀ _ (by linarith)])
  have w4 : ‖(p : Qb p)‖ < ‖β‖ := by rw [hβ, ← PadicComplex.norm_extends, PadicComplex.coe_natCast, padicComplex_norm_prime₄, ← Real.rpow_neg_one, Real.rpow_lt_rpow_left_iff p1]; linarith
  have B0 : 0 < ‖β‖ := by rw [hβ]; positivity
  have B1 : 0 < ‖β‖ ^ k₀ := pow_pos B0 _
  have hk : (p : ℝ) ^ (-(k₀ * μ)) = ‖β‖ ^ k₀ := by rw [hβ, ← Real.rpow_mul_natCast p0.le]; congr 1; ring
  replace q2 := fun ω o ρ h => q2 ω o ρ ((n + 3) / p ^ (j + k)) h (hn.trans_le (by gcongr; linarith))
  simp only [ValuationAtLeast₂, HasValuationEq, neg_add, Real.rpow_add p0, π2 (n + 3) (n + 3) (by simp), hk, ev, ew, ← hβ] at es q1 q2
  have aN : ∀ z w, a z w ↔ IsOrdinaryPointOver T v x W z ∧ ∀ ρ, IsOrdinaryCoordinateRoot T k u z ρ → ‖ρ - w‖ ≤ ‖π‖ ^ (n + 1) := fun z w => by rw [ha, ← π2 (n + 1) (n + 1) (by simp)]; rfl
  unfold HasOrdinarySheetsOfRadius at sv
  rw [π2 n n rfl] at sv
  clear ha π1 π2 hβ
  have ex : ∀ z, ∃ ρ, IsOrdinaryCoordinateRoot T k u z ρ := fun z => by
    obtain ⟨c, e⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (z u - 1) (inv_pos.2 p0)
    obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.pos k)
    rw [dist_eq_norm'] at e
    exact ⟨ρ, .trans_eq' e.le (congrArg (‖· - _‖) (map_pow (algebraMap (Qb p) ℂ_[p]) _ _))⟩
  have ρ1 : ∀ z ρ, IsOrdinaryPointOver T v x W z → IsOrdinaryCoordinateRoot T k u z ρ → ‖ρ‖ < 1 := fun z ρ h i => by
    have := (c6_add (i.trans (le_max_left _ _)) (le_max_right _ _)).trans_lt (max_lt (inv_lt_one_of_one_lt₀ p1) ((u4 _).2 ⟨z, h, rfl⟩))
    rwa [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.ne_zero), PadicComplex.norm_extends] at this
  have U1 : ∀ z, IsOrdinaryPointOver T v x W z → ‖z U‖ = 1 := fun z h => norm_one (α := ℂ_[p]) ▸ norm_eq_of_norm_sub_lt_norm₂ (by simpa using (U4 _).2 ⟨z, h, rfl⟩)
  have LE : ∀ {z z' ρ ρ' t}, IsOrdinaryPointOver T v x W z → IsOrdinaryPointOver T v x W z' → IsOrdinaryCoordinateRoot T k u z ρ → IsOrdinaryCoordinateRoot T k u z' ρ' → ‖π‖ ^ (n + 2) ≤ t → (‖ρ - ρ'‖ ≤ t ↔ ‖z U - z' U‖ ≤ t) := fun {z z' ρ ρ' t} h h' i i' e => by
    have t0 := (pow_pos π3 _).le.trans e
    rw [c6_le (U1 z h).le (U1 z' h').le t0 (π5 t e) (by rw [sub_self, norm_zero]; positivity), (g1 z h).2 z' h', ← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub]
    exact c6_le (by simpa using (ρ1 _ _ h i).le) (by simpa using (ρ1 _ _ h' i').le) t0 (π5 t e) (le_of_eq_of_le (congrArg norm (by simp only [PadicComplex.coe_eq]; ring)) ((padicComplex_norm_sub_le_max₄ _ _).trans (max_le i i')))
  have tr : ∀ {x y z : Qb p} {t}, ‖x - z‖ ≤ t → ‖y - z‖ ≤ t → ‖x - y‖ ≤ t := fun a b => by simpa using (r1_sub _ _).trans (max_le a b)
  have ex' : ∀ r > 0, ∃ a, IsOrdinaryFormApproximation T v D x ζ W s l a r ∧ IsOrdinaryFormApproximation T v D x ζ W s l a r₀ := fun r h => (g3 _ (lt_min h r0)).imp fun a i =>
    ⟨⟨i.1, i.2.1, cl, i.2.2.2.mono fun _ o y w => (o y w).trans_le (min_le_left _ _)⟩, i.1, i.2.1, cl, i.2.2.2.mono fun _ o y w => (o y w).trans_le (min_le_right _ _)⟩
  simp only [aN]
  refine ⟨fun z h ze => ?_, fun ω hω w hw => ?_⟩
  · obtain ⟨ρ, i⟩ := ex z
    obtain ⟨a, a1, a2⟩ := ex' (‖β‖ ^ k₀ * ‖π‖ ^ (n + 3)) (by positivity)
    have a3 := ((g1 z h).1 a a1.1).trans_le (ze.2.2.1 a _ a1)
    obtain ⟨e1, e2⟩ := es a z ρ a2 h i
    obtain ⟨γ, γ1, e1⟩ := e1 (by_contra fun e => (e2 e).not_ge (a3.trans (mul_le_of_le_one_right B1.le (pow_le_one₀ π3.le π4.le))))
    have := c6_add ((norm_sub_rev _ _).trans_le e1) a3
    rw [norm_mul, γ1, one_mul, PadicComplex.norm_extends] at this
    have b3 := bb ρ (ρ1 z ρ h i)
    obtain ⟨ω, hω, e3⟩ := exists_rootOfUnity_norm_add_mul_lt_of_odd od (this.trans_lt (by rw [b3]; exact mul_lt_of_lt_one_right B1 (pow_lt_one₀ π3.le π4 (n + 2).succ_ne_zero)))
    have e4 := norm_pow_add_pow_mul_eq_of_odd od ku hω e3
    rw [b3] at e4
    obtain ⟨w, ⟨hw, e⟩, -⟩ := q2 ω hω ρ (ρ1 z ρ h i) (le_of_mul_le_mul_left (e4.ge.trans ((mul_le_mul_of_nonneg_right this B0.le).trans_eq (by ring))) B1)
    exact ⟨ω, hω, w, hw, h, fun ρ' i' => tr ((LE h h i' i (mo (by omega))).2 (by simp)) ((norm_sub_rev _ _).trans_le (e.trans (mo (by omega))))⟩
  obtain ⟨-, cf, s0, s1, -, y1, -, -, -, -, -, -, hR⟩ := md ω hω
  replace q1 := q1 ω hω
  obtain ⟨f0, w0⟩ := hR.le hw
  obtain ⟨o, ho, e⟩ := (u4 (w ^ p ^ k + 1)).1 (by simpa using pow_lt_one₀ (norm_nonneg w) w0 (pow_ne_zero k hp.ne_zero))
  have ro : IsOrdinaryCoordinateRoot T k u o w := by simp [IsOrdinaryCoordinateRoot, e]
  have nr : ∀ z, IsOrdinaryPointOver T v x W z → ((∀ ρ, IsOrdinaryCoordinateRoot T k u z ρ → ‖ρ - w‖ ≤ ‖π‖ ^ (n + 1)) ↔ ‖z U - o U‖ ≤ ‖π‖ ^ (n + 1)) := fun z h =>
    ⟨fun f => (ex z).elim fun ρ i => (LE h ho i ro (mo (by omega))).1 (f ρ i), fun f ρ i => (LE h ho i ro (mo (by omega))).2 f⟩
  refine ⟨⟨o, ho, (nr o ho).2 (by simp)⟩, fun z ⟨h, f⟩ => ⟨fun w' hw' ⟨_, f'⟩ => by_contra fun e => ?_, fun z' ⟨h', f'⟩ => ?_, ?_⟩⟩
  · obtain ⟨ρ, i⟩ := ex z
    exact w1.not_ge (((q1 w hw).2.2 w' hw' e).ge.trans ((tr ((norm_sub_rev _ _).trans_le (f' ρ i)) ((norm_sub_rev _ _).trans_le (f ρ i))).trans (mo n.le_succ)))
  · obtain ⟨y, y1, y2⟩ := (sv z' h').2.1 (z U) ((c6_tr ((nr z h).1 f) ((nr z' h').1 f')).trans (mo n.le_succ))
    obtain ⟨hy, -, y3, -⟩ := (sv z' h').2.2.2.2 y y1
    obtain ⟨κ, k1, k2⟩ := (U5 z y h hy).2 y2.symm
    exact ⟨κ, k1, y3 _ ((sv y hy).1 _ (((c1 z h.1).2 h κ).2 k1.1) k2)⟩
  replace f := ((nr z h).1 f).trans (mo n.le_succ)
  obtain ⟨-, v1, -, -, v2⟩ := sv z h
  obtain ⟨y, y1, y2, y3, y4, y5⟩ := exists_unique_zero_of_limit (r z) (· U) (fun z a => z a) (fun z a => z (th T D U a)) (IsOrdinaryFormApproximation T v D x ζ W s l) (r₀ := r₀) (t := π ^ n) (o := o U) (by rw [norm_pow]; positivity) π3 π4 B1
    (fun c i => v1 c (c6_tr (norm_pow π n ▸ i) f)) (fun y a i m => by
      obtain ⟨hy, i', tt, -⟩ := v2 y i
      obtain ⟨c, k1, -, k2⟩ := (sv y hy).2.2.2.1 a m.1 fun d o1 o2 => (tower_mem_fixedField_iff T _ _).1 m.2.1 d (le ⟨o2, o1.2⟩)
      exact ⟨c, k1, fun y' j => k2 y' (((sv y hy).2.2.2.2 z i').2.2.1 y' j)⟩) (fun y a i m => by
      obtain ⟨hy, -, -, i', -⟩ := v2 y i
      obtain ⟨ρ, jj⟩ := ex y
      have k1 := (LE hy ho jj ro (mo (by omega))).2 (c6_tr i' ((norm_sub_rev _ _).trans_le f))
      obtain ⟨γ, γ1, k2⟩ := (es a y ρ m hy jj).1 (by simpa using (norm_add_le_max _ _).trans (max_le (k1.trans w2) (q1 w hw).1.le))
      replace k2 := k2.trans (mul_le_mul_of_nonneg_left (mo (n + 2).le_succ) B1.le)
      have k5 : ‖(X ^ p ^ c₀ + C β * (C ω * Ψ)).eval ρ‖ = ‖β‖ * ‖ρ - w‖ := by
        by_cases e : ρ = w
        · rw [e, f0]; simp
        obtain ⟨A, B, e1, e2, e3⟩ := r1_key hp (fun i => (cf i).2.2.1) (fun i => (cf i).2.2.2) s0 s1 y1 w4 (ρ1 y ρ hy jj) w0 e
        rw [f0, sub_zero] at e1
        rw [e1, add_comm A, r1_add, e3]
        rw [e2, e3, ← pow_sub_one_mul (pow_ne_zero _ hp.ne_zero)]
        exact mul_lt_mul_of_pos_right ((pow_le_pow_left₀ (norm_nonneg _) k1 _).trans_lt w3) (norm_pos_iff.2 (sub_ne_zero.2 e))
      have k3 : ‖γ * (((ρ ^ p ^ c₀) ^ k₀ + (β * Ψ.eval ρ) ^ k₀ : Qb p) : ℂ_[p])‖ = ‖β‖ ^ k₀ * ‖ρ - w‖ := by
        have b3 := bb ρ (ρ1 y ρ hy jj)
        rw [ew] at k5
        have e4 := norm_pow_add_pow_mul_eq_of_odd od ku hω (k5.trans_lt (by rw [b3]; exact mul_lt_of_lt_one_right B0 ((r1_sub _ _).trans_lt (max_lt (ρ1 y ρ hy jj) w0))))
        rw [b3, k5] at e4
        rw [norm_mul, γ1, one_mul, PadicComplex.norm_extends]
        exact mul_right_cancel₀ B0.ne' (e4.trans (by ring))
      rw [norm_pow, ← pow_add, ← (g1 y hy).1 a m.1]
      refine ⟨fun e => c6_add k2 (k3.trans_le (mul_le_mul_of_nonneg_left ((LE hy ho jj ro le_rfl).2 e) B1.le)), fun e => ?_⟩
      have k4 := not_le.1 (mt (LE hy ho jj ro le_rfl).1 e.not_ge)
      rw [norm_eq_of_norm_sub_lt_norm₂ (k2.trans_lt ((mul_lt_mul_of_pos_left k4 B1).trans_eq k3.symm)), k3, le_antisymm ((LE hy ho jj ro e.le).2 le_rfl) ((LE hy ho jj ro k4.le).1 le_rfl)])
    ex' fun y a r a' r' i => g4 y a r a' r' (v2 y i).1.1
  have hy := (v2 y y1).1
  rw [norm_pow, ← pow_add] at y2
  refine ⟨y, y1, ⟨hy, (nr y hy).2 (y2.trans (mo (by omega)))⟩, ⟨co, hy.1, y3, ‖β‖ ^ k₀ / M, by positivity, r₀, fun a => ⟨r0, fun i => ?_⟩⟩, fun y' i ze => y5 y' i ze.2.2.1⟩
  rw [div_le_iff₀ M0, ← mul_one (‖β‖ ^ k₀), ← U1 y hy, ← y4 a i]
  exact g2 y hy.1 a i.1
end ProPGrothendieck.CurveTowers.A.P
