import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.WildIndex.RamificationBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExtension

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.ForallProSigmaSurfaceQuotients NormedSpace
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ρ : ℝ}
theorem ne_far (r : ρ ^ (p - 1) = ‖(p : K)‖) {μ : K} (h : μ ^ p = 1) (l : ‖μ - 1‖ < ρ) : μ = 1 := by
  by_contra n
  have q : IsPrimitiveRoot μ (p - 1 + 1) := by
    rw [Nat.sub_add_cancel hp.out.one_le, ← orderOf_eq_prime h n]; exact IsPrimitiveRoot.orderOf μ
  have m1 : ‖μ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (by rw [← norm_pow, h, norm_one])
  have k : ∀ i : ℕ, ‖1 - μ ^ i‖ ≤ ‖μ - 1‖ := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 1 - μ ^ (i + 1) = 1 - μ ^ i + -μ ^ i * (μ - 1) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp [m1]))
  have e := congrArg norm q.prod_one_sub_pow_eq_order
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_le, ← r, norm_prod] at e
  have := Finset.prod_le_prod₀ (s := Finset.range (p - 1)) (fun i _ => norm_nonneg (1 - μ ^ (i + 1))) fun i _ => k (i + 1)
  rw [e, Finset.prod_const, Finset.card_range] at this
  exact this.not_gt (pow_lt_pow_left₀ l (norm_nonneg _) (Nat.sub_pos_of_lt hp.out.one_lt).ne')

theorem ne_root (r0 : 0 ≤ ρ) (r1 : ρ < 1) (r : ρ ^ (p - 1) = ‖(p : K)‖) {ζ z : K} (q : IsPrimitiveRoot ζ p) (f : K →+* K) (i : ∀ x, ‖f x‖ = ‖x‖) (fz : f ζ = ζ) (e : f (z ^ p) = z ^ p)
    (l : ‖z ^ p - 1‖ < ρ ^ p) : f z = z := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨μ, m, u⟩ : ∃ μ ∈ Polynomial.nthRootsFinset p (1 : K), ‖1 - μ * z‖ < ρ := by
    by_contra! n
    have := Finset.prod_le_prod₀ (fun _ _ => r0) n
    rw [← norm_prod, ← q.pow_sub_pow_eq_prod_sub_mul _ _ hp.out.pos, Finset.prod_const, q.card_nthRootsFinset, one_pow, norm_sub_rev] at this
    exact l.not_ge this
  have m1 := (Polynomial.mem_nthRootsFinset hp.out.pos _).1 m
  obtain ⟨j, -, rfl⟩ := q.eq_pow_of_pow_eq_one m1
  have n1 : ‖ζ ^ j * z‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : K)) (y := -(1 - ζ ^ j * z)) (by rw [norm_neg, norm_one]; exact (u.trans r1).ne')
    rwa [norm_neg, norm_one, max_eq_left (u.trans r1).le, neg_sub, add_sub_cancel] at this
  have n0 : ζ ^ j * z ≠ 0 := norm_pos_iff.1 (n1 ▸ one_pos)
  have := ne_far r (μ := f (ζ ^ j * z) / (ζ ^ j * z)) (by rw [div_pow, ← map_pow, mul_pow, m1, one_mul, e, div_self (pow_ne_zero _ (right_ne_zero_of_mul n0))]) (by
    rw [div_sub_one n0, norm_div, n1, div_one, show f (ζ ^ j * z) - ζ ^ j * z = (1 - ζ ^ j * z) + f (ζ ^ j * z - 1) by rw [map_sub, map_one]; ring]
    exact ne_lt u (by rwa [i, norm_sub_rev]))
  rw [div_eq_one_iff_eq n0, map_mul, map_pow, fz] at this
  exact mul_left_cancel₀ (left_ne_zero_of_mul n0) this
end

theorem norm_sub_one_pow_eq_norm_pow_sub_one {ρ : ℝ} (r0 : 0 ≤ ρ) (r : ρ ^ (p - 1) = ‖(p : SenTheoryCharts.Qb p)‖) {x : SenTheoryCharts.Qb p} (l : ρ ^ p < ‖x ^ p - 1‖) (u : ‖x ^ p - 1‖ < 1) : ‖x - 1‖ ^ p = ‖x ^ p - 1‖ := by
  have n1 : ‖x‖ = 1 := l1_n1 hp.out.ne_zero (by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : SenTheoryCharts.Qb p)) (y := x ^ p - 1) (by rw [norm_one]; exact u.ne')
    rwa [norm_one, max_eq_left u.le, add_sub_cancel, norm_pow] at this)
  have t1 := l1_fr 1 n1 (by rwa [pow_one])
  obtain ⟨s, e⟩ := exists_add_pow_prime_eq hp.out (1 : FinitelyGeneratedFields.padicAlgClUnitBall p) ⟨x - 1, t1.le⟩
  have e : x ^ p - 1 = (x - 1) ^ p + p * (x - 1) * s.1 := by
    have := congrArg Subtype.val e
    simp only [Subring.coe_pow, Subring.coe_add, Subring.coe_mul, Subring.coe_one, Subring.coe_natCast] at this
    linear_combination this
  have pp : ρ ^ p = ρ ^ (p - 1) * ρ := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  have b : ‖p * (x - 1) * s.1‖ ≤ ρ ^ (p - 1) * ‖x - 1‖ := by rw [norm_mul, norm_mul, r]; exact mul_le_of_le_one_right (by positivity) s.2
  have k : ρ < ‖x - 1‖ := not_le.1 fun o => l.not_ge (e ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_pow]; gcongr) (b.trans (by rw [pp]; gcongr))))
  have k2 : ‖p * (x - 1) * s.1‖ < ‖(x - 1) ^ p‖ := b.trans_lt (by
    rw [norm_pow, ← pow_sub_one_mul hp.out.ne_zero ‖x - 1‖]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ k r0 (Nat.sub_pos_of_lt hp.out.one_lt).ne') (r0.trans_lt k))
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm k2.ne', max_eq_left k2.le, norm_pow]

theorem exists_continuous_kummer_character (H : OpenSubgroup (padicAbsGaloisGroup p)) {ζ y : SenTheoryCharts.Qb p} (q : IsPrimitiveRoot ζ p) (fz : ∀ σ ∈ H, σ ζ = ζ) (y0 : y ≠ 0) (f : ∀ σ ∈ H, σ (y ^ p) = y ^ p) :
    ∃ φ : H →* Multiplicative (ZMod p), Continuous φ ∧ (∀ σ : H, σ.1 y = y → φ σ = 1) ∧ ∀ σ : H, σ.1 y = ζ ^ (φ σ).toAdd.val * y := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have inj : ∀ a b : ZMod p, ζ ^ a.val * y = ζ ^ b.val * y → a = b := fun a b e => ZMod.val_injective _ (q.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ y0 e))
  have : ∀ σ : H, ∃ a : ZMod p, σ.1 y = ζ ^ a.val * y := fun σ => by
    obtain ⟨j, l, e⟩ := q.eq_pow_of_pow_eq_one (ξ := σ.1 y / y) (by rw [div_pow, ← map_pow, f _ σ.2, div_self (pow_ne_zero _ y0)])
    exact ⟨j, by rw [ZMod.val_cast_of_lt l, e, div_mul_cancel₀ _ y0]⟩
  choose a ha using this
  let φ : H →* Multiplicative (ZMod p) := .mk' (fun σ => .ofAdd (a σ)) fun σ τ => congrArg Multiplicative.ofAdd (inj _ _ (by
    rw [← ha, ZMod.val_add, ← pow_eq_pow_mod _ q.pow_eq_one, pow_add]
    show σ.1 (τ.1 y) = _
    rw [ha τ, map_mul, map_pow, fz _ σ.2, ha σ, toAdd_ofAdd, toAdd_ofAdd]; ring))
  have k : ∀ σ : H, σ.1 y = y → φ σ = 1 := fun σ o => congrArg Multiplicative.ofAdd (inj _ 0 (by rw [← ha, o]; simp))
  have : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  refine ⟨φ, continuous_of_continuousAt_one φ ((continuousAt_const (y := 1)).congr ?_), k, ha⟩
  exact mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) y).preimage continuous_subtype_val).mem_nhds (one_mem (MulAction.stabilizer (padicAbsGaloisGroup p) y))) fun σ o => (k σ o).symm

theorem ne_val {H : Subgroup (padicAbsGaloisGroup p)} (f : H.relIndex (WildInertia₂ p) ≠ 0) {r m b : ℕ} (le : H.relIndex (WildInertia₂ p) ≤ p ^ r) (r0 : r ≠ 0) (db : ¬ p ∣ b) {s a : ℤ} (da : ¬ (p : ℤ) ∣ a)
    {u q : ℝ} (q0 : 0 < q) (eq : q ^ (p ^ r * m) = ‖(p : SenTheoryCharts.Qb p)‖) (eu : u ^ b = ‖(p : SenTheoryCharts.Qb p)‖ ^ s) {t : SenTheoryCharts.Qb p} (t0 : t ≠ 0) (h : ∀ σ ∈ WildInertia₂ p, σ ∈ H → σ t = t) : ‖t‖ ^ p ≠ u * q ^ a := fun e => by
  obtain ⟨w, w1, w2⟩ := exists_fixed_norm_eq_pow_relIndex _ H f h
  have n0 := norm_pos_iff.2 t0
  obtain ⟨c, dc, k, ek⟩ := ne_b0 (norm_pos_iff.1 (w2 ▸ pow_pos n0 _)) w1
  generalize H.relIndex (WildInertia₂ p) = n at *
  have u0 : u ≠ 0 := left_ne_zero_of_mul (e ▸ (pow_pos n0 p).ne')
  have l1 := congrArg Real.log e
  have l2 := congrArg Real.log eq
  have l3 := congrArg Real.log eu
  have l4 := congrArg Real.log ek
  rw [w2] at l4
  simp only [Real.log_pow, Real.log_zpow, Real.log_mul u0 (zpow_ne_zero a q0.ne')] at l1 l2 l3 l4
  have L := (Real.log_neg norm_prime_algClosure_pos (norm_natCast_p_lt_one (p := p))).ne
  have z : (s * p ^ r * m + a * b) * (c * n) = (k * b * m * p ^ (r + 1) : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    apply mul_right_cancel₀ L
    push_cast at *
    linear_combination (-(p : ℝ) ^ r * m * c * n) * l3 - a * b * c * n * l2 - b * p ^ r * m * c * n * l1 + b * m * p ^ (r + 1) * l4
  have P := Nat.prime_iff_prime_int.1 hp.out
  have d1 : ¬ (p : ℤ) ∣ (s * p ^ r * m + a * b) * c := fun o => (P.dvd_or_dvd o).elim (fun o => (P.dvd_or_dvd ((dvd_add_right (((dvd_pow_self _ r0).mul_left _).mul_right _)).1 o)).elim da
    fun o => db (Int.natCast_dvd_natCast.1 o)) fun o => dc (Int.natCast_dvd_natCast.1 o)
  have := P.pow_dvd_of_dvd_mul_left (r + 1) d1 (show _ ∣ _ * (n : ℤ) from ⟨k * b * m, by linear_combination z⟩)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero f) (by exact_mod_cast this : p ^ (r + 1) ∣ n)
  exact (Nat.pow_lt_pow_right hp.out.one_lt r.lt_succ_self).not_ge (this.trans le)

theorem ne_kl (p2 : p ≠ 2) {ζ : ℕ → SenTheoryCharts.Qb p} (z : IsCompatibleRootsOfUnity₃ p ζ) {σ : padicAbsGaloisGroup p} {w y : ℂ_[p]} (k : KummerExponentsMatch ζ ζ (σ, 1) w 0) (n : ‖w‖ ≤ (p : ℝ)⁻¹) (e : y ^ p = exp w) : σ • y = y := by
  obtain ⟨j, a, k, k'⟩ := k.exists
  rw [mul_zero, exp_zero] at k'
  obtain rfl : a = 0 := PadicInt.ext_of_toZModPow.1 fun m => (toZModPow_eq_zero_of_hasKummerExponent_of_smul_eq z k' (one_pow _) (map_one (galoisExtendCompletion _))).trans (map_zero _).symm
  simpa using k.2 (j + 1) y (by rw [pow_succ', pow_mul, e, padicComplex_exp_pow_eq_exp_nsmul p2 n, nsmul_eq_mul, Nat.cast_pow])

theorem ne_holds : ExponentNonzeroOnLine := by
  intro p hp p2 ζ N B k x η z ⟨D, hD⟩ hB hI η0
  by_contra! K
  have bW : B ≤ WildInertia₂ p := fun σ m => (mem_fixingSubgroup_iff _).2 fun y ⟨n, a, b⟩ => hB σ m n y a b
  obtain ⟨S, hS⟩ : ∃ S : Subgroup (padicAbsGaloisGroup p), (S : Set (padicAbsGaloisGroup p)) = {σ | ∀ i, σ • x i = x i} :=
    ⟨{ carrier := {σ | ∀ i, σ • x i = x i}
       mul_mem' := fun {σ τ} h h' i => by rw [padicGalois_mul_smul, h' i, h i]
       one_mem' := fun i => instMulSemiringActionAbsGaloisPadicComplex.one_smul _
       inv_mem' := fun {σ} h i => by rw [← h i, ← padicGalois_mul_smul, inv_mul_cancel, h i]; exact instMulSemiringActionAbsGaloisPadicComplex.one_smul _ }, rfl⟩
  have ne := ne_E (S := S) (by rw [hS]; exact (kummerClosedFieldProperty_holds p p2 _ x).1 x) bW (hI S fun σ m => hS.le m)
  have ec : ∀ u : SenTheoryCharts.Qb p, (∀ σ ∈ S, σ u = u) → (u : ℂ_[p]) ∈ ClosedSubfieldGeneratedBy x := fun u h => (kummerClosedFieldProperty_holds p p2 _ x).2 u fun σ o => h σ (hS.ge o)
  have P0 := norm_prime_algClosure_pos (p := p)
  have P1 := norm_natCast_p_lt_one (p := p)
  let ι := algebraMap (SenTheoryCharts.Qb p) ℂ_[p]
  have nι : ∀ a, ‖ι a‖ = ‖a‖ := PadicComplex.norm_extends p
  obtain ⟨η', ⟨u₀, su, rfl⟩, η₀, b, s, db, eb, fP, near⟩ : ∃ η' ∈ {w | ∃ u : SenTheoryCharts.Qb p, (∀ σ ∈ S, σ u = u) ∧ w = η * ι u}, ∃ (η₀ : SenTheoryCharts.Qb p) (b : ℕ) (s : ℤ), ¬ p ∣ b ∧
      ‖η₀‖ ^ b = ‖(p : SenTheoryCharts.Qb p)‖ ^ s ∧ (∀ σ ∈ WildInertia₂ p, σ η₀ = η₀) ∧ ‖η' - ι η₀‖ < ‖η₀‖ := by
    obtain ⟨η₁, h1⟩ := (UniformSpace.Completion.denseRange_coe (α := SenTheoryCharts.Qb p)).exists_dist_lt η (norm_pos_iff.2 η0)
    replace h1 : ‖η - ι η₁‖ < ‖η‖ := by rwa [dist_eq_norm] at h1
    have h2 : ‖η₁‖ = ‖η‖ := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := η) (y := -(η - ι η₁)) (by rw [norm_neg]; exact h1.ne')
      rwa [norm_neg, max_eq_left h1.le, neg_sub, add_sub_cancel, nι] at this
    have e0 : η₁ ≠ 0 := norm_pos_iff.1 (h2 ▸ norm_pos_iff.2 η0)
    obtain ⟨d, d0, j, e⟩ := l1_val e0
    obtain ⟨c, b, db, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0 p hp.out.ne_one
    obtain ⟨-, π, r, m, sπ, -, -, eπ, -, l⟩ := ne (p ^ c)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.pow_lt_pow_iff_right hp.out.one_lt).1 l).le
    obtain ⟨α, β, hα⟩ : IsCoprime ((p : ℤ) ^ c) b := (Nat.isCoprime_iff_coprime.2 (hp.out.coprime_iff_not_dvd.2 db)).pow_left
    have π0 : π ≠ 0 := fun o => P0.ne' (by rw [← eπ, o, norm_zero, zero_pow (fun o => P1.ne (by rw [← eπ, o, pow_zero]))])
    obtain ⟨u, su, u0, eu⟩ : ∃ u : SenTheoryCharts.Qb p, (∀ σ ∈ S, σ u = u) ∧ u ≠ 0 ∧ ‖u‖ ^ p ^ c = ‖(p : SenTheoryCharts.Qb p)‖ ^ (-j * β) := ⟨(π ^ (p ^ r * m)) ^ (-j * β), fun σ o => by rw [map_zpow₀, map_pow, sπ σ o],
      zpow_ne_zero _ (pow_ne_zero _ π0), by rw [norm_zpow, ← zpow_natCast, ← zpow_mul, mul_comm (-j * β), zpow_mul, zpow_natCast, norm_pow, ← pow_mul, ← eπ]; congr 2; ring⟩
    have e1 : ‖η₁ * u‖ ^ b = ‖(p : SenTheoryCharts.Qb p)‖ ^ (j * α) := (pow_left_inj₀ (by positivity) (by positivity) (pow_ne_zero c hp.out.ne_zero)).1 (by
      rw [← pow_mul, mul_comm b, norm_mul, mul_pow, e, pow_mul, eu, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ P0.ne']
      congr 1
      push_cast
      linear_combination -j * hα)
    obtain ⟨y, y1, y2, y3, -⟩ := ne_tame (mul_ne_zero e0 u0) db e1
    refine ⟨_, ⟨u, su, rfl⟩, y, b, _, db, y2 ▸ e1, y3, ?_⟩
    rw [y2, show η * ι u - ι y = (η - ι η₁) * ι u + ι (η₁ * u - y) by rw [map_sub, map_mul]; ring]
    exact ne_lt (by rw [norm_mul, norm_mul, nι, h2]; exact mul_lt_mul_of_pos_right h1 (norm_pos_iff.2 u0)) (by rwa [nι])
  have n0 := (norm_nonneg _).trans_lt near
  obtain ⟨y₀, hy⟩ := IsAlgClosed.exists_pow_nat_eq (p : SenTheoryCharts.Qb p) (Nat.sub_pos_of_lt hp.out.one_lt)
  obtain ⟨ρ, rp, r0, r1⟩ : ∃ ρ : ℝ, ρ ^ (p - 1) = ‖(p : SenTheoryCharts.Qb p)‖ ∧ 0 < ρ ∧ ρ < 1 := ⟨‖y₀‖, by rw [← norm_pow, hy], norm_pos_iff.2 (ne_zero_pow (Nat.sub_pos_of_lt hp.out.one_lt).ne' (hy ▸ l1_p0)),
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_pos_of_lt hp.out.one_lt).ne').1 (by rwa [← norm_pow, hy])⟩
  have pp : ρ ^ p = ‖(p : SenTheoryCharts.Qb p)‖ * ρ := by rw [← rp, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  obtain ⟨κ, k1, k2, k3, k4⟩ : ∃ κ < (1 : ℝ), ρ ≤ κ ∧ ‖(p : SenTheoryCharts.Qb p)‖ ≤ κ ∧ ‖η * ι u₀ - ι η₀‖ ≤ κ * ‖η₀‖ :=
    ⟨max (max ρ _) (_ / ‖η₀‖), max_lt (max_lt r1 P1) ((div_lt_one n0).2 near), le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _), (div_le_iff₀ n0).1 (le_max_right _ _)⟩
  have k0 := r0.trans_le k2
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one P0 k1
  obtain ⟨H₀, π, r, m, sπ, hπ, dm, eπ, le, l⟩ := ne (p * (D + 2) * L + 1)
  have m0 := Nat.pos_of_ne_zero (l1_ne dm)
  have em : p ^ r * m ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) m0.ne'
  have q0 : 0 < ‖π‖ := norm_pos_iff.2 fun o => P0.ne' (by rw [← eπ, o, norm_zero, zero_pow em])
  have q1 : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg q0.le em).1 (eπ ▸ P1)
  have qk : κ < ‖π‖ ^ (p * (D + 2)) := lt_of_pow_lt_pow_left₀ L (by positivity) (hL.trans_le (by
    rw [← eπ, ← pow_mul]
    exact pow_le_pow_of_le_one q0.le q1.le (by nlinarith)))
  obtain ⟨j, j1, j2⟩ := exists_mem_Ioc_zpow (x := ρ ^ p / κ / ‖η₀‖) (by positivity) ((one_lt_inv₀ (pow_pos q0 p)).2 (pow_lt_one₀ q0.le q1 hp.out.ne_zero))
  rw [inv_zpow', ← zpow_natCast ‖π‖, ← zpow_mul] at j1 j2
  let a : ℕ → ℤ := fun i => p * (-j + i) + 1
  have a1 : ∀ i, κ * (‖η₀‖ * ‖π‖ ^ a i) < ρ ^ p := fun i => by
    have := (zpow_le_zpow_right_of_le_one₀ q0 q1.le (show p * -j ≤ a i by simp only [a]; nlinarith [Int.natCast_nonneg p, Int.natCast_nonneg i])).trans_lt j1
    rw [lt_div_iff₀ n0, lt_div_iff₀ k0] at this
    linarith
  have a2 : ∀ i ≤ D, ρ ^ p < ‖η₀‖ * ‖π‖ ^ a i := fun i o => by
    have h1 := zpow_le_zpow_right_of_le_one₀ q0 q1.le (show a i ≤ p * -(j + 1) + (p * (D + 2) : ℕ) by
      have : (i : ℤ) ≤ D := by exact_mod_cast o
      have : (1 : ℤ) ≤ p := by exact_mod_cast hp.out.one_le
      simp only [a]; push_cast; nlinarith)
    rw [zpow_add₀ q0.ne', zpow_natCast] at h1
    rw [div_le_iff₀ n0, div_le_iff₀ k0] at j2
    have := zpow_pos q0 (p * -(j + 1))
    calc ρ ^ p ≤ _ := j2
      _ < ‖π‖ ^ (p * -(j + 1) : ℤ) * ‖η₀‖ * ‖π‖ ^ (p * (D + 2)) := by gcongr
      _ ≤ _ := by nlinarith
  have a3 : ∀ i, ‖η₀ * π ^ a i‖ ≤ ‖(p : SenTheoryCharts.Qb p)‖ := fun i => by
    have := a1 i
    rw [norm_mul, norm_zpow]
    nlinarith [mul_pos n0 (zpow_pos q0 (a i))]
  have c1 : ∀ i, ‖1 + η₀ * π ^ a i‖ = 1 := fun i => by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ((a3 i).trans_lt P1).ne'), norm_one, max_eq_left ((a3 i).trans P1.le)]
  choose Y hY using fun i => IsAlgClosed.exists_pow_nat_eq (1 + η₀ * π ^ a i) hp.out.pos
  have Y0 : ∀ i, Y i ≠ 0 := fun i => ne_zero_pow hp.out.ne_zero (norm_pos_iff.1 (by rw [hY, c1]; exact one_pos))
  let st : SenTheoryCharts.Qb p → OpenSubgroup (padicAbsGaloisGroup p) := fun y => ⟨MulAction.stabilizer _ y, stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) y⟩
  let H := H₀ ⊓ (st η₀ ⊓ st (ζ 1))
  have q : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have fc : ∀ i, ∀ σ ∈ H, σ (Y i ^ p) = Y i ^ p := fun i σ o => by rw [hY, map_add, map_one, map_mul, map_zpow₀, hπ σ o.1, show σ η₀ = η₀ from o.2.1]
  choose φ f1 f2 f3 using fun i => exists_continuous_kummer_character H q (fun σ o => o.2.2) (Y0 i) (fc i)
  have ki : ∀ i, ∀ σ : H, σ.1 ∈ N → φ i σ = 1 := fun i σ o => f2 i σ (ι.injective ((padicAbsGalois_smul_coe _ _).symm.trans (by
    let w := η * ι (u₀ * π ^ a i)
    have b1 : ‖w - ι (η₀ * π ^ a i)‖ < ρ ^ p := by
      rw [show w - ι (η₀ * π ^ a i) = (η * ι u₀ - ι η₀) * ι (π ^ a i) by simp only [w, map_mul]; ring, norm_mul, nι, norm_zpow]
      exact lt_of_le_of_lt (by rw [← mul_assoc]; gcongr) (a1 i)
    have b2 : ‖w‖ ≤ ‖η₀ * π ^ a i‖ := by
      rw [show w = (η * ι u₀ - ι η₀ + ι η₀) * ι (π ^ a i) by simp only [w, map_mul]; ring, norm_mul, norm_mul, nι]
      gcongr
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le near.le (nι _).le)
    have b3 : ‖w‖ ≤ (p : ℝ)⁻¹ := b2.trans (norm_prime_algClosure_eq_inv (p := p) ▸ a3 i)
    have b4 := ex_key p2 (1 : ℂ_[p]) b3 (y := 0) (by simp)
    simp only [one_mul, exp_zero, zero_mul, sub_zero] at b4
    have b5 : ‖exp w‖ = 1 := by
      have := exp_norm ex_holds₂ p2 norm_one.le b3
      have l : ‖exp w - 1‖ < 1 := this ▸ b3.trans_lt (norm_prime_algClosure_eq_inv (p := p) ▸ P1)
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : ℂ_[p])) (y := exp w - 1) (by rw [norm_one]; exact l.ne')
      rwa [norm_one, max_eq_left l.le, add_sub_cancel] at this
    have e0 : exp w ≠ 0 := norm_pos_iff.1 (b5 ▸ one_pos)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (exp w) hp.out.pos
    have kl := K σ.1 o _ (ec (u₀ * π ^ a i) fun τ o => by rw [map_mul, map_zpow₀, su τ o, sπ τ o])
    have fy : galoisExtendCompletion σ.1 y = y := ne_kl p2 z kl b3 hy
    have y0 : y ≠ 0 := ne_zero_pow hp.out.ne_zero (hy ▸ e0)
    have g : ∀ c, σ.1 c = c → galoisExtendCompletion σ.1 (ι c) = ι c := fun c o => (padicAbsGalois_smul_coe _ _).trans (congrArg _ o)
    have := ne_root r0.le r1 (K := ℂ_[p]) (by rw [rp, ← nι, map_natCast]) (q.map_of_injective ι.injective) (galoisExtendCompletion σ.1) (galoisExtendCompletion_norm _) (g _ σ.2.2.2) (z := ι (Y i) / y)
      (by rw [div_pow, map_div₀, ← map_pow, g _ (fc i _ σ.2), map_pow _ y, fy]) (by
        rw [div_pow, hy, div_sub_one e0, norm_div, b5, div_one, ← map_pow, hY, map_add, map_one, show 1 + ι (η₀ * π ^ a i) - exp w = -(w - ι (η₀ * π ^ a i)) + -(exp w - 1 - w) by ring]
        refine ne_lt (by rwa [norm_neg]) (by
          rw [norm_neg]
          refine (b4.trans ?_).trans_lt (a1 i)
          rw [← norm_prime_algClosure_eq_inv, ← norm_zpow, ← norm_mul]
          gcongr))
    rw [map_div₀, fy, div_left_inj' y0] at this
    exact this)))
  have di : ∀ i j, i < j → j ≤ D → φ i ≠ φ j := fun i j l o e => by
    have fx : ∀ σ ∈ H, σ (Y i / Y j) = Y i / Y j := fun σ o => by
      rw [map_div₀, f3 i ⟨σ, o⟩, f3 j ⟨σ, o⟩, e, mul_div_mul_left _ _ (pow_ne_zero _ (q.ne_zero hp.out.ne_zero))]
    have lt : ‖η₀ * π ^ a j‖ < ‖η₀ * π ^ a i‖ := by
      rw [norm_mul, norm_mul, norm_zpow, norm_zpow]
      refine mul_lt_mul_of_pos_left (zpow_lt_zpow_right_of_lt_one₀ q0 q1 ?_) n0
      have : (i : ℤ) < j := by exact_mod_cast l
      have : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
      simp only [a]; nlinarith
    have v : ‖(Y i / Y j) ^ p - 1‖ = ‖η₀‖ * ‖π‖ ^ a i := by
      rw [div_pow, hY, hY, div_sub_one (norm_pos_iff.1 (c1 j ▸ one_pos)), norm_div, c1, div_one, add_sub_add_left_eq_sub, norm_sub_eq_max_of_norm_ne_norm lt.ne', max_eq_left lt.le, norm_mul, norm_zpow]
    have l2 := a2 i (l.le.trans o)
    have w := norm_sub_one_pow_eq_norm_pow_sub_one r0.le rp (v ▸ l2) (by rw [v, ← norm_zpow, ← norm_mul]; exact (a3 i).trans_lt P1)
    rw [v] at w
    refine ne_val (relIndex_ne_zero_of_isOpen_galois H₀.isOpen _) le (by rintro rfl; simp at l) db (a := a i) (fun o => ?_) q0 eπ eb (t := Y i / Y j - 1) (fun o => ?_) (fun σ o o' => ?_) w
    · exact (Nat.prime_iff_prime_int.1 hp.out).not_dvd_one ((dvd_add_right (dvd_mul_right _ _)).1 o)
    · rw [o, norm_zero, zero_pow hp.out.ne_zero] at w
      exact (mul_pos n0 (zpow_pos q0 _)).ne w
    · rw [map_sub, map_one, fx σ ⟨o', fP σ o, (mem_fixingSubgroup_iff _).1 (l1_mu o) _ q.pow_eq_one⟩]
  have := (CompatibilityTheory.Function.Injective.encard_range (f := fun i : Fin (D + 1) => φ i) fun i j e => by
    by_contra n
    rcases lt_or_gt_of_ne n with l | l
    exacts [di i j l (Nat.lt_succ_iff.1 j.2) e, di j i l (Nat.lt_succ_iff.1 i.2) e.symm]).trans ((Set.encard_le_encard (by rintro _ ⟨i, rfl⟩; exact ⟨f1 i, ki i⟩)).trans (hD H))
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
  omega
end ProPGrothendieck.CurvesOverTowers
