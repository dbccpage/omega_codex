import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.TateEstimate
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tate
open Tilt Ann
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J : Ivl} {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) {U : Subgroup (Weil p)}

theorem acyclic_of [U.Normal] (cl : IsClosed (U : Set (Weil p))) (le : U ≤ inertia K) {γ : inertia K} (mem : γ.1 ∈ U)
    (inj : ∀ x ∈ CyclotomicKernelInvariants J ρ U, twI J ρ γ x = x → x = 0) (sur : ∀ x ∈ CyclotomicKernelInvariants J ρ U, ∃ y ∈ CyclotomicKernelInvariants J ρ U, twI J ρ γ y - y = x) : Acyclic J ρ := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x e => ?_, fun z hz => ?_⟩
  · have k (g) : twI J ρ g x = x := sub_eq_zero.1 (congrFun e g)
    exact inj x (fun g _ => k g) (k γ)
  have cos {c} (h : c ∈ InertiaCocycles J ρ) (v : ∀ g : inertia K, g.1 ∈ cycKer p ⊓ U → c g = 0) (a b : inertia K) (k : a.1⁻¹ * b.1 ∈ cycKer p ⊓ U) : c b = c a := by
    rw [← mul_inv_cancel_left a b, h.2, v (a⁻¹ * b) k, map_zero, add_zero]
  obtain ⟨x, hx⟩ := exists_eq_inertiaCoboundary J ρ cl le hz
  obtain ⟨c, hc, v, rfl⟩ : ∃ c ∈ InertiaCocycles J ρ, (∀ g : inertia K, g.1 ∈ cycKer p ⊓ U → c g = 0) ∧ c + inertiaCoboundary₃ J ρ x = z :=
    ⟨_, sub_mem hz (inertiaCoboundary_mem_cocycles ρ x), fun g h => sub_eq_zero.2 (hx g h), sub_add_cancel ..⟩
  obtain ⟨y, y1, y2⟩ := sur (c γ) fun g hg => by
    simpa only [hc.2, v g hg, zero_add] using cos hc v γ (g * γ) (mul_assoc _ g.1 _ ▸ Subgroup.Normal.conj_mem' inferInstance _ hg γ.1)
  refine add_mem ⟨y, (sub_eq_zero.1 ?_).symm⟩ ⟨x, rfl⟩
  have hd := sub_mem hc (inertiaCoboundary_mem_cocycles ρ y)
  have w (g : inertia K) (h : g.1 ∈ cycKer p ⊓ U) : (c - inertiaCoboundary₃ J ρ y) g = 0 := by rw [Pi.sub_apply, inertiaCoboundary_apply, y1 g h, v g h, sub_self, sub_self]
  have w' : (c - inertiaCoboundary₃ J ρ y) γ = 0 := sub_eq_zero.2 y2.symm
  generalize c - inertiaCoboundary₃ J ρ y = d at hd w w'
  refine funext fun a => inj _ (fun g hg => ?_) ?_
  · simpa only [hd.2, w g hg, zero_add] using cos hd w a (g * a) (mul_assoc _ g.1 _ ▸ Subgroup.Normal.conj_mem' inferInstance _ hg a.1)
  · simpa only [hd.2, w', zero_add, map_zero, add_zero] using cos hd w (a * γ) (γ * a) (comm_mem mem a.1)

theorem acyclic_shift (w : weil K) (e : ∀ s, s ∈ I ↔ s + deg w.1 ∈ J) (h : Acyclic J ρ) : Acyclic I ρ := by
  have cj (w : weil K) (g : inertia K) : w.1 * g.1 * w.1⁻¹ ∈ inertia K := mem_inertia.2 ⟨(w * ofI g * w⁻¹).2, by simp⟩
  obtain ⟨φ, f1, f2, f3⟩ : ∃ φ : inertia K →* inertia K, Continuous φ ∧ Function.Surjective φ ∧ ∀ g, w⁻¹ * ofI (φ g) = ofI g * w⁻¹ :=
    ⟨.mk' (fun g => ⟨_, cj w g⟩) (by simp), Continuous.subtype_mk (by fun_prop) _, fun g => ⟨⟨_, cj w⁻¹ g⟩, by simp [mul_assoc]⟩,
      fun g => Subtype.ext (by simp [mul_assoc])⟩
  obtain ⟨T, t1, t2⟩ : ∃ T : (n → Ann p R I) →L[R] n → Ann p R J, Function.Bijective T ∧ ∀ g x, T (twI I ρ (φ g) x) = twI J ρ g (T x) :=
    ⟨twA ρ w⁻¹ (by simp [e]), Function.bijective_iff_has_inverse.2 ⟨twA ρ w fun s => (e s).1, fun x => by simp [annulusTwist_annulusTwist, annulusTwist_one],
      fun x => by simp [annulusTwist_annulusTwist, annulusTwist_one]⟩, fun g x => by simp only [twI, annulusTwist_annulusTwist, f3]⟩
  have t3 (g x) : T (inertiaCoboundary₃ I ρ x (φ g)) = inertiaCoboundary₃ J ρ (T x) g := by simp only [inertiaCoboundary_apply, map_sub, t2]
  refine ⟨fun x y k => t1.1 (h.1 (funext fun g => by rw [← t3, k, t3])), fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := h.2 (x := fun g => T (z (φ g))) ⟨T.2.comp (hz.1.comp f1), fun a b => by simp only [map_mul, hz.2, map_add, t2]⟩
  obtain ⟨x, rfl⟩ := t1.2 x
  exact ⟨x, funext (f2.forall.2 fun g => t1.1 (by rw [t3, hx]))⟩

theorem pow_ne_one (p2 : p ≠ 2) {u : ℤ_[p]ˣ} (h : u ≠ 1) (lt : ‖(u : ℤ_[p]) - 1‖ < 1) {m : ℕ} (hm : ¬p ∣ m) (j : ℕ) : u ^ (p ^ j * m) ≠ 1 := fun e => by
  have d := (PadicInt.norm_lt_one_iff_dvd _).1 lt
  have nd (u : ℤ_[p]ˣ) : ¬(p : ℤ_[p]) ∣ u := fun h => PadicInt.prime_p.not_unit (isUnit_of_dvd_unit h u.isUnit)
  have a := emultiplicity_pow_sub_pow_of_prime PadicInt.prime_p (d.trans (sub_dvd_pow_sub_pow _ _ (p ^ j))) (nd (u ^ p ^ j)) (n := m)
    (by rwa [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff])
  rw [emultiplicity_pow_prime_pow_sub_pow_prime_pow PadicInt.prime_p (hp.out.odd_of_ne_two p2) d (nd u), ← pow_mul, ← Units.val_pow_eq_pow_val, e,
    (FiniteMultiplicity.of_prime_left (PadicInt.prime_p (p := p)) (sub_ne_zero.2 (mt Units.val_eq_one.1 h))).emultiplicity_eq_multiplicity, ← Nat.cast_add] at a
  simp only [one_pow, Units.val_one, sub_self, emultiplicity_zero] at a
  exact ENat.coe_ne_top _ a.symm

omit hR in
theorem frob_near [IsUltrametricDist R] (n1 : ‖(1 : R)‖ ≤ 1) {T : R} (h : ‖T‖ ≤ 1) (j m : ℕ) : ‖(1 + T) ^ (p ^ j * m) - (1 + T ^ p ^ j) ^ m‖ ≤ ‖(p : R)‖ := by
  let O : Subring R := ⟨⟨⟨⟨{x | ‖x‖ ≤ 1}, umul⟩, n1⟩, norm_add_le_of_le_of_le₃, by simp⟩, by simp⟩
  lift T to O using h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out 1 T j
  obtain ⟨a, ha⟩ : (p : O) ∣ _ := Dvd.dvd.trans ⟨T * r, by rw [hr]; ring⟩ (sub_dvd_pow_sub_pow ((1 + T) ^ p ^ j) (1 + T ^ p ^ j) m)
  exact ueq (umul a.2 le_rfl) (by simpa [pow_mul, mul_comm a.1] using congrArg Subtype.val ha.symm)

omit hR in
theorem matrix_pow_near [IsUltrametricDist R] {A : Matrix n n R} {t : R} {η : ℝ} (t1 : ‖t‖ ≤ 1) (e1 : η ≤ 1) (h : ∀ i j, ‖(A - t • 1 : Matrix n n R) i j‖ ≤ η) (m : ℕ) (i j) :
    ‖(A ^ m - t ^ m • 1 : Matrix n n R) i j‖ ≤ η := by
  have e0 := (norm_nonneg _).trans (h i j)
  induction m generalizing i j with
  | zero => simpa
  | succ m ih =>
    rw [show A ^ (m + 1) - t ^ (m + 1) • 1 = (A ^ m - t ^ m • 1) * (A - t • 1) + t • (A ^ m - t ^ m • 1) + t ^ m • (A - t • 1) by
      simp only [pow_succ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
    exact norm_add_le_of_le_of_le₃ (norm_add_le_of_le_of_le₃ (norm_sum_le_of_forall_le₄ fun k => umul ((ih i k).trans e1) (h k j)) (umul t1 (ih i j))) (upow t1 m (h i j))

theorem exists_theta {T : R} (h : IsScale T) (t0 : 0 < ‖T‖) {m : ℕ} (hm : ¬p ∣ m) (j : ℕ) : ∃ ϑ : R, ‖ϑ‖ ≤ 1 ∧ ‖(1 + T) ^ (p ^ j * m) - ϑ‖ ≤ ‖(p : R)‖ ∧
    ‖ϑ ^ p - 1‖ ≤ max ‖(p : R)‖ ((‖T‖ ^ p ^ j) ^ p) ∧ ∃ v, v * (ϑ - 1) = 1 ∧ ‖v‖ ≤ (‖T‖ ^ p ^ j)⁻¹ := by
  have := hR.ultra; have := hR.complete
  have n1 : ‖(1 : R)‖ ≤ 1 := by simpa using hR.norm_le 1
  have f := frob_near (p := p) n1 h.lt.le j m
  have s0 := norm_pow_le' T (pow_pos hp.out.pos j)
  have s1 := s0.trans_lt (pow_lt_one₀ t0.le h.lt (NeZero.ne _))
  obtain ⟨u, u1, u2⟩ : ∃ u, T ^ p ^ j * u = 1 ∧ ‖u‖ ≤ (‖T‖ ^ p ^ j)⁻¹ := by
    obtain ⟨u, e⟩ := h.unit.exists_right_inv
    refine ⟨u ^ p ^ j, by rw [← mul_pow, e, one_pow], ?_⟩
    grw [norm_pow_le' _ (pow_pos hp.out.pos j), ← inv_pow, show ‖u‖ ≤ ‖T‖⁻¹ by rwa [← one_div, le_div_iff₀' t0, ← h.mul, e]]
  generalize T ^ p ^ j = S at *
  have a := norm_add_le_of_le_of_le₃ n1 s1.le
  refine ⟨_, by simpa using upow a m n1, f, ?_, ?_⟩
  · rw [pow_right_comm]
    exact (pow_sub_one_le (by simpa using upow a p n1) m).trans (tri (1 + S ^ p) (le_max_of_le_left (by simpa using frob_near (p := p) n1 s1.le 1 1))
      (le_max_of_le_right (by grw [add_sub_cancel_left, norm_pow_le' _ hp.out.pos, s0])))
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 (hp.out.coprime_iff_not_dvd.2 hm)
  have e := congrArg (Int.cast : ℤ → R) e
  push_cast at e
  have zi (x : ℤ) : ‖(x : R)‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_zsmul_le (1 : R) x).trans n1
  obtain ⟨w, w1, w2⟩ := exists_inv (b := y * ∑ i ∈ Finset.range m, (1 + S) ^ i) (one_mul (1 : R)) <| (mul_le_of_le_one_left (norm_nonneg _) n1).trans_lt <|
    (ueq (usub (le_max_of_le_left (umul (zi y) (norm_sum_le_of_forall_le₄ (s := .range m) fun i => (pow_sub_one_le a i).trans_eq (congrArg _ (add_sub_cancel_left 1 S)))))
      (le_max_of_le_right (umul (b := (p : R)) (zi x) le_rfl))) (by simp; linear_combination -e)).trans_lt (max_lt s1 hR.norm_p)
  exact ⟨_, by rw [← geom_sum_mul]; linear_combination S * u * w1 + u1, umul (w2.trans n1) (umul (zi y) u2)⟩

omit hR in
theorem eventually_acyclic (p2 : p ≠ 2) (V : InertiaSubgroupWithElement K) : ∀ᶠ j : ℕ in atTop, ∀ c ≥ p ^ j * p * 8, ∀ (R n : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
    [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) (T : R), V.Near c T ρ → ∀ s : ℝ,
    rho p ^ (p : ℝ) ^ s ∈ Set.Ioo ((‖T‖ ^ p ^ j) ^ p) (‖T‖ ^ p ^ j) → Acyclic (.pure s) ρ := by
  have := V.fin
  obtain ⟨z⟩ := P.Disc.nonempty_roots (p := p)
  obtain ⟨U, no, op, sub, -⟩ := exists_normal (inertia_mem_nhds (K := V.L))
  have le : U ≤ inertia K := fun g h => ⟨IntermediateField.fixingSubgroup_antitone V.le (sub h).1, (sub h).2⟩
  obtain ⟨ch⟩ := nonempty_chart op
  obtain ⟨_, -, -, a, m, m0, b⟩ := exists_normal (ch.eventually_close z op (pow_pos (rho_pos (p := p)) 8))
  obtain ⟨j₀, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' p hp.out.ne_one
  filter_upwards [eventually_ge_atTop j₀] with j hj c hc R n _ _ hR _ _ ρ T N s ⟨lo, hi⟩
  have := hR.ultra
  obtain ⟨γ, eg⟩ : ∃ γ : inertia K, ofI γ = V.γ ^ (p ^ j * m) := ⟨⟨V.γ.1, V.γ.2, V.mem.2⟩ ^ (p ^ j * m), rfl⟩
  have eg' : γ.1 = V.γ.1 ^ (p ^ j * m) := congrArg Subtype.val eg
  have cl : ch.Close z (rho p ^ 8) γ.1 := by
    rw [eg', ← pow_sub_mul_pow p hj, mul_assoc, pow_mul']; exact a (pow_mem (b _ V.mem.2) _)
  have r0 := Real.rpow_pos_of_pos (rho_pos (p := p)) ((p : ℝ) ^ s)
  have ec : cst p (.pure s) = (rho p ^ (p : ℝ) ^ s)⁻¹ := Real.inv_rpow rho_pos.le _
  have ew : gw (.pure s) (pi z) = rho p ^ (p : ℝ) ^ s := by simp
  have hd (y : Cfl p) (h : ‖y‖ < rho p ^ 8) : gw (.pure s) y ≤ (rho p ^ (p : ℝ) ^ s) ^ 8 := by grw [gw_pure_eq_rpow, h, Real.rpow_pow_comm rho_pos.le]
  generalize rho p ^ (p : ℝ) ^ s = r at *
  have t0 : 0 < ‖T‖ := (r0.trans hi).trans_le (pow_le_of_le_one (norm_nonneg _) N.scale.lt.le (NeZero.ne _))
  have r1 := hi.trans_le (pow_le_one₀ t0.le N.scale.lt.le)
  have r8 : r ^ 8 < r := pow_lt_self_of_lt_one₀ r0 r1 (by decide)
  have tc : ‖T‖ ^ c ≤ r ^ 8 := by grw [pow_le_pow_of_le_one t0.le N.scale.lt.le hc, pow_mul, pow_mul, lo]
  have ep := N.prime.trans tc
  have lt {x : ℝ} (h : x < r) : x * cst p (.pure s) < 1 := by rwa [ec, mul_inv_lt_iff₀ r0, one_mul]
  obtain ⟨ϑ, t1, t2, t3, v, v1, v2⟩ := exists_theta N.scale t0 hm j
  have S : Small (.pure s) z (r ^ 8) γ.1 ϑ := ⟨by positivity, ep, cl.deg, by rw [eg', map_pow]; exact pow_ne_one p2 V.ne V.lt hm j, cl.lt,
    fun y h => hd _ (cl.zeta y h), t1, lt (t3.trans_lt (max_lt (ep.trans_lt r8) lo))⟩
  obtain ⟨_, _, P⟩ := S.exists_isSubgroupParametrix le_rfl (lt (ep.trans_lt r8)) cl hd
  obtain ⟨H, C, ⟨F, G, f, g⟩, C0, -⟩ := P.exact ρ (U.isClosed_of_isOpen op) le S.pos
    (fun g h i j => by rw [one_smul]; exact (N.ker (ofI g) (sub h.2) h.1.2 i j).trans tc) (fun i k => by
      rw [eg, map_pow]
      refine tri _ (matrix_pow_near (norm_add_le_of_le_of_le₃ (by simpa using hR.norm_le 1) N.scale.lt.le) (r8.trans r1).le (fun i k => (N.gen i k).trans tc) _ i k) ?_
      by_cases e : i = k <;> simp [e, S.pos.le, t2.trans ep]) t1 (r1.trans_eq' (by rw [ec]; field_simp)) cl.mem
  have C0 := C0 ⟨v, v1, by grw [ec, v2, hi], by grw [ew, v2]; exact (inv_mul_lt_one₀ (r0.trans hi)).2 hi⟩
  simp only [C0, Submodule.coe_zero, add_zero] at f g
  refine acyclic_of ρ (U.isClosed_of_isOpen op) le cl.mem (fun x hx e => ?_) fun x hx => ⟨_, (H _).2, f ⟨x, hx⟩⟩
  have := g ⟨x, hx⟩
  rw [e, sub_self, H.map_zero, G.map_zero] at this
  exact congrArg Subtype.val this.symm

omit hR in
theorem exists_cut (p2 : p ≠ 2) (V : InertiaSubgroupWithElement K) {Φ : weil K} (d0 : 0 < deg Φ.1) : ∃ c : ℕ, ∀ (R n : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
    [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) (T : R), V.Near c T ρ → Cut ρ (V.centre T) := by
  have p1 := one_lt_p (p := p); have p0 := p_pos (p := p)
  obtain ⟨j₀, h⟩ := eventually_atTop.1 (eventually_acyclic p2 V)
  obtain ⟨v, hv⟩ : ∃ v : ℤ, ‖(cyc V.γ.1 : ℤ_[p]) - 1‖ = (p : ℝ) ^ v := ⟨_, PadicInt.norm_eq_zpow_neg_valuation (sub_ne_zero.2 (mt Units.val_eq_one.1 V.ne))⟩
  refine ⟨p ^ (j₀ + (deg Φ.1).toNat) * p * 8, fun R n _ _ _ _ _ ρ T N i => ?_⟩
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact ⟨fun x y _ => (Module.subsingleton R _).elim x y, fun z _ => ⟨0, (Module.subsingleton R _).elim _ z⟩⟩
  have t0 := norm_pos_iff.2 N.scale.unit.ne_zero
  obtain ⟨k, ⟨k1, k2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico d0 (i + v) j₀
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans k1)
  refine acyclic_shift ρ (Φ ^ k) (J := .pure (V.centre T + (j - v + 1 / 2))) (fun s => ?_)
    (h j (by omega) _ (by gcongr; exacts [hp.out.one_le, by omega]) R n ρ T N _ ?_)
  · have : (i + v + k * deg Φ.1 : ℝ) = j := by exact_mod_cast hj
    simp only [NonemptyInterval.mem_pure, Subgroup.coe_zpow, deg_zpow, Int.cast_mul]
    constructor <;> intro _ <;> linarith
  have l0 := neg_pos.2 (Real.logb_neg p1 t0 N.scale.lt)
  have := sub_pos.2 p1
  rw [show rho p ^ (p : ℝ) ^ (V.centre T + (j - v + 1 / 2)) = (‖T‖ ^ p ^ j) ^ (p : ℝ) ^ (1 / 2 : ℝ) by
    conv_rhs => rw [← Real.rpow_natCast_mul t0.le, ← Real.rpow_logb p0 p1.ne' t0, ← Real.rpow_mul p0.le]
    rw [rho, ← Real.rpow_mul prime_inv_pos.le, ← Real.rpow_neg_eq_inv_rpow, Real.rpow_add p0, InertiaSubgroupWithElement.centre, centre, hv, Real.rpow_logb p0 p1.ne' (by positivity),
      Real.rpow_add p0, Real.rpow_sub p0]
    congr 1; simp only [Real.rpow_natCast, Real.rpow_intCast, Nat.cast_pow]; field_simp]
  have m {a b : ℝ} (h : a < b) := Real.rpow_lt_rpow_of_exponent_gt (pow_pos t0 (p ^ j)) (pow_lt_one₀ t0.le N.scale.lt (NeZero.ne _)) (Real.rpow_lt_rpow_of_exponent_lt p1 h)
  exact ⟨by simpa using m one_half_lt_one, by simpa using m one_half_pos⟩

end ArtinSoluble.L.Blk.Tate
