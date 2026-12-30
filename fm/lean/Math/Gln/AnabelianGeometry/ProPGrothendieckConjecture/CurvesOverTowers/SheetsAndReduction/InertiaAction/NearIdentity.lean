import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
open Cardinal in
theorem m3_xi (p : ℕ) [Fact p.Prime] : ∃ ξ : AddChar RatModInt₂ (Qb p), Function.Injective ξ := by
  obtain ⟨ε⟩ : Nonempty (PadicAlgCl p ≃+* ℂ) := IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _)) (Cardinal.eq.1 (mk_complex ▸ le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le (mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))) aleph0_le_continuum)) (continuum_le_cardinal_of_module ℚ_[p] _)))
  have k (a b : ℚ) : Complex.exp (a * (2 * Real.pi * Complex.I)) = Complex.exp (b * (2 * Real.pi * Complex.I)) ↔ (a : RatModInt₂) = b := by
    rw [Complex.exp_eq_exp_iff_exists_int, eq_comm (a := (a : RatModInt₂)), QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun n => ?_
    rw [← add_mul, mul_left_inj' Complex.two_pi_I_ne_zero, zsmul_one, eq_neg_add_iff_add_eq, eq_comm]
    norm_cast
  refine ⟨⟨Quotient.lift (fun a : ℚ => ε.symm (Complex.exp (a * (2 * Real.pi * Complex.I)))) fun a b h => congrArg _ ((k a b).2 (Quotient.sound h)), ?_, ?_⟩, ?_⟩
  · show ε.symm (Complex.exp ((0 : ℚ) * _)) = 1
    simp
  · rintro ⟨a⟩ ⟨b⟩
    show ε.symm (Complex.exp ((a + b : ℚ) * _)) = ε.symm _ * ε.symm _
    rw [Rat.cast_add, add_mul, Complex.exp_add, map_mul]
  · rintro ⟨a⟩ ⟨b⟩ h
    exact (k a b).1 (ε.symm.injective h)
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A U U₀ : CurveWithCusps X} {M : Type} [AddCommGroup M] {l : X.Au → M} {g u w : X.Au} {q : ℕ} {h h' : X.Au → RatModInt₂}
theorem conjAction_apply_eq (g s : X.Au) : cj M g l s = l (g⁻¹ * s * g) := rfl
theorem m3_mul (a b : X.Au) : cj M (a * b) l = cj M a (cj M b l) := funext fun s => by simp [conjAction_apply_eq, mul_assoc]
theorem m3_pow (a : X.Au) (n : ℕ) : (cj M a ^ n) l = cj M (a ^ n) l := by
  induction n with
  | zero => exact funext fun s => by simp [conjAction_apply_eq]
  | succ n ih => rw [pow_succ', pow_succ', m3_mul, ← ih]; rfl
theorem m3_in {𝓕} (h : A.IsHomExtendedByZero 𝓕 l) (a : u ∈ A.J) : cj M u l = l := funext fun w => by
  rw [conjAction_apply_eq]
  by_cases b : w ∈ A.J
  · have := h.1 u a _ (mul_mem (mul_mem (inv_mem a) b) a)
    rw [← mul_assoc, mul_inv_cancel_left, h.1 _ b _ a, add_comm] at this
    exact (add_left_cancel this).symm
  · rw [h.2.1 w b, h.2.1 _ (by rwa [mul_mem_cancel_right a, mul_mem_cancel_left (inv_mem a)])]
theorem m3_iff : A.IsHomExtendedByZero (pure 0) l ↔ (∀ s ∈ A.J, ∀ s' ∈ A.J, l (s * s') = l s + l s') ∧ (∀ s ∉ A.J, l s = 0) ∧ AutomorphismCondition X (l · = 0) ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ A.C → ∀ s ∈ A.J, s • V = V → l s = 0 := by
  refine and_congr_right fun a => and_congr_right fun _ => ⟨fun c => ?_, fun ⟨⟨S, c, d⟩, e⟩ W m => ?_⟩
  · obtain ⟨H, ⟨-, ⟨S, c, d⟩, e⟩, f⟩ := c {0} rfl
    exact ⟨⟨S, c, fun s m => f s (d s m)⟩, fun V v n s m r => f s (e V v n s m r)⟩
  · have o : l 1 = 0 := by simpa using a 1 (one_mem _) 1 (one_mem _)
    obtain ⟨T, f, k⟩ := (l1_cs A).2
    exact ⟨⟨⟨⟨{s ∈ A.J | l s = 0}, fun x y => ⟨mul_mem x.1 y.1, by rw [a _ x.1 _ y.1, x.2, y.2, add_zero]⟩⟩, one_mem _, o⟩, fun x => ⟨inv_mem x.1, by simpa [x.2, o] using (a _ x.1 _ (inv_mem x.1)).symm⟩⟩,
      ⟨fun _ x => x.1, ⟨S ∪ T, c.union f, fun s x => ⟨k s (Fx_le_Fx_of_subset (by grind) x), d s (Fx_le_Fx_of_subset (by grind) x)⟩⟩, fun V v n s x r => ⟨x, e V v n s x r⟩⟩, fun s x => x.2 ▸ m⟩
theorem m3_j (n : U.NormalisesGroupAndCusps g) {s} : g⁻¹ * s * g ∈ U.J ↔ s ∈ U.J := by simpa [mul_assoc] using (n.1 (g⁻¹ * s * g)).symm
theorem isPrimaryTorsionCharacter_conj_of_normalizes (n : U.NormalisesGroupAndCusps g) (d : IsPrimaryTorsionCharacter U q h) : IsPrimaryTorsionCharacter U q (cj RatModInt₂ g h) := by
  obtain ⟨d, k, e⟩ := d
  obtain ⟨a, b, ⟨S, c, f⟩, i⟩ := m3_iff.1 d
  refine ⟨m3_iff.2 ⟨fun s x t y => ?_, fun s x => b _ (mt (m3_j n).1 x), ⟨g '' S, c.image _, fun s x => f _ (mem_Fx_iff_forall_apply_eq.2 ?_)⟩, fun V v m s x r => i (g⁻¹ • V) (Pl_smul_valuationSubring v _) (by rwa [← n.2, smul_inv_smul]) _ ((m3_j n).2 x) (by
    simp [mul_smul, r])⟩, k, by rw [← map_nsmul, e, map_zero]⟩
  · rw [conjAction_apply_eq, conjAction_apply_eq, conjAction_apply_eq, ← a _ ((m3_j n).2 x) _ ((m3_j n).2 y)]
    simp [mul_assoc]
  · intro y m
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 x (g y) (m.imp (fun m => ⟨y, m, rfl⟩) (by rintro ⟨z, rfl⟩; exact ⟨_, c_res_eq_apply_c g z⟩))]
    exact g.symm_apply_apply y
theorem m3_sub (j : U₀.J = U.J) (d : IsPrimaryTorsionCharacter U q h) (d' : IsPrimaryTorsionCharacter U q h') (i : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V ∈ U.C → V ∉ U₀.C → ∀ s ∈ U.J, s • V = V → h s = h' s) : IsPrimaryTorsionCharacter U₀ q (h - h') := by
  obtain ⟨d, k, e⟩ := d
  obtain ⟨d', k', e'⟩ := d'
  obtain ⟨a, b, ⟨S, c, f⟩, z⟩ := m3_iff.1 d
  obtain ⟨a', b', ⟨S', c', f'⟩, z'⟩ := m3_iff.1 d'
  refine ⟨m3_iff.2 (j ▸ ⟨fun s x t y => ?_, fun s x => by simp [b s x, b' s x], ⟨S ∪ S', c.union c', fun s x => by simp [f s (Fx_le_Fx_of_subset (by grind) x), f' s (Fx_le_Fx_of_subset (by grind) x)]⟩,
    fun V v m s x r => sub_eq_zero.2 ((em _).elim (fun o => i V v o m s x r) fun o => (z V v o s x r).trans (z' V v o s x r).symm)⟩), k + k', ?_⟩
  · simp only [Pi.sub_apply, a s x t y, a' s x t y]
    abel
  · rw [smul_sub, pow_add, mul_smul _ _ h', e', mul_comm, mul_smul, e, smul_zero, smul_zero, sub_self]
theorem m3_res (hp : p ≠ 2) (qp : ¬ p ∣ q) {t b V ρ} (sh : U.IsDiscSheet₂ t V ρ b) (d : IsPrimaryTorsionCharacter U q h) (n : ∀ s ∈ U.J, g⁻¹ * s * g ∈ U.J) (i : X.res g ∈ padicInertiaSubgroup p) (gt : g t = t) (gV : g • V = V) {s} (m : s ∈ U.J) (r : s • V = V) :
    h (g⁻¹ * s * g) = h s := by
  obtain ⟨ξ, hξ⟩ := m3_xi p
  obtain ⟨d, k, e⟩ := d
  obtain ⟨ht, hJ, v0, sh, -⟩ := sh
  obtain ⟨H, o, z⟩ := d.2.2 {0} rfl
  have v := sh.2.1.1
  have N0 : q ^ k ≠ 0 := pow_ne_zero _ fun o => qp (o ▸ dvd_zero p)
  have N1 s : ξ (h s) ^ q ^ k = 1 := by rw [← AddChar.map_nsmul_eq_pow, show q ^ k • h s = 0 from congrFun e s, AddChar.map_zero_eq_one]
  obtain ⟨y, y0, hy⟩ := l1_rad hp ht hJ (φ := fun s => ξ (h s)) (fun s a g c => by rw [d.1 s a g c, AddChar.map_add_eq_mul]) o fun s a => by rw [show h s = 0 from z s a, AddChar.map_zero_eq_one]
  obtain ⟨j, hj⟩ := exists_valuation_eq_valuation_sub_zpow hp ht (l1_le hJ) (l1_cs U).2 v (fun s a c => sh.2.2.2.2 s a V sh.2.1 (c.symm ▸ sh.2.1)) (y := y ^ q ^ k) (fun s a => by rw [map_pow, hy s a, mul_pow, ← map_pow, N1, map_one, one_mul]) (pow_ne_zero _ y0)
  rw [v0, map_zero, sub_zero] at hj
  have w0 : V.valuation (y ^ q ^ k) ≠ 0 := by simpa using fun o => absurd o y0
  have u := (valuation_smul_eq_one_iff (s := g) (W := V) (f := y ^ q ^ k / t ^ j)).2 (by rw [map_div₀, map_zpow₀, ← hj, div_self w0])
  rw [gV, map_div₀, map_zpow₀, gt, map_pow, map_div₀, map_zpow₀, ← hj, ← map_div₀, ← div_pow, map_pow, pow_eq_one_iff_left N0, valuation_eq_one_iff_mem_and_ev_ne_zero v.1] at u
  have := ev_smul_apply_of_fixes_c v.1 (mem_Fx_Cs_iff.1 ((l1_cs U).1 m)) u.1
  have c : s (g y) = X.c (ξ (h (g⁻¹ * s * g))) * g y := by
    have := congrArg g (hy _ (n s m))
    rwa [← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel_left, map_mul, ← c_res_eq_apply_c, padicInertiaSubgroup_fix_K0 ⟨_, i⟩ _ (IntermediateField.subset_adjoin _ _
      ⟨_, N0.bot_lt, fun o => qp ((Fact.out : p.Prime).dvd_of_dvd_pow o), N1 _⟩)] at this
  rw [r, map_div₀, c, hy s m, ← div_mul_div_comm, ← map_div₀, place_ev_c_mul v.1 _ u.1, mul_eq_right₀ u.2] at this
  exact hξ (eq_of_div_eq_one this)
theorem m3_ac (hp : p ≠ 2) (wi : WildInertiaAndTameGroup) {N} {χ : X.Au → ZMod N} {v : SheetVertexData X} (x : IsArtinSchreierVertex A v χ) (i : X.res g ∈ padicInertiaSubgroup p) (f : g ∈ X.PointwiseFixingSubgroup {v.t, v.b, v.y, X.c v.ρ, X.c (X.ev v.V v.t)}) : v.ShiftsReductionBy g 0 := by
  obtain ⟨-, -, sh, c, -⟩ := x
  have k g (f : g ∈ X.PointwiseFixingSubgroup {v.t, v.b, v.y, X.c v.ρ, X.c (X.ev v.V v.t)}) W (w : W ∈ v.P) : g • W ∈ v.P ∧ v.S (g • W) = X.res g (v.S W) ∧ X.ev (g • W) v.y = X.res g (X.ev W v.y) := by
    simp only [mem_Fx_iff_forall_apply_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, ← c_res_eq_apply_c, X.c.injective.eq_iff] at f
    obtain ⟨f1, f2, f3, f4, f5⟩ := f
    have e1 := ev_smul_apply_eq_res_ev w.1.1 g w.1.2.1
    have e2 := ev_smul_apply_eq_res_ev w.1.1 g ((sh.2.2.2.1 _ w.1.2.2).2.2 W ⟨w.1.1, w.1.2.1, rfl⟩).1
    have e3 := ev_smul_apply_eq_res_ev w.1.1 g (c W w).2.1
    rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
    refine ⟨⟨⟨Pl_smul_valuationSubring w.1.1 g, f1 ▸ apply_mem_smul_valuationSubring_iff.2 w.1.2.1, ?_⟩, ?_⟩, by rw [SheetVertexData.S, SheetVertexData.S, map_div₀, map_sub, e1, f4, f5], e3⟩
    · rw [mem_closedBall_iff_norm, e1, ← f5, ← map_sub, norm_padicAbsGaloisGroup_apply]
      exact mem_closedBall_iff_norm.1 w.1.2.2
    · rw [e2, ← map_one (X.res g), ← map_sub, norm_padicAbsGaloisGroup_apply]
      exact w.2
  have a := (wi p hp _).2.1.1 i
  refine ⟨Set.Subset.antisymm (by rintro _ ⟨W, w, rfl⟩; exact (k g f W w).1) fun W w => ⟨_, (k _ (inv_mem f) W w).1, smul_inv_smul g W⟩, fun W w => ?_⟩
  have s : ‖v.S W‖ ≤ 1 := by
    rw [SheetVertexData.S, norm_div]
    exact div_le_one_of_le₀ (mem_closedBall_iff_norm.1 w.1.2.2) (norm_nonneg _)
  rw [(k g f W w).2.1, (k g f W w).2.2, Nat.cast_zero, sub_zero]
  refine ⟨a _ s, a _ (not_lt.1 fun o => ?_)⟩
  have e : ‖X.ev W v.y‖ < ‖X.ev W v.y ^ p‖ := by
    rw [norm_pow]
    exact lt_self_pow₀ o (Fact.out : p.Prime).one_lt
  refine e.not_ge ?_
  rw [show X.ev W v.y ^ p = X.ev W v.y ^ p - X.ev W v.y - v.S W ^ 2 + v.S W ^ 2 + X.ev W v.y by ring]
  exact norm_add_le_of_norm_le₂ (norm_add_le_of_norm_le₂ ((c W w).2.2.trans o).le (by rw [norm_pow]; exact (pow_le_one₀ (norm_nonneg _) s).trans o.le)) le_rfl
def nearIdentityFilter (X : ClosedCurveField p) : Filter X.Au where
  sets := {A | HyperbolicCurves.HoldsNearIdentity₃ X (· ∈ A)}
  univ_sets := ⟨∅, Set.finite_empty, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨S, h, k⟩ l => ⟨S, h, fun s hs => l (k s hs)⟩
  inter_sets := fun ⟨S, h, k⟩ ⟨T, h', k'⟩ => ⟨S ∪ T, h.union h', fun s hs => ⟨k s (Fx_le_Fx_of_subset Set.subset_union_left hs), k' s (Fx_le_Fx_of_subset Set.subset_union_right hs)⟩⟩
theorem eventually_nearIdentityFilter_mem_fixing {S : Set X.Ω} (f : S.Finite) : ∀ᶠ g in nearIdentityFilter X, g ∈ X.PointwiseFixingSubgroup S := ⟨S, f, fun _ h => h⟩
theorem m3_of (lv : CurvesOverTowers.LevelsRanksParameters) (_ : CurvesOverTowers.EulerRankExistsUnique) (_ : CurvesOverTowers.SheetFunctionsSeriesZerosUnits) (_ : CurvesOverTowers.SheetWeierstrassFactorization) (wi : CurvesOverTowers.WildInertiaAndTameGroup) (a0 : CurvesOverTowers.A0) (_ : CurvesOverTowers.S3) (s4 : CurvesOverTowers.S4) (_ : CurvesOverTowers.F3) (s5 : CurvesOverTowers.S5) : CurvesOverTowers.M3 := by
  intro p pp X hp A U q n χ o k v nC hq nd hχ le hU oJ o1 hv A₀ j sub n0 h0 eu
  have qp : ¬ p ∣ q := fun d => nd (((Nat.prime_dvd_prime_iff_eq pp.out hq).1 d) ▸ dvd_mul_left p n)
  have : NeZero (n * p) := ⟨fun z => nd (z ▸ dvd_zero q)⟩
  obtain ⟨ξ, hξ⟩ := m3_xi p
  obtain ⟨r, hr⟩ := (wi p hp 1).2.2.1
  obtain ⟨τ, hτ, -⟩ := (a0 p hp).1 1 1 0 (by simp)
  simp only [pow_zero, pow_one, one_pow, one_mul, Nat.cast_one] at hτ
  obtain ⟨S, fS, eS, tS⟩ := U.lv
  obtain ⟨T, fT, hT⟩ := U.fin
  let U₀ : CurveWithCusps X := ⟨U.J, A₀.C, U.lv, fun V m => ⟨(A₀.st V m).1, fun s a => (A₀.st V m).2 s (j ▸ le.1.1 a)⟩, T, fT, fun V m => hT V (le.2 ▸ sub m)⟩
  have fin := (s5 p X hp A₀ U₀ q n χ o k v n0 hq nd h0 ⟨⟨j ▸ le.1.1, le.1.2.1, fun V a b s c d => (hU s).2 ⟨j ▸ c, (m3_iff.1 h0).2.2.2 V a b s c d⟩⟩, rfl⟩ (j ▸ hU) (j ▸ oJ) o1 (fun i => by
    obtain ⟨⟨a, b, c, d, e⟩, f⟩ := hv i
    rw [IsArtinSchreierVertex, j]
    exact ⟨⟨a, b, c, fun W w => ⟨mt (@sub W) (d W w).1, (d W w).2⟩, e⟩, f⟩) r ξ hr hξ).2 eu
  have dv := (s5 p X hp A U q n χ o k v nC hq nd hχ le hU oJ o1 hv r ξ hr hξ).1
  replace s4 := fun i h => s4 p X hp A U q n χ o k v nC hq nd hχ le hU oJ o1 hv r ξ i h hr hξ
  have co (a : ℕ) : χ (o ^ a) = a := by
    induction a with
    | zero => simpa using hχ.1 1 (one_mem _) 1 (one_mem _)
    | succ a ih => rw [pow_succ, hχ.1 _ (pow_mem oJ a) _ oJ, ih, o1, Nat.cast_succ]
  have cd s (a : s ∈ A.J) t (b : t ∈ A.J) : s⁻¹ * t ∈ U.J ↔ χ t = χ s := by
    have := hχ.1 s a _ (mul_mem (inv_mem a) b)
    rw [mul_inv_cancel_left] at this
    rw [hU, this, and_iff_right (mul_mem (inv_mem a) b), add_eq_left]
  have nm u (m : u ∈ A.J) : U.NormalisesGroupAndCusps u := ⟨fun s => by
    have := congrFun (m3_in hχ (inv_mem m)) s
    rw [conjAction_apply_eq, inv_inv] at this
    rw [hU, hU, this, mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m], fun V => le.2 ▸ ⟨fun a => by simpa using (A.st _ a).2 _ (inv_mem m), fun a => (A.st _ a).2 _ m⟩⟩
  obtain ⟨N, hN⟩ := ((eventually_all_finite fin (p := fun x N => q ^ N • x = 0) (l := atTop)).2 fun x ⟨⟨⟨_, a, b⟩, _⟩, _⟩ => (eventually_ge_atTop a).mono fun N l => by
    rw [← Nat.sub_add_cancel l, pow_add, mul_smul, b, smul_zero]).exists
  have E : ∀ V ∈ T, ∀ᶠ g in nearIdentityFilter X, V ∈ U.C → ∃ t ρ b, U.IsDiscSheet₂ t V ρ b ∧ g ∈ X.PointwiseFixingSubgroup {t} ∧ ∃ s ∈ U.J, (s * g) • V = V := fun V _ => eventually_imp_distrib_left.2 fun m => by
    obtain ⟨⟨t, ρ, b, sh⟩, e⟩ := (lv p X hp U).2.2.2.1 V (U.st V m).1
    exact ((eventually_nearIdentityFilter_mem_fixing (Set.finite_singleton t)).and e).mono fun g a => ⟨t, ρ, b, sh, a⟩
  show ∀ᶠ g in nearIdentityFilter X, _
  filter_upwards [show ∀ᶠ g in nearIdentityFilter X, _ from (lv p X hp A).2.2.1, show ∀ᶠ g in nearIdentityFilter X, _ from (lv p X hp U).2.2.1, eventually_nearIdentityFilter_mem_fixing fS, eventually_all.2 fun a : ZMod (n * p) => eventually_nearIdentityFilter_mem_fixing (fS.image (o ^ a.val :)),
    eventually_all.2 fun i => eventually_nearIdentityFilter_mem_fixing (S := {(v i).t, (v i).b, (v i).y, X.c (v i).ρ, X.c (X.ev (v i).V (v i).t)}) (Set.toFinite _), (eventually_all_finite fT).2 E] with g e1 e2 e3 e4 e5 e6 hg
  have uj s (m : s ∈ A.J) : s⁻¹ * (g⁻¹ * s * g) ∈ U.J := eS.ge (mem_Fx_iff_forall_apply_eq.2 fun x a => a.elim (fun a => by
    have c : s x = (o ^ (χ s).val) x := by
      have := congrArg (o ^ (χ s).val :) (mem_Fx_iff_forall_apply_eq.1 (eS.le ((cd _ (pow_mem oJ (χ s).val) s m).2 (by rw [co, ZMod.natCast_zmod_val]))) x (.inl a))
      rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
    have d := mem_Fx_iff_forall_apply_eq.1 (inv_mem (e4 (χ s))) _ ⟨x, a, c.symm⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 e3 x a, d]
    exact s.symm_apply_apply x) (mem_Fx_iff_forall_apply_eq.1 ((l1_cs A).1 (mul_mem (inv_mem m) ((m3_j e1).2 m))) x))
  have ig : IsInertiaFixingCharacter A χ g := ⟨e1, hg, funext fun s => (em _).elim (fun m => (cd s m _ ((m3_j e1).2 m)).1 (uj s m)) fun m => (hχ.2.1 _ (mt (m3_j e1).1 m)).trans (hχ.2.1 s m).symm⟩
  have cm h (d : IsPrimaryTorsionCharacter U q h) (a : ℕ) : cj RatModInt₂ (o ^ a) (cj RatModInt₂ g h) = cj RatModInt₂ g (cj RatModInt₂ (o ^ a) h) := by
    conv_rhs => rw [← m3_in d.1 (uj _ (pow_mem oJ a))]
    simp only [← m3_mul]
    congr 2
    group
  have key h (d : IsFaithfulTorsionCharacter U q (n * p) o h) : q ^ N • (cj RatModInt₂ g h - h) = 0 := by
    refine hN _ ⟨⟨m3_sub (U := U) (U₀ := U₀) rfl (isPrimaryTorsionCharacter_conj_of_normalizes e2 d.1) d.1 fun V a b _ s m e => ?_, ?_⟩, fun i a => ?_⟩
    · obtain ⟨u, c, f⟩ := hT V b
      obtain ⟨t, ρ, y, sh, gt, w, x, z⟩ := e6 _ f ((U.st V b).2 u c)
      have := m3_res hp qp sh d.1 (g := w * g) (fun s m => by simpa [mul_assoc] using (m3_j e2).2 (mul_mem (mul_mem (inv_mem x) m) x)) (by rwa [map_mul, res_eq_one_iff_fixes_Cs.2 ((l1_cs U).1 x), one_mul])
        (mem_Fx_iff_forall_apply_eq.1 (mul_mem (sh.2.1 x) gt) t rfl) z (s := u⁻¹⁻¹ * s * u⁻¹) (mul_mem (mul_mem (inv_mem (inv_mem c)) m) (inv_mem c)) (by simp [mul_smul, e])
      change cj RatModInt₂ u⁻¹ (cj RatModInt₂ (w * g) h) s = cj RatModInt₂ u⁻¹ h s at this
      rwa [m3_mul, m3_in (isPrimaryTorsionCharacter_conj_of_normalizes e2 d.1).1 x, m3_in (isPrimaryTorsionCharacter_conj_of_normalizes e2 d.1).1 (inv_mem c), m3_in d.1.1 (inv_mem c)] at this
    · have (f : ℤ[X]) : aeval (cj RatModInt₂ o) f (cj RatModInt₂ g h) = cj RatModInt₂ g (aeval (cj RatModInt₂ o) f h) := by
        induction f using Polynomial.induction_on' with
        | add a b u w => simp only [map_add, LinearMap.add_apply, u, w]
        | monomial a b => simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, m3_pow, cm h d.1]
      rw [map_sub, this, d.2, map_zero, sub_zero]
    · rw [map_sub, cm h d.1]
      have d1 := isPrimaryTorsionCharacter_conj_of_normalizes (nm _ (pow_mem oJ a)) d.1
      generalize cj RatModInt₂ (o ^ a) h = h at d1
      have d2 := isPrimaryTorsionCharacter_conj_of_normalizes e2 d1
      have d3 := m3_sub rfl d2 d1 fun V _ a b => absurd a b
      obtain ⟨⟨c, c1, -⟩, c2⟩ := s4 i _ d1
      obtain ⟨⟨c', c3, -⟩, c4⟩ := s4 i _ d3
      have c5 := (c4 c' c3).1 _ c d1 c1
      rw [sub_add_cancel] at c5
      obtain rfl : c' = 0 := add_eq_right.1 ((s4 i _ d2).1.unique c5 ((c2 c c1).2 g 0 τ ig (m3_ac hp wi (hv i).1 hg (e5 i)) hτ))
      exact c3
  have (m : ℕ) h (d : IsFaithfulTorsionCharacter U q (n * p) o h) : ∃ h', IsFaithfulTorsionCharacter U q (n * p) o h' ∧ q ^ m • h' = h := by
    induction m with
    | zero => exact ⟨h, d, by simp⟩
    | succ m ih =>
      obtain ⟨_, a, rfl⟩ := ih
      obtain ⟨x, b, rfl⟩ := dv _ a
      exact ⟨x, b, by rw [pow_succ, mul_smul]⟩
  intro h d
  obtain ⟨x, b, rfl⟩ := this N h d
  rw [map_nsmul, ← sub_eq_zero, ← smul_sub, key x b]
end ProPGrothendieck.CurvesOverTowers
