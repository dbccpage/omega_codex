import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.GaussNormContinuity
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
open C.Rec
open P.Phase (frobeniusZPow frobenius_frobenius frobeniusIterate_zero frobeniusIterate_natCast frobenius_pow_prime_pow norm_frobeniusIterate pw)
open Tower₄ (TiltCp co)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z : Set (Pt p R)}
open Per

variable (U) in
theorem lam_lin_unif : ∃ l < 1, ‖U.π‖ ≤ l ∧ ∀ {T : Type} [NormedField T] [IsUltrametricDist T] [IsAlgClosed T] [CharP T p] {r} (P : Per U r) (x : T) t,
    ‖x‖ < 1 → P.N t (P.tm (x ^ (p ^ U.f - 1))) = ‖U.π‖ → P.N t (P.mon 1 x⁻¹ * P.lam 1 x - P.lin (-x ^ (p ^ U.f - 1))) ≤ l * ‖U.π‖ := by
  have q := one_lt_q U
  have lp := ell_pos U
  have pp := pi_pos U
  obtain ⟨l, L, l1⟩ := exists_between (max_lt U.lt (max_lt (Real.rpow_lt_one (z := Real.exp (ell U) - 1) pp.le U.lt (by simpa))
    (Real.rpow_lt_one (z := 1 - Real.exp (-ell U)) pp.le U.lt (by simpa))))
  simp only [max_lt_iff] at L
  refine ⟨l, l1, L.1.le, fun P x t x1 h => ?_⟩
  have x0 : x ≠ 0 := ne_zero_pow (by omega) (break_ne h)
  have succ k : fr U k x * fr U k (x ^ (p ^ U.f - 1)) = fr U (k + 1) x := by rw [fr_succ, map_pow, mul_pow_sub_one (by omega)]
  obtain ⟨u, hu⟩ : ∃ u : ℤ → ℝ, ∀ k, P.N t (P.term 1 x k) = u k := ⟨_, fun _ => rfl⟩
  have pos k : 0 < u k := by rw [← hu, N_term]; positivity
  have step (k : ℤ) : u (k + 1) = ‖U.π‖ ^ (Real.exp (k * ell U) - 1) * u k := by
    rw [← hu, ← hu, term_eq, term_eq, N_mon, N_mon, ← succ, map_mul, map_mul, N_fr (x := x ^ _), gaussNorm_teichmuller_eq_rpow (t + k * ell U) t, h,
      Real.rpow_sub_one pp.ne']
    simp only [Nat.cast_one, mul_one, zpow_neg, zpow_add_one₀ pp.ne', add_sub_cancel_left]; ring
  have up (k) (le : k + 1 ≤ 0) : u k ≤ l * u (k + 1) := by
    rw [← (inv_mul_eq_iff_eq_mul₀ (by positivity)).2 (step k), ← Real.rpow_neg pp.le]; rify at le
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_ge pp U.lt.le (by rw [neg_sub]; gcongr; nlinarith)).trans L.2.2.le) (pos _).le
  have down (k) (le : 1 ≤ k) : u (k + 1) ≤ l * u k := by
    rw [step]; rify at le
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_ge pp U.lt.le (by gcongr; nlinarith)).trans L.2.1.le) (pos _).le
  have mid : u 1 ≤ u 0 := by simpa using (step 0).le
  have le1 k := mul_le_of_le_one_left (pos k).le l1.le
  have l0 := pp.trans L.1
  have rest k : l * u k ≤ l * u 0 := by
    gcongr
    exact Int.inductionOn' k 0 le_rfl (fun k le ih => le.eq_or_lt.elim (by rintro rfl; exact mid) fun l => (down k l).trans ((le1 _).trans ih))
      fun k le ih => (up (k - 1) (by omega)).trans ((le1 _).trans (by simpa))
  have : P.N t (P.lam 1 x - P.mon (-1) x * P.lin (-x ^ (p ^ U.f - 1))) ≤ l * u 0 := by
    obtain ⟨s, le, e⟩ := ((eventually_ge_atTop {0, 1}).and ((sums_lam (P := P) one_ne_zero x1 t).eventually_le_const (mul_pos l0 (pos 0)))).exists
    refine ntr e (ntr (v := ∑ k ∈ {0, 1}, P.term 1 x k) ?_ (le_trans ?_ (mul_le_mul_of_nonneg_right L.1.le (pos 0).le)))
    · rw [← Finset.sum_sdiff_eq_sub le]
      refine gaussNorm_sum_le₂ (mul_pos l0 (pos 0)).le fun k hk => ?_
      obtain l | l : k + 1 ≤ 0 ∨ 1 ≤ k - 1 := by simp at hk; omega
      · rw [hu]; exact (up k l).trans (rest _)
      · simpa [hu] using (down _ l).trans (rest _)
    · rw [← hu, term_eq, mon] at mid
      refine gaussNorm_le_of_eq (gaussNorm_sub_le_symm (norm_smul_teichmuller_add_sub_le (z := -fr U 1 x) mid (by simpa [N_smul, P.NormTeichmuller] using mid))) ?_
      rw [lin, mul_sub, mon_mul, mon_mul, mul_neg, show x * x ^ (p ^ U.f - 1) = fr U 1 x by simpa using succ 0]; simp [term_eq, mon, -zpow_neg]
  refine gaussNorm_le_of_eq (((P.N t).map_mul (P.mon 1 x⁻¹) _).trans_le ((mul_le_mul_of_nonneg_left this (apply_nonneg _ _)).trans_eq ?_)) ?_
  · rw [mul_left_comm, ← hu, ← map_mul, term_eq, mon_mul]; simp [x0, N_mon]
  · rw [mul_sub, ← mul_assoc, mon_mul]; simp [x0, mon]

def loc {A : Type*} [CommRing A] (S : Subring A) (x : S) : Subring A where
  carrier := {w | ∃ k : ℕ, x.1 ^ k * w ∈ S}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by simp
  mul_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, by convert mul_mem a b using 1; ring⟩
  add_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, by convert add_mem (mul_mem a (pow_mem x.2 l)) (mul_mem b (pow_mem x.2 k)) using 1; ring⟩

theorem le_loc {A : Type*} [CommRing A] {S : Subring A} {x : S} : S ≤ loc S x := fun _ h => ⟨0, by simpa⟩

theorem teichmuller_mem_good (x : tilt U Z) : (fun ξ : GeometricPointOver Z => (ut U ξ.Ω).P.tm (x.1 ξ)) ∈ good _ (tilt_src U Z).le := fun _ _ e =>
  ⟨_, Algebra.subset_adjoin ⟨x, rfl⟩, fun _ _ _ => gaussNorm_le_of_eq (u := 0) (by simp [e.le]) (sub_self _)⟩

def mero (x : tilt U Z) : Subring (∀ ξ : GeometricPointOver Z, (ut U ξ.Ω).P.B) := loc (good _ (tilt_src U Z).le).toSubring ⟨_, teichmuller_mem_good x⟩

section
variable {x : tilt U Z} {w y : ∀ ξ : GeometricPointOver Z, (ut U ξ.Ω).P.B}

theorem teichmuller_mem_meromorphic {h} (m : h ∈ loc _ x) : (fun ξ : GeometricPointOver Z => (ut U ξ.Ω).P.tm (h ξ)) ∈ mero x :=
  m.imp fun k m => by
    have := teichmuller_mem_good ⟨_, m⟩
    simp only [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow] at this
    exact this

theorem smul_mero (k : K) (m : w ∈ mero x) : k • w ∈ mero x :=
  m.imp fun _ m => by rw [mul_smul_comm]; exact Subalgebra.smul_mem _ m k

variable (inv : x.1⁻¹ ∈ loc _ x) {t : GeometricPointOver Z → ℝ} {a l : ℝ} (ge : ∀ ξ, a ≤ t ξ) (br : ∀ ξ, (ut U ξ.Ω).P.N (t ξ) ((ut U ξ.Ω).P.tm (x.1 ξ)) = ‖U.π‖)
  (hy : y ∈ mero x) (l0 : ‖U.π‖ ≤ l) (l1 : l < 1) (sim : ∀ ξ, (ut U ξ.Ω).P.N (t ξ) (y ξ - (ut U ξ.Ω).P.lin (x.1 ξ)) ≤ l * ‖U.π‖)
include inv ge br hy l0 l1 sim

theorem div_step (m : w ∈ mero x) (e : 0 < ε) : ∃ g ∈ mero x, ∃ h ∈ loc _ x, ∀ ξ, ∀ δ ≥ ε, (ut U ξ.Ω).P.N (t ξ) (w ξ) ≤ δ →
    (ut U ξ.Ω).P.N (t ξ) (w ξ - y ξ * g ξ - (ut U ξ.Ω).P.tm (h ξ)) ≤ l * δ := by
  have pp := pi_pos U
  have x0 ξ := break_ne (br ξ)
  have zp (i : ℤ) : x.1 ^ i ∈ loc _ x := by
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · simpa using pow_mem (le_loc (x := x) x.2) n
    · simpa using pow_mem inv n
  have (i : ℤ) : ∃ g ∈ mero x, ∀ ξ, (ut U ξ.Ω).P.lin (x.1 ξ) * g ξ = U.π ^ i • 1 - (ut U ξ.Ω).P.tm (x.1 ξ ^ i) := by
    have E (ξ) (i : ℤ) : (ut U ξ.Ω).P.lin (x.1 ξ) * (ut U ξ.Ω).P.tm (x.1 ξ ^ i) = U.π • (ut U ξ.Ω).P.tm (x.1 ξ ^ i) - (ut U ξ.Ω).P.tm (x.1 ξ ^ (i + 1)) := by
      rw [add_comm, zpow_one_add₀ (x0 ξ)]; simp [lin, mon, sub_mul]
    refine Int.inductionOn' i 0 ⟨0, zero_mem _, by simp⟩ (fun i _ ⟨g, m, h⟩ => ⟨_, add_mem (smul_mero U.π m) (teichmuller_mem_meromorphic (zp i)), fun ξ => ?_⟩)
      fun i _ ⟨g, m, h⟩ => ⟨_, smul_mero U.π⁻¹ (sub_mem m (teichmuller_mem_meromorphic (zp (i - 1)))), fun ξ => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, mul_add, mul_smul_comm, h, E, zpow_add_one₀ U.ne]; module
    · simp only [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, mul_sub, mul_smul_comm, h, E, zpow_sub_one₀ U.ne, sub_add_cancel, sub_sub_sub_cancel_right]
      rw [smul_sub, inv_smul_smul₀ U.ne]; module
  choose g gm hg using this
  obtain ⟨s, c, cm, H⟩ : ∃ (s : Finset ℤ) (c : ℤ → _), (∀ i, c i ∈ loc _ x) ∧ ∀ ξ, (ut U ξ.Ω).P.N (t ξ) (w ξ - ∑ i ∈ s, U.π ^ i • (ut U ξ.Ω).P.tm (c i ξ)) ≤ l * ε := by
    obtain ⟨k, m⟩ := m
    obtain ⟨s, c, H⟩ := (tilt_src U Z).digits m a (mul_pos (pow_pos pp k) (mul_pos (pp.trans_le l0) e))
    refine ⟨s, _, fun i => mul_mem (pow_mem inv k) (le_loc (c i).2), fun ξ => le_of_mul_le_mul_left (le_of_eq_of_le ?_ (H ξ _ (ge ξ))) (pow_pos pp k)⟩
    rw [← br ξ, ← map_pow, ← map_mul, mul_sub, Finset.mul_sum]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [mul_smul_comm, ← map_pow, ← map_mul, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ (x0 ξ))]; rfl
  refine ⟨_, sum_mem fun i (_ : i ∈ s) => mul_mem (gm i) (teichmuller_mem_meromorphic (cm i)), _, sum_mem fun i (_ : i ∈ s) => mul_mem (zp i) (cm i), fun ξ δ d b => ?_⟩
  have d0 := e.le.trans d
  have lp := pp.le.trans l0
  have H := (H ξ).trans (mul_le_mul_of_nonneg_left d lp)
  have A := nle (gaussNorm_sub_le_symm (H.trans (mul_le_of_le_one_left d0 l1.le))) b
  have B (i) (m : i ∈ s) := (N_break (br ξ)).symm.trans_le ((orth _ _ s (c · ξ) i m).trans A)
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
  have E : (ut U ξ.Ω).P.lin (x.1 ξ) * ∑ i ∈ s, g i ξ * (ut U ξ.Ω).P.tm (c i ξ) =
      ∑ i ∈ s, U.π ^ i • (ut U ξ.Ω).P.tm (c i ξ) - ∑ i ∈ s, (ut U ξ.Ω).P.tm (x.1 ξ ^ i * c i ξ) := by
    simp [Finset.mul_sum, ← mul_assoc, hg, sub_mul]
  generalize ∑ i ∈ s, g i ξ * (ut U ξ.Ω).P.tm (c i ξ) = G at E
  have C := gaussNorm_le_of_eq (gaussNorm_sub_le A (gaussNorm_sum_le₂ d0 B)) E
  rw [map_mul, N_lin, br, max_self] at C
  refine gaussNorm_le_of_eq (gaussNorm_sub_le (v := (y ξ - (ut U ξ.Ω).P.lin (x.1 ξ)) * G) (gaussNorm_sub_le H ((gaussNorm_teichmuller_sum_sub_le d0 B).trans (by gcongr))) ?_) (by linear_combination -E)
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_right (sim ξ) (apply_nonneg _ _)).trans (by rw [mul_assoc]; gcongr)

theorem div_teich (one : ∀ ξ, Q (t ξ) (y ξ) 1 = 1) (m : w ∈ good _ (tilt_src U Z).le) (e : 0 < ε) :
    ∃ h ∈ loc _ x, ∀ ξ, ∀ δ ≥ ε, (ut U ξ.Ω).P.N (t ξ) ((ut U ξ.Ω).P.tm (h ξ)) ≤ δ ↔ Q (t ξ) (y ξ) (w ξ) ≤ δ := by
  obtain ⟨B, B0, hB⟩ := bounded _ (tilt_src U Z).le (m a 1 one_pos)
  have lp := (pi_pos U).trans_le l0
  have S {g} (i : g ∈ mero x) := div_step inv ge br hy l0 l1 sim (sub_mem (show w ∈ mero x from le_loc m) (mul_mem hy i)) e
  simp only [Pi.sub_apply, Pi.mul_apply, sub_sub (w _) (y _ * _) (y _ * _), ← mul_add] at S
  have (n : ℕ) : ∃ g ∈ mero x, ∀ ξ, ∀ δ ≥ ε, Q (t ξ) (y ξ) (w ξ) ≤ δ → B * l ^ n ≤ δ → (ut U ξ.Ω).P.N (t ξ) (w ξ - y ξ * g ξ) ≤ δ := by
    induction n with
    | zero => exact ⟨0, zero_mem _, fun ξ δ _ _ => by simpa using (hB ξ _ (ge ξ)).trans⟩
    | succ n ih =>
      obtain ⟨g, i, H⟩ := ih
      obtain ⟨g', i', h, -, S⟩ := S i
      refine ⟨_, add_mem i i', fun ξ δ d q b => ?_⟩
      have le := le_div_self (e.le.trans d) lp l1.le
      have := (S ξ _ (le_trans d le) (H ξ _ (le_trans d le) (q.trans le) (by rwa [le_div_iff₀ lp, mul_assoc]))).trans_eq (mul_div_cancel₀ _ lp.ne')
      exact nle this ((quotientNorm_teichmuller (one ξ)).symm.trans_le (qle (quotientNorm_sub_le_symm ((Q_le _).trans (gaussNorm_le_of_eq this (sub_right_comm ..)))) q))
  obtain ⟨n, b⟩ := exists_pow_lt_of_lt_one (div_pos e B0) l1
  obtain ⟨g, i, H⟩ := this n
  obtain ⟨g', -, h, m, S⟩ := S i
  have A (ξ δ) (d : ε ≤ δ) (q) : Q (t ξ) (y ξ) (w ξ - (ut U ξ.Ω).P.tm (h ξ)) < δ := (Q_le _).trans_lt
    ((gaussNorm_le_of_eq (S ξ δ d (H ξ δ d q (((le_div_iff₀' B0).1 b.le).trans d))) (sub_right_comm ..)).trans_lt (mul_lt_of_lt_one_left (e.trans_le d) l1))
  refine ⟨h, m, fun ξ δ d => ?_⟩
  rw [← quotientNorm_teichmuller (one ξ)]
  exact ⟨fun k => not_lt.1 fun n => n.not_ge ((quotientNorm_eq_of_sub_lt ((quotientNorm_sub_le_symm le_rfl).trans_lt (A ξ _ (le_trans d n.le) le_rfl))).symm.trans_le k), fun q => qle (quotientNorm_sub_le_symm (A ξ δ d q).le) q⟩

end

theorem div {w} (hw : w ∈ locallyDigitFamilies U Z) (c : IsCompact Z) (x : tilt U Z) (u : R) (hu : ∀ ξ, ‖x.1 ξ‖ = ‖ξ.φ u‖) (ne : ∀ z ∈ Z, z u ≠ 0) (x1 : ∀ ξ, ‖x.1 ξ‖ < 1) :
    ∃ f : Pt p R → ℝ, (∀ n : ℕ, ∀ ε > 0, ∃ (a : R) (k : ℕ), ∀ z ∈ Z, |(z a / z u ^ k) ^ p ^ n - f z| ≤ ε) ∧
      ∀ (ξ : GeometricPointOver Z) j, w _ ξ.φ ∈ (ut U ξ.Ω).P.E (j + 1) → (f (.of ξ.φ) = 0 ↔ ∃ r ∈ (ut U ξ.Ω).P.E j, w _ ξ.φ = (ut U ξ.Ω).P.lam 1 (x.1 ξ) * r) := by
  classical
  have pp := pi_pos U
  have I (z) (m : z ∈ Z) : z u ∈ Set.Ioo 0 1 := ⟨(z.nonneg u).lt_of_ne' (ne z m), by
    obtain ⟨Ω, φ, rfl⟩ := z.exists_geo; exact (hu ⟨Ω, φ, m⟩).symm.trans_lt (x1 _)⟩
  have x0 (ξ) : x.1 ξ ≠ 0 := norm_ne_zero_iff.1 ((hu ξ).trans_ne (ne _ ξ.mem))
  obtain ⟨l, l1, l0, L⟩ := lam_lin_unif U
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 (Nat.sub_pos_of_lt (one_lt_q U))
  rw [hq] at L
  obtain ⟨t, B, hB, br⟩ : ∃ (t : GeometricPointOver Z → ℝ) (B : ℝ), (∀ ξ, |t ξ| ≤ B) ∧ ∀ ξ, (ut U ξ.Ω).P.N (t ξ) ((ut U ξ.Ω).P.tm (x.1 ξ ^ (q + 1))) = ‖U.π‖ := by
    have z0 z m := pow_pos (I z m).1 (q + 1)
    have z1 z m := pow_lt_one₀ (I z m).1.le (I z m).2 q.add_one_ne_zero
    have pos z m := Real.logb_pos_of_base_lt_one (z0 z m) (z1 z m) pp U.lt
    obtain ⟨B, h⟩ := c.exists_bound_of_continuousOn (f := fun z => Real.log (.logb (z u ^ (q + 1)) ‖U.π‖))
      (.log (continuousOn_const.div (.log ((Pt.continuous_val u).pow (q + 1)).continuousOn fun z m => (z0 z m).ne') fun z m => (Real.log_neg (z0 z m) (z1 z m)).ne) fun z m => (pos z m).ne')
    refine ⟨_, B, fun ξ => h _ ξ.mem, fun ξ => ?_⟩
    rw [NormTeichmuller, Real.exp_log (pos _ ξ.mem), norm_pow, hu]
    exact Real.rpow_logb (z0 _ ξ.mem) (z1 _ ξ.mem).ne pp
  have L ξ := L _ _ _ (x1 ξ) (br ξ)
  have br ξ : (ut U ξ.Ω).P.N (t ξ) ((ut U ξ.Ω).P.tm (-x.1 ξ ^ (q + 1))) = ‖U.π‖ := by rw [← br ξ, NormTeichmuller, NormTeichmuller, norm_neg]
  let y (ξ : GeometricPointOver Z) := (ut U ξ.Ω).P.mon 1 (x.1 ξ)⁻¹ * (ut U ξ.Ω).P.lam 1 (x.1 ξ)
  have S ξ : Simple (t ξ) l (y ξ) := (simple_lin (br ξ)).sim (by rw [Sim, N_lin, br, max_self]; exact L ξ) l0 l1
  have inv : x.1⁻¹ ∈ loc _ (-x ^ (q + 1)) := ⟨1, by convert (-x ^ q).2 using 1; ext ξ; simp [pow_succ, x0]⟩
  have hy : y ∈ mero (-x ^ (q + 1)) := by
    obtain ⟨a, l, b⟩ := c.exists_forall_le' (Pt.continuous_val u).neg.continuousOn (a := -1) fun z m => neg_lt_neg (I z m).2
    have := (tilt_src U Z).sec (j := 1) (fun _ => x) fun _ => ⟨_, neg_lt.1 l, fun ξ => (hu ξ).trans_le (le_neg.1 (b _ ξ.mem))⟩
    convert mul_mem (smul_mero U.π (teichmuller_mem_meromorphic inv)) (le_loc this) using 1
    ext ξ; simp [y, mon, sec]
  let F (Ω φ) := if m : .of φ ∈ Z then Q (t ⟨Ω, φ, m⟩) (y ⟨Ω, φ, m⟩) (w Ω φ) ^ (Real.exp (t ⟨Ω, φ, m⟩))⁻¹ else 0
  have hF (ξ : GeometricPointOver Z) : F _ ξ.φ = Q (t ξ) (y ξ) (w _ ξ.φ) ^ (Real.exp (t ξ))⁻¹ := dif_pos ξ.mem
  have A (n : ℕ) (ε) (e : ε > 0) : ∃ (a : R) (k : ℕ), ∀ ξ : GeometricPointOver Z, |(‖ξ.φ a‖ / ‖ξ.φ u‖ ^ k) ^ p ^ n - F _ ξ.φ| ≤ ε := by
    obtain ⟨V, m, hw⟩ := eventually_smallSets.1 (hw Z le_rfl c)
    have e1 := lt_min e one_pos
    obtain ⟨h, ⟨k, m⟩, H⟩ := div_teich (x := -x ^ (q + 1)) (by convert neg_mem (pow_mem inv (q + 1)) using 1; ext; simp) (fun ξ => (abs_le.1 (hB ξ)).1)
      br hy l0 l1 L (fun ξ => (S ξ).one) (hw Z (le_inf principal_le_nhdsSet le_rfl m)) (Real.rpow_pos_of_pos e1 (Real.exp B))
    obtain ⟨k, m⟩ : ∃ k : ℕ, ((x ^ k) ^ p ^ n).1 * h ∈ tilt U Z := by
      obtain ⟨b, e⟩ := (pow_dvd_pow_of_dvd (neg_dvd.2 (dvd_refl (x ^ (q + 1)))) k).pow (NeZero.ne (p ^ n))
      exact ⟨(q + 1) * k, by rw [pow_mul, e, Subring.coe_mul, mul_right_comm]; exact mul_mem m b.2⟩
    obtain ⟨r, r0, hr⟩ := c.exists_forall_le' (Pt.continuous_val u).continuousOn fun z m => (I z m).1
    obtain ⟨a, ha⟩ := tilt_near (ε := (r ^ k) ^ p ^ n * ε) ⟨_, m⟩ n (by positivity)
    refine ⟨a, k, fun ξ => ?_⟩
    rw [hF]
    refine abs_le_of (by positivity) (Real.rpow_nonneg Q_nonneg _) e fun δ d => ?_
    have hr : r ≤ ‖ξ.φ u‖ := hr _ ξ.mem
    have pos := pow_pos (pow_pos (r0.trans_le hr) k) (p ^ n)
    have d0 := e.le.trans d
    rw [div_pow, div_le_iff₀' pos, ha ξ _ (by gcongr), Real.rpow_inv_le_iff_of_pos Q_nonneg d0 (Real.exp_pos _), ← H ξ _
      ((Real.rpow_le_rpow_of_exponent_ge e1 (min_le_right _ _) (Real.exp_le_exp.2 (abs_le.1 (hB ξ)).2)).trans
        (Real.rpow_le_rpow e1.le (min_le_of_left_le d) (Real.exp_pos _).le)), NormTeichmuller, Real.rpow_le_rpow_iff (norm_nonneg _) d0 (Real.exp_pos _)]
    simp [hu, pos]
  refine ⟨down F, fun n ε e => (A n ε e).imp fun a => .imp fun k => down_le (m := fun z => (z a / z u ^ k) ^ p ^ n), fun ξ j m => ?_⟩
  have un : IsUnit ((ut U ξ.Ω).P.mon 1 (x.1 ξ)⁻¹) := isUnit_mon (inv_ne_zero (x0 ξ))
  have S := (S ξ).unit un.unit⁻¹.isUnit
  rw [← mul_assoc, un.val_inv_mul, one_mul] at S
  rw [down_eq (F := F) (fun ε e => let ⟨a, k, h⟩ := A 0 ε e; ⟨fun z => (z a / z u ^ k) ^ p ^ 0, h⟩) ξ, hF, Real.rpow_eq_zero Q_nonneg (by positivity), Q_unit un]
  exact ⟨S.divide (lam_mem _ one_ne_zero (x1 ξ)) m, fun ⟨r, _, e⟩ => Q_dvd ⟨r, e⟩⟩

end ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
