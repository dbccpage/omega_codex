import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.FixedZeros
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.TameTower

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem valuation_le_parameter_of_inertia_fixed (ev : PlaceValuesAndConjugacy) {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) {X : ClosedCurveField p} {T y : X.Ω} (ht : Transcendental (Qb p) T) {V : X.ValuationRings} (hV : V ∈ X.PP T {0})
    (hy : ∀ s ∈ X.PointwiseFixingSubgroup (insert T X.ConstantField₃), s • V = V → s y = y) (l : V.valuation y < 1) : V.valuation y ≤ V.valuation T := by
  rcases eq_or_ne y 0 with rfl | y0
  · simp
  obtain ⟨N, N0, hN⟩ := ab_val ht y0
  obtain ⟨k, hk⟩ := hN V hV
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq T (Nat.pos_of_ne_zero N0)
  have hr : Transcendental (Qb p) r := fun a => ht (a.pow N)
  have r0 : r ≠ 0 := fun e => hr (e ▸ isAlgebraic_zero)
  have e1 : V.valuation (r ^ k) = V.valuation y ^ (1 : ℤ) := by
    rw [zpow_one, ← pow_left_inj₀ zero_le zero_le N0, hk, map_pow, map_zpow₀, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have pp : ∀ W ∈ X.PP (r ^ N) {0}, W ∈ X.PP r {0} := fun W w => by
    have m := bas_mem_of_pow N0 w.2.1
    exact ⟨w.1, m, pow_eq_zero_iff N0 |>.1 ((place_ev_pow w.1 m N).symm.trans w.2.2)⟩
  have m : r ^ k ∈ IntermediateField.adjoin (Qb p) {r ^ N} := (mem_adjoin_iff_fixed ht).2 fun s hs => by
    obtain ⟨g, g1, g2⟩ := (((ev p X h2).2 r hr).2.1 0).2 _ (pp _ (smul_mem_PP_of_mem_Fx_insert_Cs hs hV)) V (pp _ hV)
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 g1
    obtain ⟨b1, b2⟩ := mem_Fx_insert_Cs_iff.1 hs
    obtain ⟨z, hz⟩ : s r / r ∈ X.ConstantField₃ := isAlgebraic_Qb_iff_mem_Cs.1 (IsAlgebraic.of_pow (Nat.pos_of_ne_zero N0) (by
      rw [div_pow, ← map_pow, b1, div_self (pow_ne_zero _ r0)]; exact isAlgebraic_one))
    rw [eq_div_iff r0] at hz
    have c2 : ∀ a, (g * s) (X.c a) = X.c a := fun a => by rw [AlgEquiv.mul_apply, b2, a2]
    rw [← mul_smul] at g2
    have := (ab_one hV.1 y0 e1 (mem_Fx_insert_Cs_iff.2 ⟨hy _ (mem_Fx_insert_Cs_iff.2 ⟨by rw [AlgEquiv.mul_apply, b1, map_pow, a1], c2⟩) g2, c2⟩) g2).2
    rw [map_zpow₀, AlgEquiv.mul_apply, ← hz, map_mul, a1, a2, mul_zpow, mul_div_cancel_right₀ _ (zpow_ne_zero _ r0), ← map_zpow₀, placeValue_const hV.1] at this
    rw [map_zpow₀, ← hz, mul_zpow, ← map_zpow₀, this, map_one, one_mul]
  obtain ⟨n, hn⟩ := ab_rat ht hV m (zpow_ne_zero _ r0)
  rw [e1, zpow_one] at hn
  have t1 := (ev_eq_zero_iff_valuation_lt_one hV.1 hV.2.1).1 hV.2.2
  have t0 : 0 < V.valuation (r ^ N) := (Valuation.pos_iff _).2 (pow_ne_zero _ r0)
  rw [hn] at l ⊢
  simpa using zpow_le_zpow_right_of_le_one₀ t0 t1.le (show 1 ≤ n from (zpow_lt_one_iff_right_of_lt_one₀ t0 t1).1 l)
theorem r1_row {p h : ℕ} {C : Type} [NormedField C] [CharZero C] [Algebra SeriesGrowthTranscendence.Ab C] {α y : Ix h → C} {Φ θ c c' F} (r : Row p α y Φ θ c F) (l : c ≤ c') : Row p α y Φ θ c' F :=
  { r with
    gr := fun i j n a k m => by
      have := r.gr i j n a 1 0
      simp only [one_mul, pow_one] at this
      refine (r.gr i j n a k m).trans ?_
      rw [one_mul, one_mul]
      exact pow_le_pow_left₀ (le_trans (by positivity) this) (mul_le_mul_of_nonneg_right l (by positivity)) k }
theorem r1_co {h : ℕ} {C : Type} [NormedField C] (y : Ix h → C) {c : ℝ} (b : ∀ β, ‖β‖ ≤ 1 → ‖sy y β‖ ≤ c) (i : Ix h) : ‖y i‖ ≤ c := by
  rcases i with i | i
  · simpa [sy, Pi.single_apply] using b (Pi.single (.inr i) 1) (by simp [Pi.norm_single])
  · simpa [sy, Pi.single_apply] using b (Pi.single (.inl i) 1) (by simp [Pi.norm_single])
theorem r1_two {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) : ‖(2 : ℂ_[p])‖ = 1 := by
  have : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 h2)
  rwa [← norm_algebraMap' ℂ_[p], map_natCast] at this

theorem lp_R1 : W0 → CocyclesWithGivenValues → FieldNaturality → CornerIsLinearForm → GG → ZeroOrderStatement → ReductionRowsStatement → SmallJetsAtZeros → R1 := by
  intro w _ hf ht gg ze rw bn p _ _ h2
  obtain ⟨c1, hc⟩ := rw p h2
  obtain ⟨c2, hb⟩ := bn p h2
  obtain ⟨_, hT⟩ := ht p h2
  refine ⟨max (p ^ 12) (max c1 c2), fun Q _ _ _ _ _ g h S O x hp hs hh n U G α η gz => ?_⟩
  have ⟨ha, η0, hG, fo, z, _⟩ := gz
  have pv := fun j => mem_PP_compl_of_mem_Sp (U j).ok (U j).ok.2.1
  have a0 : Fin n → α ≠ 0 := fun j e => by
    obtain ⟨W, w1, w2⟩ := ((U j).ok.2.2.2.1 (S.X.ev (U j).V S.t + (U j).ρ) (by simp)).2.1
    have k := radius_mul_norm_corner_le hf gg h2 x hp hs (U j) α W w1
    rw [fo _ _ W (mem_PP_compl_of_mem_Sp (U j).ok w1), e, norm_zero, mul_zero, UniformSpace.Completion.norm_coe] at k
    have k' := (z j).2 W w1
    rw [w2, add_sub_cancel_left] at k'
    have r0 : 0 < ‖(U j).ρ‖ := norm_pos_iff.2 (U j).ok.1
    nlinarith [mul_pos η0 r0]
  have hy : ∀ j, ∃ y, (U j).IsSheetSymplecticDualVector (fun i => (x i : Q)) y := fun j => by
    obtain ⟨y, e⟩ := (hT Q g h S O x hp hs hh).2.1 (U j).f (U j).v _ (pv j)
    refine ⟨((U j).ρ : ℂ_[p]) • y, fun β => ?_⟩
    rw [← e, sy, sy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  choose y hy using hy
  have hv : ∀ j, (U j).V.valuation (G (U j).f (U j).v) ≤ (U j).V.valuation (S.t - S.X.c (S.X.ev (U j).V S.t)) ^ 1 := fun j => by
    have v := (pv j).1
    rw [pow_one]
    refine valuation_le_parameter_of_inertia_fixed w.ev h2 (fun a => S.tr (by simpa [c_eq_algebraMap₂] using a.add (isAlgebraic_algebraMap (S.X.ev (U j).V S.t))))
      ⟨v, sub_mem (pv j).2.1 (c_mem_valuationSubring v _), by rw [place_ev_sub v (pv j).2.1 (c_mem_valuationSubring v _), placeValue_const v]; exact sub_self _⟩ (fun s a e => r2_fix hG _ _ s ?_)
      ((ev_eq_zero_iff_valuation_lt_one v ((hG.1 _ _).2.2.1 _ (pv j))).1 (z j).1)
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 a
    rw [map_sub, a2, sub_left_inj] at a1
    exact (U j).ok.2.2.2.2 s (mem_Fx_insert_Cs_iff.2 ⟨a1, a2⟩) _ (U j).ok.2.1 (by rw [e]; exact (U j).ok.2.1)
  choose F f1 f2 using fun j => hc Q g h S O x hp hs hh (U j) α (y j) 1 ha (a0 j) (hy j) (norm_corner_le_pow_dist_centre hf gg ze h2 x hp hs (U j) ha hG fo 1 (hv j)) one_pos
  refine ⟨y, F, fun j => ?_, fun j => r1_co _ fun β b => ?_, fun v δ δ0 sv hδ i j => ?_⟩
  · convert r1_row (f1 j) ((le_max_left c1 c2).trans (le_max_right _ _)) using 1
    norm_num
  · rw [hy, norm_mul, UniformSpace.Completion.norm_coe]
    exact ((radius_mul_norm_corner_le hf gg h2 x hp hs (U j) β _ (U j).ok.2.1).trans (mul_le_of_le_one_right (by positivity) b)).trans (le_max_left _ _)
  rcases eq_or_ne α 0 with e | n0
  · simp only [e, Pi.zero_apply, zero_mul, sub_zero, norm_zero]
    positivity
  obtain ⟨m, hm⟩ := exists_norm_apply_eq_norm_of_ne_zero n0
  have p0 : 0 < ‖α‖ := norm_pos_iff.2 n0
  obtain ⟨c₀, c₁, z2, cx⟩ := exists_dualNumber_cocycle_with_values O x hp hs α _ (fun i => (v i).coeff 1) (sy_coeff_zero_eq_zero α v sv)
  obtain ⟨μ, hμ⟩ := hb Q g h S O x hp hs hh n U G α η c₀ c₁ (δ / ‖α‖) gz z2 (by positivity) fun l k k2 => by
    obtain ⟨e1, e2⟩ := f2 l v c₀ c₁ sv z2 cx m
    have b1 := hδ l m 1 one_le_two
    have b2 := hδ l m 2 le_rfl
    rw [e1] at b1
    rw [e2] at b2
    rw [le_div_iff₀' p0, ← hm, ← norm_mul]
    fin_cases k
    · exact b1
    · have := ultrametric_norm_sub_le_of_le_of_le b2 (one_mul δ ▸ norm_mul_le_mul_of_le_of_le (x := α m / 2) (by rwa [norm_div, r1_two h2, div_one, hm]) b1)
      refine le_trans (le_of_eq (congrArg _ ?_)) this
      simp only [Fin.mk_one]; ring
    · exact (k2 rfl).elim
  have k : ∀ i j, ‖α i * ((v j).coeff 0 - μ * α j)‖ ≤ max ((p : ℝ) ^ 12) (max c1 c2) / η * δ := fun i j => by
    have := hμ (x j) (x j).2
    rw [(cx j).1, show NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α (x j) = α j from congrFun (homWithValues_apply_generators_and_norm_le O x hp hs α).2.1 j] at this
    refine (norm_mul_le_mul_of_le_of_le (norm_le_pi_norm α i) this).trans ?_
    rw [mul_left_comm, mul_div_cancel₀ _ p0.ne']
    gcongr
    exact (le_max_right c1 c2).trans (le_max_right _ _)
  exact le_trans (le_of_eq (congrArg _ (by ring))) (ultrametric_norm_sub_le_of_le_of_le (k i j) (k j i))
end ProPGrothendieck.PadicSimpsonCocycles
