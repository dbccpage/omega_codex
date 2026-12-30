import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.AsymptoticOrthogonality
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.SingleTerm
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.CramerRule
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
theorem powerSum_mem_unitModulusGeometricSums (io : PadicAlgCl l →+* ℂ) (B : Multiset (PadicAlgCl l)) (hB : ∀ a ∈ B, ‖io a‖ = 1) (u v : ℕ) : (fun m => io (psm B (u + v * m))) ∈ unitModulusGeometricSums := by
  induction B using Multiset.induction_on with
  | empty => simp only [psm, Multiset.map_zero, Multiset.sum_zero, map_zero]; exact unitModulusGeometricSums.zero_mem
  | cons a B ih =>
    convert add_mem (mul_pow_mem_unitModulusGeometricSums (io a ^ u) (io a ^ v) (by simp [hB a (Multiset.mem_cons_self _ _)])) (ih fun b hb => hB b (Multiset.mem_cons_of_mem hb)) using 1
    ext m; simp [psm, pow_add, pow_mul]
theorem tr_eq_zero_of_not_dvd (av : PointsAndPlaces l ka C S) (R : Sys C l S) {n : ℕ} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) (h : ¬ R.c ∣ n) : R.tr n z = 0 := by
  simp [Sys.tr, (((av.2.2.2.2 R).1 n hn z hz).2 h)]
theorem norm_trace_le_rank_of_pure (av : PointsAndPlaces l ka C S) (R : Sys C l S) (hp : R.Pure) (io : PadicAlgCl l →+* ℂ) {n : ℕ} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) : ‖io (R.tr n z)‖ ≤ R.d := by
  by_cases h : R.c ∣ n
  · rw [Sys.tr, map_multiset_sum, ← (((av.2.2.2.2 R).1 n hn z hz).1 h).1]
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simp))
    simp only [Multiset.map_map, Multiset.mem_map]
    rintro _ ⟨a, ha, rfl⟩; exact (hp io n z hz a ha).le
  · simp [tr_eq_zero_of_not_dvd av R hn hz h]
theorem system_traces_independent_off_small_set (ho : OrthogonalityOnCurve) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) {N : ℕ} (T : Fin N → Sys C l S) (hT : IsSimplePureDistinctList T) (io : PadicAlgCl l →+* ℂ) (t B : ℕ) :
    ∀ᶠ n in atTop, ∀ E : Finset (ClosureCoordinateTuple C), E.card ≤ t * n + B → ∀ w : Fin N → PadicAlgCl l,
      (∀ y ∈ rationalPointFinset C S n, y ∉ E → ∑ ρ, w ρ * (T ρ).tr n y = 0) → ∀ ρ, (T ρ).c ∣ n → w ρ = 0 := by
  obtain ⟨ε, e1, e2, e3⟩ := exists_system_traces_near_orthonormal ho h hl av T hT io
  have hq := one_lt_cast_char_pow h
  set b : ℝ := ∑ ρ, ((T ρ).d : ℝ)
  have t1 : Tendsto (fun n : ℕ => (ε n + ((t * n + B : ℕ) : ℝ) * b ^ 2 / fieldCardPow C n) * Fintype.card (Fin N)) atTop (𝓝 0) := by
    have := (e1.add ((((tendsto_pow_const_div_const_pow_of_one_lt 1 hq).const_mul (t : ℝ)).add ((tendsto_pow_const_div_const_pow_of_one_lt 0 hq).const_mul (B : ℝ))).mul_const (b ^ 2))).mul_const (Fintype.card (Fin N) : ℝ)
    simp only [mul_zero, add_zero, zero_mul] at this
    refine this.congr fun n => ?_
    rw [fieldCardPow, Nat.cast_add, Nat.cast_mul]; ring
  filter_upwards [t1.eventually_lt_const one_pos, eventually_ge_atTop 1] with n h1 hn E hE w hw ρ hρ
  have hQ : 0 < fieldCardPow C n := by rw [fieldCardPow]; positivity
  have := coeff_eq_zero_of_near_orthonormal_of_vanish_off (rationalPointFinset C S n) E (fun ρ y => io ((T ρ).tr n y)) (fun ρ => if (T ρ).c ∣ n then io (w ρ) else 0) (fieldCardPow C n) (ε n) b hQ (e2 n)
    (fun ρ y hy _ => (norm_trace_le_rank_of_pure av _ (hT.1 ρ).2 io hn ((mem_rationalPointFinset av hn).1 hy)).trans (Finset.single_le_sum (f := fun ρ => ((T ρ).d : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ ρ)))
    (fun ρ ρ' a a' => by convert e3 n hn ρ ρ' (by_contra fun x => a (if_neg x)) (by_contra fun x => a' (if_neg x)))
    (lt_of_le_of_lt (by gcongr) h1) (fun y hy hy' => by
      have := congrArg io (hw y hy hy')
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      split_ifs with x
      · simp
      · simp [tr_eq_zero_of_not_dvd av _ hn ((mem_rationalPointFinset av hn).1 hy) x]) ρ
  simpa [hρ] using this
theorem coeff_eq_zero_of_sum_map_eq_zero {Om X ι : Type} [Field Om] [Fintype ι] (io : Om →+* ℂ) (Y : Finset X) (τ : ι → X → Om) (act : ι → Prop) (h0 : ∀ ρ, ¬ act ρ → ∀ y ∈ Y, τ ρ y = 0)
    (h : ∀ w : ι → Om, (∀ y ∈ Y, ∑ ρ, w ρ * τ ρ y = 0) → ∀ ρ, act ρ → w ρ = 0) (w : ι → ℂ) (hw : ∀ y ∈ Y, ∑ ρ, w ρ * io (τ ρ y) = 0) (ρ : ι) (a : act ρ) : w ρ = 0 := by
  let := io.toAlgebra
  by_contra x
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero Om x
  refine hL (h (fun ρ => L (w ρ)) (fun y hy => ?_) ρ a)
  have := congrArg L (hw y hy)
  rw [map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [mul_comm (w ρ), show io (τ ρ y) * w ρ = τ ρ y • w ρ from rfl, map_smul, smul_eq_mul, mul_comm]
theorem pureTrace_mid (e1 : E1) (e3 : E3) (e4 : E4) (e0 : PadicAlgCl l ≃+* ℂ) (hsm : ∀ u : PadicAlgCl l, IsIntegral ℤ u → (∀ io : PadicAlgCl l →+* ℂ, ‖io u‖ < 1) → u = 0)
    (ho : OrthogonalityOnCurve) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) {N : ℕ} (T : Fin N → Sys C l S) (hT : IsSimplePureDistinctList T)
    {η : Type} [Fintype η] (A : η → Sat ka K (PadicAlgCl l)) (hu : ∀ i (V : P ka K), V.1 ∉ S → ∀ a ∈ A i V, ∀ io : PadicAlgCl l →+* ℂ, ‖io a‖ = 1)
    (hG : ∀ (io : PadicAlgCl l →+* ℂ) i i', Tendsto (fun n => (∑ z ∈ rationalPointFinset C S n, io ((A i).av C n z) * conj (io ((A i').av C n z))) / fieldCardPow C n) atTop (𝓝 (if i = i' then 1 else 0)))
    (c : η → PadicAlgCl l) (hc : ∀ i, c i ≠ 0) (μ : ℕ → η → Fin N → PadicAlgCl l) (m0 : ∀ n i ρ, ¬ (T ρ).c ∣ n → μ n i ρ = 0)
    (m1 : ∀ᶠ n in atTop, ∀ i, ∀ x ∈ RationalChartPoints C S n, (A i).av C n x = ∑ ρ, μ n i ρ * (T ρ).tr n x) (d s p : ℕ) (hd : 1 ≤ d) (hd' : ∀ ρ, (T ρ).c ∣ d)
    (hs : ∀ io : PadicAlgCl l →+* ℂ, ∑ i, ‖io (c i)‖ * (1 / 2) ^ s < 1) (D : ℕ → (Fin (1 + (s + (s + p))) → Fin N) → PadicAlgCl l)
    (hD : ∀ a J, ∃ f, hasIntegralScaledCoeffs d a f ∧ ∀ k, 1 ≤ a + d * k → D (a + d * k) J = ev f k) (F : MvPolynomial (Fin (1 + (s + (s + p))) × Fin C.m) (Cl K))
    (hF : ∃ x : Fin (1 + (s + (s + p))) → ClosureCoordinateTuple C, (∀ a, ∃ s, ValuationLiesOverPoint C s (x a)) ∧ MvPolynomial.eval (fun u => x u.1 u.2) F ≠ 0)
    (hid : ∀ n, 1 ≤ n → ∀ x : Fin (1 + (s + (s + p))) → ClosureCoordinateTuple C, (∀ a, x a ∈ RationalChartPoints C S n) → (∀ a a', a ≠ a' → Apart C (x a) (x a')) → MvPolynomial.eval (fun u => x u.1 u.2) F ≠ 0 →
      ∑ i, c i * ∏ a, (A i).av C n (x a) = ∑ J, D n J * ∏ a, (T (J a)).tr n (x a)) (i₀ : η) :
    ∃ P : Set (PadicAlgCl l × PadicAlgCl l), P.Finite ∧ (∀ q ∈ P, ∀ io : PadicAlgCl l →+* ℂ, ‖io q.1‖ = 1 ∧ ‖io q.2‖ = 1) ∧
      ∀ᶠ n in atTop, ∃ ρ, ∃ q ∈ P, μ n i₀ ρ = q.1 * q.2 ^ n ∧ ∀ ρ', ρ' ≠ ρ → μ n i₀ ρ' = 0 := by
  obtain ⟨B, hB⟩ := exists_card_filter_eval_update_eq_zero_le h F
  have hq := one_lt_cast_char_pow h
  have hQ : ∀ n, 0 < fieldCardPow C n := fun n => by rw [fieldCardPow]; positivity
  have g1 : ∀ᶠ n in atTop, ∀ i i', ‖(∑ z ∈ rationalPointFinset C S n, (e0 : _ →+* ℂ) ((A i).av C n z) * conj ((e0 : _ →+* ℂ) ((A i').av C n z))) / fieldCardPow C n - (if i = i' then 1 else 0)‖ ≤ 1 / (Fintype.card η + 1) :=
    eventually_all.2 fun i => eventually_all.2 fun i' => (tendsto_iff_norm_sub_tendsto_zero.1 (hG e0 i i')).eventually_le_const (by positivity)
  obtain ⟨n₀, H⟩ := eventually_atTop.1 (g1.and (m1.and ((system_traces_independent_off_small_set ho h hl av T hT e0 (1 + (s + (s + p))) B).and (eventually_ge_atTop 1))))
  have hact : ∀ ρ a k, (T ρ).c ∣ a + d * k ↔ (T ρ).c ∣ a := fun ρ a k => (Nat.dvd_add_iff_left ((hd' ρ).mul_right k)).symm
  refine exists_finite_unit_modulus_pairs e1 e3 e4 e0 hsm μ c d n₀ s p hd (H n₀ le_rfl).2.2.2 hc (fun io n hn => ?_) (fun io i => ?_) (fun n hn w hw i => ?_) (fun a σ ρ' ρ => ?_) hs i₀
  · obtain ⟨-, -, h3, h4⟩ := H n hn
    have e : ∀ m, n * (1 + d * m) = n + d * (n * m) := fun m => by ring
    refine exists_denominator_by_cramer (rationalPointFinset C S n) (fun m ρ y => io ((T ρ).tr (n * (1 + d * m)) y)) (fun ρ => (T ρ).c ∣ n) _ (fun m i ρ x => by rw [m0 _ _ _ (by rwa [e, hact]), map_zero])
      (fun ρ y hy => ?_) (fun i y hy => ?_) ?_
    · have hy := (mem_rationalPointFinset av h4).1 hy
      by_cases x : (T ρ).c ∣ n
      · convert powerSum_mem_unitModulusGeometricSums io _ ((hT.1 ρ).2 io n y hy) 1 d using 3 with m
        rw [Sys.tr, (((av.2.2.2.2 (T ρ)).1 n h4 y hy).1 x).2.2.2 _ (by omega), psm]
      · convert unitModulusGeometricSums.zero_mem using 1
        ext m
        rw [tr_eq_zero_of_not_dvd av _ (by rw [e]; omega) (((av.1 n h4).2 y hy).2.1 _) (by rwa [e, hact]), map_zero]; rfl
    · have hy := (mem_rationalPointFinset av h4).1 hy
      obtain ⟨V, ⟨⟨u, a, b⟩, x, ⟨r, hr⟩, -⟩, -⟩ := ((av.1 n h4).2 y hy).2.2
      convert powerSum_mem_unitModulusGeometricSums io _ (fun a ha => hu i V x a ha io) r (r * d) using 2 with m
      have := (H (n * (1 + d * m)) (by rw [e]; omega)).2.1 i y (((av.1 n h4).2 y hy).2.1 _)
      rw [av_eq_powerSum h _ _ a V b, show n * (1 + d * m) / V.deg = r + r * d * m from
        Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero fun z => by rw [z] at hr; omega) (by rw [hr]; ring)] at this
      rw [this]; simp
    · simp only [mul_zero, add_zero, mul_one]
      exact coeff_eq_zero_of_sum_map_eq_zero io _ (fun ρ y => (T ρ).tr n y) _ (fun ρ x y hy => tr_eq_zero_of_not_dvd av _ h4 ((mem_rationalPointFinset av h4).1 hy) x) fun w hw => h3 ∅ (by simp) w fun y hy _ => hw y hy
  · obtain ⟨ε, a1, a2, a3⟩ := exists_system_traces_near_orthonormal ho h hl av T hT io
    refine tendsto_one_of_abs_sub_le_mul (fun n => (∑ y ∈ rationalPointFinset C S n, ‖io ((A i).av C n y)‖ ^ 2) / fieldCardPow C n) _ (fun n => ε n * Fintype.card (Fin N)) ?_ (by simpa using a1.mul_const (N : ℝ)) (fun n => by positivity) ?_
    · rw [← tendsto_ofReal_iff]
      simpa [Complex.mul_conj'] using hG io i i
    · filter_upwards [m1, eventually_ge_atTop 1] with n b hn
      have := abs_sum_norm_sq_div_sub_le_of_near_orthonormal (rationalPointFinset C S n) (fun ρ y => io ((T ρ).tr n y)) (fun ρ => io (μ n i ρ)) (fieldCardPow C n) (ε n) (a2 n) fun ρ ρ' x x' => by
        convert a3 n hn ρ ρ' (by_contra fun y => x (by rw [m0 _ _ _ y, map_zero])) (by_contra fun y => x' (by rw [m0 _ _ _ y, map_zero]))
      rwa [Finset.sum_congr rfl (g := fun y => ‖io ((A i).av C n y)‖ ^ 2) fun y hy => by rw [b i y ((mem_rationalPointFinset av hn).1 hy)]; simp] at this
  · obtain ⟨h1, h2, -, h4⟩ := H n hn
    have := coeff_eq_zero_of_near_orthonormal_of_vanish_off (rationalPointFinset C S n) ∅ (fun i y => (e0 : _ →+* ℂ) ((A i).av C n y)) (fun i => e0 (w i)) _ _ 0 (hQ n) (by positivity) (by simp) (fun i i' _ _ => h1 i i')
      (by simp; rw [inv_mul_lt_iff₀ (by positivity)]; linarith) (fun y hy _ => by
        have : ∑ i, w i * (A i).av C n y = 0 := by
          simp only [fun i => h2 i y ((mem_rationalPointFinset av h4).1 hy), Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]; simp [← Finset.sum_mul, hw]
        simpa using congrArg e0 this) i
    simpa using this
  · let J : Fin (1 + (s + (s + p))) → Fin N := Fin.append (fun _ => σ) (Fin.append (fun _ => ρ') fun _ => ρ)
    have hJ : ∀ v : Fin N → PadicAlgCl l, v σ * (v ρ' ^ s * v ρ ^ (s + p)) = ∏ a, v (J a) := fun v => by
      rw [Fin.prod_univ_add, Fin.prod_univ_add]; simp [J]
    simp only [hJ]
    by_cases x : ∀ b, (T (J b)).c ∣ a
    · obtain ⟨f, f1, f2⟩ := hD a J
      refine ⟨f, f1, fun k hk => ?_⟩
      obtain ⟨-, h2, h3, h4⟩ := H _ hk
      rw [← f2 k h4, ← sub_eq_zero]
      have hY := fun y (hy : y ∈ rationalPointFinset C S (a + d * k)) => (mem_rationalPointFinset av h4).1 hy
      have hO : ∀ y ∈ rationalPointFinset C S (a + d * k), ∃ s, ValuationLiesOverPoint C s y := fun y hy => (hY y hy).1.imp fun _ z => z.1
      refine coeff_eq_zero_of_sum_prod_eq_zero (fun ρ y => (T ρ).tr (a + d * k) y) {z | ∃ s, ValuationLiesOverPoint C s z} (rationalPointFinset C S (a + d * k)) hO (Apart C) _ B _ _
        (fun z hz => by convert card_filter_not_apart_le h4 _ hY z hz) h3 _ (fun x => MvPolynomial.eval (fun u => x u.1 u.2) F ≠ 0) ∅
        (fun J => ∑ i, c i * ∏ b, μ (a + d * k) i (J b) - D (a + d * k) J) (by simp) hF (fun x x1 x2 b => by convert hB _ hO x x1 x2 b) (fun x x1 x2 x3 => ?_) J fun b => (hact _ _ _).2 (x b)
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      refine Eq.trans ?_ (by convert hid _ h4 x (fun b => hY _ (x1 b).1) x2 x3)
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [fun b => h2 i (x b) (hY _ (x1 b).1), mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum]
      rw [Finset.prod_univ_sum]; simp
    · refine ⟨0, fun _ _ _ => ⟨0, isIntegral_zero, by simp⟩, fun k _ => ?_⟩
      obtain ⟨b, hb⟩ := not_forall.1 x
      rw [Finset.sum_eq_zero fun i _ => by rw [Finset.prod_eq_zero (Finset.mem_univ b) (m0 _ _ _ (by rwa [hact])), mul_zero]]
      simp [ev]
end PadicSections.G.FunctionFieldLanglands
