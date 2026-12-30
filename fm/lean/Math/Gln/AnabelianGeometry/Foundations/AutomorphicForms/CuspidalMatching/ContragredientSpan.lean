import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.PairAsymptotics
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem eventually_coeff_zero_eq_of_trace_sum_eq (ho : OrthogonalityOnCurve) (xi : ConjugateInductionRestriction) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) (mg : Mrg l C S) {N} (T : Fin (N + 1) → Sys C l S) (hT : IsSimplePureDistinctList T) (c1 : (T 0).c = 1) (io : PadicAlgCl l →+* ℂ) :
    ∀ᶠ n in atTop, ∀ w w' : Fin (N + 1) → PadicAlgCl l, (∀ y ∈ RationalChartPoints C S n, ∑ ρ, w ρ * (T ρ).tr n y = ∑ ρ, w' ρ * (T ρ).tr n (th C 1 y)) → w 0 = w' 0 := by
  choose R r1 r2 r3 using fun p : Fin 2 × Fin (N + 1) => exists_simple_pure_tr_eq_tr_frobeniusTwist xi h hl av (T p.2) (hT.1 _) p.1
  obtain ⟨M, U, o, κ, u1, u2⟩ := exists_twist_class_representatives av mg R r1
  have t0 : ∀ n, 1 ≤ n → ∀ y ∈ RationalChartPoints C S n, ∀ a, (T 0).tr n (th C a y) = (T 0).tr n y := fun n hn y hy a => by
    induction a with
    | zero => congr 1; ext; simp [th]
    | succ a ih => rw [← frobeniusTwist_frobeniusTwist, ← ih, Sys.tr, Sys.tr, ← (((av.2.2.2.2 (T 0)).1 n hn _ (frobeniusTwist_mem_rationalChartPoints av hn hy a)).1 (by rw [c1]; exact one_dvd _)).2.2.1, c1]
  have v0 : ∀ n, 1 ≤ n → ∀ y ∈ RationalChartPoints C S n, (T 0).tr n y = κ (0, 0) ^ n * (U (o (0, 0))).tr n y := fun n hn y hy => by
    have := (u2 (0, 0)).2 n hn y hy
    rwa [r3 _ n hn y hy, r2, c1, if_pos (one_dvd _), t0 n hn y hy] at this
  obtain ⟨n₀, H⟩ := eventually_atTop.1 ((system_traces_independent_off_small_set ho h hl av T hT io 0 0).and (eventually_ge_atTop 1))
  have k0 : κ (0, 0) ≠ 0 := fun x => by
    obtain ⟨a, hn⟩ := H n₀ le_rfl
    simpa using a ∅ (by simp) (Pi.single 0 1) (fun y hy _ => by
      simp [Pi.single_apply, v0 n₀ hn y ((mem_rationalPointFinset av hn).1 hy), x, show n₀ ≠ 0 by omega]) 0 (by rw [c1]; exact one_dvd _)
  have o0 : ∀ a (ρ : Fin N), o (a, ρ.succ) ≠ o (0, 0) := fun a ρ x => by
    obtain ⟨b, hn⟩ := H ((T ρ.succ).c * n₀) (Nat.le_mul_of_pos_left _ (T _).hc)
    have d : (T ρ.succ).c ∣ (T ρ.succ).c * n₀ := dvd_mul_right _ _
    generalize (T ρ.succ).c * n₀ = n at *
    have := b ∅ (by simp) (Pi.single ρ.succ (κ (0, 0) ^ n) - Pi.single 0 (κ (a, ρ.succ) ^ n)) (fun y hy _ => by
      have hy := (mem_rationalPointFinset av hn).1 hy
      have hy' := frobeniusTwist_mem_rationalChartPoints av hn hy ((n - 1) * a)
      have e := (u2 (a, ρ.succ)).2 n hn _ hy'
      rw [r3 _ n hn _ hy', r2, if_pos d, x, frobeniusTwist_frobeniusTwist, show (n - 1) * a + a = n * a by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; simp [add_mul, add_comm], frobeniusTwist_mul_eq_self_of_mem_rationalChartPoints hy] at e
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [e, ← t0 n hn y hy ((n - 1) * a), v0 n hn _ hy']; ring) ρ.succ d
    simp [k0] at this
  filter_upwards [system_traces_independent_off_small_set ho h hl av U u1 io 0 0, eventually_ge_atTop 1] with n a hn w w' e
  have m : ∀ a (ρ : Fin N), (R (a, ρ.succ)).tr n ∈ traceSpanOfSystems U (· ≠ o (0, 0)) n := fun a ρ =>
    mem_traceSpanOfSystems_congr (Submodule.smul_mem _ _ (tr_mem_traceSpanOfSystems U n (o0 a ρ))) ((u2 _).2 n hn)
  obtain ⟨μ, m1, m2⟩ := sub_mem (sum_mul_mem_traceSpanOfSystems Finset.univ (fun ρ => w' ρ.succ) _ fun ρ _ => m 1 ρ) (sum_mul_mem_traceSpanOfSystems Finset.univ (fun ρ => w ρ.succ) _ fun ρ _ => m 0 ρ)
  have := a ∅ (by simp) (μ - Pi.single (o (0, 0)) ((w 0 - w' 0) * κ (0, 0) ^ n)) (fun y hy _ => by
    have hy := (mem_rationalPointFinset av hn).1 hy
    have e := e y hy
    simp only [Pi.sub_apply, sub_mul (μ _), Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← m2 y hy, mul_assoc, ← v0 n hn y hy]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, t0 n hn y hy] at e
    have z : th C 0 y = y := by ext; simp [th]
    simp only [Pi.sub_apply, r3 _ n hn y hy, Fin.val_one, Fin.val_zero, z]
    linear_combination -e) (o (0, 0)) ((u2 _).1.trans (by rw [r2, c1]; exact one_dvd _))
  simpa [m1 (o (0, 0)) (by simp), k0, sub_eq_zero] using this
theorem eventually_mem_traceSpan_index_ne_zero [Fact C.p.Prime] {j} (ho : OrthogonalityOnCurve) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) (av' : PointsAndPlaces l ka C S') (h1 : S ⊆ S') (h2 : S'.Finite) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l))
    (o2 : CuspFormOrthogonality l ka C S sq) (cl : CuspidalClosureProperties l ka S sq) (rs : RankinSelbergProperties₂ l ka C S j sq) (ze : Zer l ka C S') {k k'} {A B : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A) (hB : Cusp k' sq S B) (t : ¬ A.IsUnramifiedTwist₂ S B)
    {N} (T : Fin (N + 1) → Sys C l S') (hT : IsSimplePureDistinctList T) (c1 : (T 0).c = 1) (io : PadicAlgCl l →+* ℂ) (t0 : ∀ n, 1 ≤ n → ∀ y ∈ RationalChartPoints C S' n, (T 0).tr n y = A.inv.av C n y)
    (hu : ∀ V : P ka K, V.1 ∉ S' → ∀ a ∈ B.inv V, ‖io a‖ = 1) (sp : ∀ᶠ n in atTop, B.inv.av C n ∈ traceSpanOfDvdDegree T n) : ∀ᶠ n in atTop, B.inv.av C n ∈ traceSpanOfSystems T (· ≠ 0) n := by
  obtain ⟨n₀, H⟩ := eventually_atTop.1 sp
  choose! mu m1 m2 using H
  suffices x : Tendsto (fun n => io (mu n 0)) atTop (𝓝 0) by
    obtain ⟨n₁, H⟩ := ze _ _ n₀ T mu 0 io hT c1 hu m2 x
    filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop n₀] with n a b
    exact ⟨mu n, fun ρ x => by rw [not_not.1 x, H n a], m2 n b⟩
  obtain ⟨M, hM⟩ := exists_bound_coeff_of_trace_eq_sum ho h hl av av' h1 h2 hsq o2 ((cl _ _).1 hB).1 T hT io
  obtain ⟨ε, e1, e2, e3⟩ := exists_system_traces_near_orthonormal ho (admissible_of_subset_of_finite h h1 h2) hl av' T hT io
  obtain ⟨Z, z1, z2⟩ := tendsto_sum_norm_mul_norm_div_fieldCardPow_zero h av hsq rs h2 io
  have t1 : Tendsto (fun n => (∑ z ∈ rationalPointFinset C S n, io (A.av C n z) * conj (io (B.av C n z))) / fieldCardPow C n) atTop (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε => (eventually_norm_trace_inner_le_of_not_twist h av hsq o2 hA hB io t _ (half_pos hε)).mono fun n x => by rw [dist_zero_right]; linarith
  have t3 : Tendsto (fun n => (∑ z ∈ rationalPointFinset C S n \ rationalPointFinset C S' n, io (A.av C n z) * conj (io (B.av C n z))) / fieldCardPow C n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (z2 _ _ _ _ hA hB)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := fieldCardPow_pos h n
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg this.le]
    gcongr
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (t := Z) (fun z hz => ?_) fun _ _ _ => norm_nonneg _).trans (by simp))
    rw [Finset.mem_sdiff, mem_rationalPointFinset av hn, mem_rationalPointFinset av' hn] at hz
    exact z1 n hn z hz.1 hz.2
  have t4 : Tendsto (fun n => ∑ ρ, io (mu n ρ) * ((∑ z ∈ rationalPointFinset C S' n, io ((T ρ).tr n z) * conj (io ((T 0).tr n z))) / fieldCardPow C n - if ρ = 0 then 1 else 0)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => ∑ ρ : Fin (N + 1), M * ε n) ?_ (by simpa using (e1.const_mul M).const_mul ((N : ℝ) + 1))
    filter_upwards [hM, eventually_ge_atTop 1, eventually_ge_atTop n₀] with n a hn b
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
    have c := a _ (m1 n b) (m2 n b) ρ
    have M0 := (norm_nonneg _).trans c
    by_cases x : (T ρ).c ∣ n
    · rw [norm_mul]; exact mul_le_mul c (e3 n hn ρ 0 x (by rw [c1]; exact one_dvd _)) (norm_nonneg _) M0
    · simpa [m1 n b ρ x] using mul_nonneg M0 (e2 n)
  have := (t1.sub t3).sub t4
  simp only [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop n₀] with n hn b
  rw [Finset.sum_sdiff_eq_sub fun z hz => (mem_rationalPointFinset av hn).2 (XQ_antitone h1 ((mem_rationalPointFinset av' hn).1 hz))]
  have : ∑ z ∈ rationalPointFinset C S' n, io (A.av C n z) * conj (io (B.av C n z)) = ∑ ρ, io (mu n ρ) * ∑ z ∈ rationalPointFinset C S' n, io ((T ρ).tr n z) * conj (io ((T 0).tr n z)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz := (mem_rationalPointFinset av' hn).1 hz
    rw [← embedding_trace_inv_eq_conj h av rs hB io hn (XQ_antitone h1 hz), m2 n b z hz, ← Complex.conj_conj (io (A.av C n z)), ← embedding_trace_inv_eq_conj h av rs hA io hn (XQ_antitone h1 hz), ← t0 n hn z hz, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  rw [this]
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
end PadicSections.G.FunctionFieldLanglands
