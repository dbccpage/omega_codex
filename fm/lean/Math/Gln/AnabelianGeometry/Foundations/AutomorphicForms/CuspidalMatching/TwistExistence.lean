import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.Irreducibility
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands.MatchingTwistExistence
open HE HR DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter SystemDescentIntertwiner SystemDescent ConjugateConstituents CuspidalMatchingPowerSums SemisimpleTraceIrreducible
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p)
include h hl
theorem nrm (av : PointsAndPlaces l ka C S) (xr : SumOfTwistedInductions) (xm : SimpleSystemTraceIndependence) {F} (hF : HasDegreeOnConstants C F 1) (T : Sys C l S) (hT : T.Simple) : ∃ U : Sys C l S, U.Simple ∧ chi h T = chi h U ∧ HasMinimalFieldOfDefinition h F U ∧ HasFiniteDeterminant₂ U := by
  obtain ⟨T₀, a, b, -, d, -⟩ := core h hl T hT hF
  obtain ⟨W, w1, -, w2⟩ := InductionUnramifiedTrace.two h hl T₀
  obtain ⟨N, R, ga, r1, -, r2⟩ := xr l ka K C S h hl W w1
  obtain ⟨p, hp⟩ := hit h xm hl ⟨w1, w2⟩ b hF (by rw [HasMinimalFieldOfDefinition, ← d]; exact a) (fun p : (i : Fin N) × Fin (R i).c => cj (R p.1) (F ^ (p.2 : ℕ))) (fun p => simple_cj h (r1 _).1 _)
    ((eventually_ge_atTop 1).mono fun n hn => ⟨fun p => ga p.1 ^ n, fun z hz => by
      rw [r2 n hn z hz, Fintype.sum_sigma]; simp only [Finset.sum_range, Finset.mul_sum, Sys.tr, conjugate_eigenvalues_eq h _ hF _ hn hz]⟩)
  obtain ⟨U, a', b', -, d', e'⟩ := core h hl _ (simple_cj h (r1 p.1).1 (F ^ (p.2 : ℕ))) hF
  obtain ⟨M, m1, m2⟩ := fd1 (Fd_cj₂ (r1 p.1).2.2 (F ^ (p.2 : ℕ)))
  exact ⟨U, b', d.trans (((geoEq_iff_character_eq h _ _).1 hp).trans d'), by rw [HasMinimalFieldOfDefinition, ← d']; exact a', fd2 h av U m1 (R p.1).hc fun n hn x z hz => by rw [e' n hn x z hz, m2]⟩
theorem tw (R : Sys C l S) (u : PadicAlgCl l) (hu : ‖u‖ = 1) : ∃ R' : Sys C l S, R'.c = R.c ∧ R'.d = R.d ∧ (R.Simple → R'.Simple) ∧ R.GeoEq R' ∧
    (∀ n z, R'.ev n z = (R.ev n z).map (u ^ n * ·)) ∧ ∀ n z, R'.tr n z = u ^ n * R.tr n z :=
  let ⟨T, a, b, c, d, e⟩ := DualAndTwist.twistAux₂ h hl R u hu
  ⟨T, a, b, c, d, e, fun n z => by rw [Sys.tr, e, Multiset.sum_map_mul_left, Multiset.map_id', Sys.tr]⟩
theorem red (xr : SumOfTwistedInductions) {F} (hF : HasDegreeOnConstants C F 1) (R : Sys C l S) (c1 : R.c = 1) (d : 1 ≤ R.d) (hs : Submodule.span (PadicAlgCl l) (Set.range fun g => (R.ρ g).val) = ⊤) :
    ∃ T : Sys C l S, T.Simple ∧ HasInducedTraces R T ∧ HasMinimalFieldOfDefinition h F T := by
  obtain ⟨N, T₁, ga, r1, r3, r2⟩ := xr l ka K C S h hl R c1
  choose T t1 _ t3 _ _ t6 using fun i => tw h hl (T₁ i) (ga i) (r1 i).2.1
  choose W w1 w2 w3 using fun i => InductionUnramifiedTrace.two h hl (T i)
  have e : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R.tr n z = ∑ i, (W i).tr n z := fun n hn z hz => by simp only [r2 n hn z hz, w3 _ n hn z hz, t6, t1, Finset.mul_sum]
  have o := one h R W hs (fun i => ⟨w1 i, w2 i ▸ Nat.mul_pos (T i).hc (t3 i (r1 i).1).1⟩) e
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (r3.trans_ne (by omega))
  have I : HasInducedTraces R (T i) := ⟨c1, fun n hn z hz => by rw [e n hn z hz, Finset.sum_eq_single i (fun j _ x => (x (o _ _)).elim) (by simp), w3 i n hn z hz]⟩
  have hT := t3 i (r1 i).1
  generalize T i = T at I hT
  obtain ⟨U, a, b, -, -, f⟩ := core h hl T hT hF
  obtain ⟨k, hk⟩ := a _ (st_c h T hF)
  have : NeZero T.c := ⟨by have := T.hc; omega⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl l) T.c
  obtain ⟨X, x1, x2, x3⟩ := InductionUnramifiedTrace.two h hl U
  choose Y y1 y2 _ _ _ y3 using fun a : Fin k => tw h hl X (w ^ (a : ℕ)) (by rw [norm_pow, (hw.isOfFinOrder this.1).norm_eq_one, one_pow])
  have o := one h R Y hs (fun a => ⟨(y1 a).trans x1, by rw [y2, x2]; exact Nat.mul_pos U.hc b.1⟩) fun n hn z hz => by
    simp only [y3]
    rw [I.2 n hn z hz, ← Finset.sum_mul, x3 n hn z hz, ← Finset.sum_range fun a => (w ^ a) ^ n]
    by_cases u : U.c ∣ n
    · obtain ⟨m, rfl⟩ := u
      simp only [pow_mul, pow_right_comm w _ U.c]
      rw [geo (hw.pow T.hc hk)]
      split_ifs with v
      · rw [← per h U hn hz, ← hk]
        exact Finset.sum_congr rfl fun i _ => by rw [Sys.tr, Sys.tr, f _ hn (hk ▸ Nat.mul_dvd_mul_left _ v) _ (frobeniusTwist_mem_rationalChartPoints_of_degree (by simpa using hF.pow i) hz)]
      · simp [Sys.tr, InductionUnramifiedTrace.ev0 h T fun x => v (Nat.dvd_of_mul_dvd_mul_left U.hc (hk ▸ x))]
    · simp [Sys.tr, InductionUnramifiedTrace.ev0 h U u, InductionUnramifiedTrace.ev0 h T fun x => u ((Dvd.intro _ hk.symm).trans x)]
  have k0 : 0 < k := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq T.hc hk)
  obtain rfl : k = 1 := by have := congrArg Fin.val (o ⟨0, k0⟩ ⟨k - 1, by omega⟩); simp at this; omega
  exact ⟨T, hT, I, fun b hb => by rw [hk, mul_one]; exact a b hb⟩
theorem plp (av : PointsAndPlaces l ka C S) (xm : SimpleSystemTraceIndependence) (d : ℕ) : ∃ v : P ka K, v.1 ∉ S ∧ v.deg.Prime ∧ d < v.deg := by
  obtain ⟨n, H⟩ := exists_place_deg_eq_of_large h av xm hl
  obtain ⟨p, a, b⟩ := Nat.exists_infinite_primes (n + d + 1)
  obtain ⟨v, c, rfl⟩ := H p (by omega)
  exact ⟨v, c, b, by omega⟩
omit hl in
theorem average_conjugate_point_eq {Om : Type} [Field Om] (A : Sat ka K Om) {n z} (hz : z ∈ RationalChartPoints C S n) (b : ℕ) : A.av C n (th C b z) = A.av C n z := by
  obtain ⟨F, hF⟩ := exF h
  have := h.2.2.1
  obtain ⟨⟨s, a, -⟩, -⟩ := hz
  rw [av_eq_powerSum h A n a (IsCompactTestForm.pl ka _ (CapGL1AConvA.below_ne_top s a.1)) rfl,
    av_eq_powerSum h A n (liesOver_act_of_hasDegreeOnConstants (σ := F ^ b) (by simpa using hF.pow b) a) (IsCompactTestForm.pl ka _ (CapGL1AConvA.below_ne_top s a.1)) (FrobeniusConjugation₂.below_act _ _)]
theorem exists_matching_cuspidal_constituent (av : PointsAndPlaces l ka C S) (ho : OrthogonalityOnCurve) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (o2 : CuspFormOrthogonality l ka C S sq) (io : PadicAlgCl l →+* ℂ) {k} {A : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A)
    {N : ℕ} (U W : Fin N → Sys C l S) (hU : IsSimplePureDistinctList U) (I : ∀ i, HasInducedTraces (W i) (U i)) (hW : ∀ i, Cusp (W i).d sq S ((W i).sat ka)) (sp : ∀ᶠ n in atTop, A.av C n ∈ traceSpanOfDvdDegree U n) : ∃ i, ((W i).sat ka).IsUnramifiedTwist₂ S A := by
  by_contra! x
  obtain ⟨M, hM⟩ := exists_bound_coeff_of_trace_eq_sum ho h hl av av subset_rfl h.2.2.2.2.1 hsq o2 hA U hU io
  obtain ⟨e, -, a2, a3⟩ := satake_trace_inner_asymptotic h av hsq o2 hA hA io
  have e1 := (a2 rfl).1
  have p : (0 : ℝ) < 1 + 1 + N * |M| := by positivity
  obtain ⟨n₁, G⟩ := eventually_atTop.1 (hM.and (sp.and ((a3 (.inr rfl) _ (inv_pos.2 p)).and ((eventually_ge_atTop 1).and
    (eventually_all.2 fun i => eventually_norm_trace_inner_le_of_not_twist h av hsq o2 (hW i) hA io (x i) _ (inv_pos.2 p))))))
  obtain ⟨g1, ⟨μ, m1, m2⟩, g2, hn, g3⟩ := G (e * n₁) (Nat.le_mul_of_pos_left _ e1)
  replace g2 := g2 fun _ => dvd_mul_right _ _
  replace g1 := g1 μ m1 m2
  generalize e * n₁ = n at *
  have q : ∀ z ∈ RationalChartPoints C S n, A.av C n z = ∑ i, μ i / (U i).c * ((W i).sat ka).av C n z := fun z hz => by
    have L : 0 < ∏ i, (U i).c := Finset.prod_pos fun i _ => (U i).hc
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 L.ne') ?_
    rw [show _ * A.av C n z = ∑ b ∈ Finset.range (∏ i, (U i).c), A.av C n (th C b z) by simp [average_conjugate_point_eq h A hz],
      Finset.sum_congr rfl fun b _ => m2 _ (frobeniusTwist_mem_rationalChartPoints av hn hz b), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun ρ => (U ρ).c) (Finset.mem_univ i)
    have : ((U i).c : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.2 (by have := (U i).hc; omega)
    rw [← Finset.mul_sum, hk, per h _ hn hz, ← (I i).2 n hn z hz, (av.2.2.2.2 _).2 (I i).1 n hn z hz]
    push_cast; field_simp
  have r : ‖(∑ z ∈ rationalPointFinset C S n, io (A.av C n z) * conj (io (A.av C n z))) / fieldCardPow C n‖ ≤ ∑ _i : Fin N, |M| * (1 + 1 + N * |M|)⁻¹ := by
    rw [Finset.sum_congr rfl (g := fun z => ∑ i, io (μ i / (U i).c) * (io (((W i).sat ka).av C n z) * conj (io (A.av C n z)))) fun z hz => by
      simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, ← q z ((mem_rationalPointFinset av hn).1 hz)], Finset.sum_comm, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.mul_sum, mul_div_assoc, norm_mul, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
    exact mul_le_mul ((div_le_self (norm_nonneg _) (by exact_mod_cast (U i).hc)).trans ((g1 i).trans (le_abs_self M))) (g3 i) (norm_nonneg _) (abs_nonneg _)
  have t := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le g2)
  rw [Complex.norm_natCast] at t
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at r
  have : (1 : ℝ) ≤ e := by exact_mod_cast e1
  have := mul_inv_cancel₀ p.ne'
  have := inv_pos.2 p
  nlinarith
end PadicSections.G.FunctionFieldLanglands.MatchingTwistExistence
