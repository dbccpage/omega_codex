import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceSpans.SmallTerms
import Gln.AnabelianGeometry.Foundations.TraceFormula.SatakeMatching.FrobeniusEigenvalues
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.BoundedDegreeNumbers
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem eigenvalues_eq_satake_map_pow (rt : Rts) (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (W : Sys C l S) (c1 : W.c = 1) {n} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) {s} (a : ValuationLiesOverPoint C s z) (V : P ka K) (b : below s = V.1)
    (d : V.deg ∣ n) : W.ev n z = (W.sat ka V).map (· ^ (n / V.deg)) := by
  obtain ⟨-, r0, -, rp⟩ := ((av.2.2.2.2 W).1 _ hn z hz).1 (c1 ▸ one_dvd _)
  refine (rt _ _ _ r0 (by simp [zero_not_mem_sat W V])).2 1 fun i hi => ?_
  have := (av.2.2.2.2 W).2 c1 (n * i) (Nat.mul_pos hn hi) z (((av.1 _ hn).2 z hz).2.1 _)
  rw [av_eq_powerSum h _ _ a V b, Sys.tr, rp i hi, ← Nat.div_mul_right_comm d] at this
  simpa [psm, pow_mul] using this
theorem isOfFinOrder_charpoly_roots_prod (W : Sys C l S) (hW : (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite) (g) : IsOfFinOrder (W.ρ g).val.charpoly.roots.prod := by
  rw [← Matrix.det_eq_prod_roots_charpoly]
  have : IsOfFinOrder (Matrix.GeneralLinearGroup.det (W.ρ g)) := finite_powers.1 (hW.subset (by rintro _ ⟨n, rfl⟩; exact ⟨g ^ n, by simp⟩))
  exact (Units.coeHom _).isOfFinOrder this
theorem norm_map_eq_one_of_isOfFinOrder₂ (io : PadicAlgCl l →+* ℂ) {y} (hy : IsOfFinOrder y) : ‖io y‖ = 1 := (io.toMonoidHom.isOfFinOrder hy).norm_eq_one
theorem exists_place_deg_eq_of_le (xm : SimpleSystemTraceIndependence) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) (W : Sys C l S) (hW : W.Simple) (c1 : W.c = 1) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ V : P ka K, V.1 ∉ S ∧ V.deg = n := by
  obtain ⟨n₀, H⟩ := xm l ka K C S h hl S 1 (fun _ => W) subset_rfl h.2.2.2.2.1 (fun _ => hW) fun _ _ _ => Subsingleton.elim _ _
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  obtain ⟨z, hz, -⟩ := H n (by omega) fun _ => c1 ▸ one_dvd _
  obtain ⟨V, ⟨-, a, -, b, -⟩, -⟩ := ((av.1 n (by omega)).2 _ (hz 0).1).2.2
  exact ⟨V, a, b.1 (hz 0).2⟩
theorem eventually_mean_norm_sq_trace_sub_one_le (ho : OrthogonalityOnCurve) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) (W : Sys C l S) (hW : W.Simple ∧ W.Pure) (c1 : W.c = 1) (io : PadicAlgCl l →+* ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, |(∑ z ∈ rationalPointFinset C S n, ‖io (W.tr n z)‖ ^ 2) / fieldCardPow C n - 1| ≤ ε := by
  obtain ⟨δ, e1, -, e3⟩ := exists_system_traces_near_orthonormal ho h hl av (fun _ : Fin 1 => W) ⟨fun _ => hW, fun _ _ _ => Subsingleton.elim _ _⟩ io
  filter_upwards [e1.eventually_le_const hε, eventually_ge_atTop 1] with n a hn
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simpa [Complex.mul_conj'] using (e3 n hn 0 0 (c1 ▸ one_dvd _) (c1 ▸ one_dvd _)).trans a
theorem satake_value_eq_sum_of_twist_sum (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) {ι : Type} [Fintype ι] (B : Sat ka K (PadicAlgCl l)) (A : ι → Sat ka K (PadicAlgCl l)) (la : ι → PadicAlgCl l)
    (e : ∀ V : P ka K, V.1 ∉ S → B V = ∑ i, (A i).tw (la i) V) {n} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) : B.av C n z = ∑ i, la i ^ n * (A i).av C n z := by
  obtain ⟨W, ⟨⟨u, a, b⟩, x, hr, -⟩, -⟩ := ((av.1 n hn).2 z hz).2.2
  simp only [fun A : Sat ka K (PadicAlgCl l) => av_eq_powerSum h A n a W b, e W x, psm]
  rw [← Multiset.coe_mapAddMonoidHom, ← Multiset.coe_sumAddMonoidHom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Sat.tw, mul_pow, ← pow_mul, Nat.mul_div_cancel' hr, Multiset.sum_map_mul_left]
theorem pure_of_eventually_mem_traceSpanOfDvdDegree (xm : SimpleSystemTraceIndependence) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) (mg : Mrg l C S) (W : Sys C l S) (hW : W.Simple) (c1 : W.c = 1)
    (hd : (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite) {N} (T : Fin N → Sys C l S) (hT : IsSimplePureDistinctList T) (sp : ∀ᶠ n in atTop, W.tr n ∈ traceSpanOfDvdDegree T n) : W.Pure := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, W.GeoEq (T ρ) := by
    by_contra! x
    obtain ⟨n₀, H⟩ := xm l ka K C S h hl S (N + 1) (Fin.cons W T) subset_rfl h.2.2.2.2.1 (fun i => Fin.cases hW (fun i => (hT.1 i).1) i) fun i j => by
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro y
      · rfl
      · exact absurd y (x j)
      · exact absurd (geoEq_symm y) (x i)
      · rw [hT.2 i j y]
    obtain ⟨n₁, H1⟩ := eventually_atTop.1 (sp.and (eventually_ge_atTop n₀))
    obtain ⟨⟨μ, -, m⟩, y⟩ := H1 ((∏ ρ, (T ρ).c) * n₁) (Nat.le_mul_of_pos_left _ (Finset.prod_pos fun ρ _ => (T ρ).hc))
    obtain ⟨z, z1, z2⟩ := H _ y fun i => Fin.cases (by simp [c1]) (fun ρ => (Finset.dvd_prod_of_mem (fun ρ => (T ρ).c) (Finset.mem_univ ρ)).mul_right _) i
    refine z2 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨Fin.cons (-1) μ, fun y => by simpa using congrFun y 0, funext fun j => ?_⟩)
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, m _ (z1 j).1]
  obtain ⟨κ, hκ⟩ := mg.2.1 _ _ hW (hT.1 ρ).1 hρ
  refine pure_of_forall_norm_ev_eq_one _ fun io n hn z hz a ha => ?_
  have hc := (T ρ).hc
  have hn' := Nat.mul_pos hn hc
  have hz' := ((av.1 _ hn).2 z hz).2.1 (T ρ).c
  have e := hκ _ hn' (c1 ▸ one_dvd _) (dvd_mul_left _ _) z hz'
  have p := (hT.1 ρ).2 io _ z hz'
  have k1 : ‖io (κ ^ (n * (T ρ).c))‖ = 1 := by
    have a1 : ‖io (W.ev (n * (T ρ).c) z).prod‖ = 1 := by
      unfold Sys.ev; split_ifs
      · exact norm_map_eq_one_of_isOfFinOrder₂ io (isOfFinOrder_charpoly_roots_prod W hd _)
      · simp
    have a2 : ‖io ((T ρ).ev (n * (T ρ).c) z).prod‖ = 1 := Multiset.prod_induction (fun x => ‖io x‖ = 1) _ (fun a b x y => by simp [x, y]) (by simp) p
    rw [e, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', (((av.2.2.2.2 _).1 _ hn' z hz').1 (dvd_mul_left _ _)).1, map_mul, norm_mul, a2, mul_one, map_pow] at a1
    exact norm_eq_one_of_norm_pow_eq_one (hT.1 ρ).1.1 a1
  rw [(((av.2.2.2.2 W).1 _ hn z hz).1 (c1 ▸ one_dvd _)).2.2.2 _ hc] at e
  obtain ⟨t, t1, t2⟩ := Multiset.mem_map.1 (e ▸ Multiset.mem_map_of_mem _ ha)
  exact norm_eq_one_of_norm_pow_eq_one hc (by rw [← map_pow, ← t2, map_mul, norm_mul, k1, p t t1, mul_one])
theorem pairing_eventually_mean_mul_conj_sub_le (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (o2 : CuspFormOrthogonality l ka C S sq) (cl : CuspidalClosureProperties l ka S sq) (ex : ∃ V : P ka K, V.1 ∉ S)
    {k k'} {A A' : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A) (hA' : Cusp k' sq S A') (io : PadicAlgCl l →+* ℂ) : ∃ (e : ℕ) (m : ℕ) (x : ℂ), 1 ≤ e ∧ (A = A' → 1 ≤ m) ∧ ‖x‖ = 1 ∧
      ∀ ε, 0 < ε → ∀ᶠ n in atTop, e ∣ n → ‖(∑ z ∈ rationalPointFinset C S n, io (A.av C n z) * conj (io (A'.av C n z))) / fieldCardPow C n - m * x ^ n‖ ≤ ε := by
  by_cases t : A.IsUnramifiedTwist₂ S A'
  · obtain rfl : k = k' := by
      obtain ⟨V, hV⟩ := ex; obtain ⟨c, hc⟩ := t
      rw [← card_satake_eq_of_cusp hA hV, ← card_satake_eq_of_cusp hA' hV, hc V hV]; simp [Sat.tw]
    obtain ⟨c, c1, c2⟩ := exists_trace_eq_pow_mul_trace_of_twist h av cl hA hA' t
    obtain ⟨e, -, a2, a3⟩ := satake_trace_inner_asymptotic h av hsq o2 hA hA io
    refine ⟨e, e, conj (io c), (a2 rfl).1, fun _ => (a2 rfl).1, by simp [c1 io], fun ε hε => ?_⟩
    filter_upwards [a3 (.inr rfl) ε hε, eventually_ge_atTop 1] with n b hn x
    rw [Finset.sum_congr rfl (g := fun z => io (A.av C n z) * conj (io (A.av C n z)) * conj (io c) ^ n) fun z hz => by
      rw [c2 n hn z ((mem_rationalPointFinset av hn).1 hz)]; simp; ring, ← Finset.sum_mul, ← div_mul_eq_mul_div, ← sub_mul]
    simpa [c1 io] using b fun _ => x
  · exact ⟨1, 0, 1, le_rfl, by rintro rfl; exact absurd (satakeTwist_refl _) t, by simp, fun ε hε => (eventually_norm_trace_inner_le_of_not_twist h av hsq o2 hA hA' io t ε hε).mono fun n hn _ => by simpa using hn⟩
end PadicSections.G.FunctionFieldLanglands
