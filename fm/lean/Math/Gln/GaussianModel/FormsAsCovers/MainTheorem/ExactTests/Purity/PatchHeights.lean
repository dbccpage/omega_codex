import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.HeightSeries

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset NumberField FormsAsCovers.Infinity FormsAsCovers.Near.Copy Exact.Pure
open Grand (HasField Fld frank)
open FormsAsCovers.Tests.Flat (Label std)
open Grand.Limit (Divisors IsConvex DominatedSizeLE)
open MvPolynomial (X rename)
variable {n N m o : ℕ} {ε : ℝ} {φ ω : Label n → ℝ}

theorem isMild_of_gentle (h : IsGentle φ 1) : IsMild φ := ⟨h.abs_le, 1, lipschitzWith_of_nnnorm_fderiv_le (h.smooth.differentiable two_ne_zero) fun x =>
  show ‖_‖ ≤ (1 : ℝ) by simpa using h.two x 1 one_le_two⟩

theorem gentle_mul (h : IsGentle ω 1) (k : IsGentle φ 4⁻¹) : IsGentle (ω * φ) 1 := ⟨h.smooth.mul k.smooth, fun x i le => by
  refine (norm_iteratedFDeriv_mul_le h.smooth k.smooth x (mod_cast le)).trans ((sum_le_sum fun j m => (?_ : _ ≤ (i.choose j : ℝ) * 1 * 4⁻¹)).trans ?_)
  · grw [h.two x j (by grind), k.two x _ (by omega)]
  · interval_cases i <;> norm_num [sum_range_succ]⟩

theorem exists_gentle_sum {Q : Label n → MvPolynomial Bool ℝ} (pε : 0 < ε) (degree : ∀ g, (Q g).IsHomogeneous m) (smooth : ∀ d, ContDiffOn ℝ 2 (Q · |>.coeff d) (Metric.ball std ε)) :
    ∃ (ι : Type) (_ : Fintype ι) (φ : ι → Label n → ℝ) (q : ι → MvPolynomial Bool ℝ), (∀ d, IsGentle (φ d) 4⁻¹ ∧ (q d).IsHomogeneous m) ∧ ∀ g, dist g std ≤ ε / 2 → Q g = ∑ d, φ d g • q d := by
  let χ : ContDiffBump (std (n := n)) := ⟨ε / 2, 3 * ε / 4, by positivity, by linarith⟩
  choose a pa gentle using fun d => exists_gentle (w := ⇑χ * fun g => (Q g).coeff d) (contDiff_iff_contDiffAt.2 fun x => (lt_or_ge (dist x std) ε).elim
    (fun i => χ.contDiffAt.mul ((smooth d).contDiffAt (Metric.isOpen_ball.mem_nhds i))) fun le => (contDiffAt_const (c := 0)).congr_of_eventuallyEq <|
      (notMem_tsupport_iff_eventuallyEq.1 (show x ∉ tsupport χ by rw [χ.tsupport_eq]; exact not_le.2 (show 3 * ε / 4 < _ by linarith))).mono fun _ e => mul_eq_zero_of_left e _)
    χ.hasCompactSupport.mul_right
  refine ⟨(univ : Finset Bool).finsuppAntidiag m, inferInstance, _, fun d => .monomial d (4 * a d), fun d => ⟨((gentle d).smul (4 * a d)⁻¹).mono ?_, MvPolynomial.isHomogeneous_monomial _ ?_⟩, fun g le => ?_⟩
  · have := pa d; rw [abs_of_pos (by positivity)]; apply le_of_eq; field_simp
  · exact (Finsupp.degree_eq_sum _).trans (mem_finsuppAntidiag.1 d.2).1
  refine (Q g).as_sum.trans ((sum_subset (s₂ := finsuppAntidiag univ m) (fun d i => ?_) (by simp)).trans ((sum_coe_sort ..).symm.trans (sum_congr rfl fun d _ => ?_)))
  · exact mem_finsuppAntidiag.2 ⟨by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using degree g (MvPolynomial.mem_support_iff.1 i), subset_univ _⟩
  · have := pa d
    rw [MvPolynomial.smul_monomial]; congr 1; simp only [Pi.smul_apply, Pi.mul_apply, χ.one_of_mem_closedBall le, smul_eq_mul]; field_simp

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {P : Type} [Divisors P] {pr : P → Graph.Pair n} {A : TubeFamily N pr ε} {V : P → ℝ} {ψ : ℝ → ℝ}

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] in
theorem IsHeight.congr {z W G : P → ℝ} {g : P → Label n} {Θ Q Q'} (h : IsHeight z W G g Θ Q) (e : ∀ p, 0 < G p → Q (g p) = Q' (g p)) : IsHeight z W G g Θ Q' := fun κ Δ d pos le =>
  (h κ Δ d pos le).imp fun _ => .imp_right fun k R one η p => (k R one η p).mono fun _ k x on => e x on ▸ k x on

theorem TubeFamily.IsBand.theta_eq (band : A.IsBand o ψ V) (f i) : (band.patches f).Θ i = rename (· ∘ down) ((A.patches f).Θ i) := by
  simp only [IsBand.patches, TubeFamily.patches, Copies.patches, polyOf_pull pulls_down A.u, MvPolynomial.rename_rename]; rfl

theorem TubeFamily.IsBand.series (band : A.IsBand o ψ V) (h : True.IsFamily pr) (pε : 0 < ε) (wide : A.IsWide) (height : A.HasHeight) (f) :
    Nonempty (Series n (frank n - 2) (fun x => (pr (down x)).chain.z) (A.W ∘ down) (point (V ∘ down) coord) (band.patches f) (origin ∘ down)) := by
  obtain ⟨Q, degree, smooth, height⟩ := height
  obtain ⟨ι, _, φ, Q', good, eq⟩ := exists_gentle_sum pε degree smooth
  obtain ⟨M, weighs⟩ := band.tubes.weighs
  have two (i : ℕ) : (2 : ℝ) ≤ i + 2 := by simp
  have grows {u : ℕ → Many n (Up P) A.j → ℝ} {M} (d : ∀ i, DominatedSizeLE (u i) M) := (True.grows_of two (Polar.convex_divisor_aux_of_bounded fun R => |M| * R ^ A.j) fun i => (Many.domLE (d i) (f.h i)).mono (by
    have := (f.h i).one_le; grw [le_abs_self M, f.size i, one_le_two])).eventually two (by simpa using (summable_nat_add_iff 2).2 (Real.summable_nat_pow_inv.2 one_lt_two))
  obtain ⟨H, cH, large⟩ := (eventually_all.2 fun d => grows fun i => weighs _ (gentle_mul (f.gentle i) (good d).1)).and
    (eventually_all.2 fun b => grows fun _ => (eventually_domLE (isWhole.div.1 ((pulls_down (P := P)).many.div (A.u (.inl b)).2))).exists.choose_spec)
  have cz := pulls_down (Near.Copy.convex_z (c := fun p => (pr p).chain) ⟨h.chains.2, h.chains.3⟩)
  obtain ⟨first, slot⟩ := large (H + fun x => (pr (down x)).chain.z) (cz.congr (by simp))
  obtain ⟨q, first, slot⟩ := ((eventually_all.2 first).and (eventually_all.2 slot)).exists
  refine ⟨ι, φ, Q', f.w, fun i x => A.tubes.data.g (f.h i, down x), fun i b x => (A.u (.inl b)).1 (f.h i, down x), _, q, fun i => (wide (f.h i)).some.pull pulls_down, cH.add cz,
    fun d => (good d).2, fun _ => rfl, fun i => ⟨isMild_of_gentle (f.gentle i), fun d => ⟨isMild_of_gentle (gentle_mul (f.gentle i) (good d).1), ((good d).1.mono (by norm_num)).abs_le⟩⟩,
    fun _ _ => min_le_left .., fun i => ?_, fun _ _ => rfl, ⟨((cH.add cz).add cz).congr (by simp), cH.congr (by simp)⟩,
    fun i d => ⟨(first d i).1, (first d i).2⟩, fun i b => ⟨(slot b i).1, (slot b i).2⟩⟩
  rw [band.theta_eq]
  refine (height f i).congr fun x on => ?_
  exact (congrArg _ (eq (A.tubes.data.g (f.h i, down x)) (Timed.labelled_dist (A.tubes.data.labelled (f.h i, down x) (lt_min_iff.1 on).1)))).trans
    ((map_sum ..).trans (sum_congr rfl fun _ _ => map_smul ..))

end FormsAsCovers.Summit.Exact
