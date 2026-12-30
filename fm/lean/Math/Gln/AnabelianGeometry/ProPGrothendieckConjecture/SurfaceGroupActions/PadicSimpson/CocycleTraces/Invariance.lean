import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Centre

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
theorem th_unipotent_eq_of_mem_pp (hf : FieldNaturality) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {t B J} {l : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) {V} (hV : V ∈ X.PP t Bᶜ) :
    th X t (fun s => !![1, l s; 0, 1]) V = !![0, cr X t 1 l V; 0, 0] := by
  rw [(hf p X hp t B J 2 _ h V hV).2.2 l !![0, 1; 0, 0] h ⟨∅, Set.finite_empty, fun s _ => by
    beta_reduce
    rw [matrix_exp_of_sq_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;> simp [sq])]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem rc_trivial_of_rc_invariance {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t B J n} {ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) : IsUnramifiedContinuousRep X t B J (n := 0) 1 :=
  ⟨h.1, h.2.1, h.2.2.1, rfl, fun _ _ _ _ => Subsingleton.elim _ _, fun ε e => (h.2.2.2.2.2.1 ε e).imp fun _ k => ⟨k.1, fun s hs => ⟨(k.2 s hs).1, fun i => i.elim0⟩⟩,
    fun V hV s hs e => ⟨(h.2.2.2.2.2.2 V hV s hs e).1, rfl⟩⟩
theorem cr_smul_eq_of_mem (hf : FieldNaturality) (cr' : CornerRules) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {t B J} {l : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (hJ : J ≤ X.PointwiseFixingSubgroup {t})
    {s} (hs : s ∈ J) {V} (hV : V ∈ X.PP t Bᶜ) : cr X t 1 l (s • V) = cr X t 1 l V := by
  have st : s t = t := mem_Fx_iff_forall_apply_eq.1 (hJ hs) t rfl
  have := ((cr' p X hp t B J V hV).1 2 _ (fun _ => 1)).2 h s hs st
  rw [th_unipotent_eq_of_mem_pp hf hp h hV, th_unipotent_eq_of_mem_pp hf hp h (smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_Cs_iff.2 ⟨st, fun a => mem_Fx_iff_forall_apply_eq.1 (h.2.2.1 hs) _ ⟨a, rfl⟩⟩) hV)] at this
  simpa using congrFun (congrFun this 0) 1
theorem lp_hv' : W0 → FieldOnChart → ChartReductionStatement → FieldNaturality → CornerRules → SimplePoleFormDecomposition → CornerIsLogarithmicForm := by
  intro w th' cn hf cr' hb p _ X hp t B J l h hJ hB
  obtain ⟨n, c, co, ne⟩ := cn p X hp t B h.1 h.2.1 hB
  choose a ne using ne
  have M := fun i => (w.mo p X hp (c i)).some
  have y : ∀ i, (c i).Y0 ⊆ X.PP t Bᶜ := fun i => co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (c i).Y0) i
  choose Θ h1 _ h3 using fun i => th' p X hp (c i) (M i) t B J 2 _ (a i) h hJ (y i) (ne i).2.1
  obtain ⟨m, u, G, g1, g2, g3⟩ := hb p X hp t B J (cr X t 1 l) n c M a (fun i => Θ i 0 1) (rc_trivial_of_rc_invariance h) hJ co ne (fun s hs V hV => cr_smul_eq_of_mem hf cr' hp h hJ hs hV)
    fun i W k => congrFun (congrFun (h1 i W k) 0) 1
  refine ⟨m, u, G, g1, g2, fun V r u' hP hr s hs x hV hx => ?_⟩
  obtain ⟨i, hi⟩ := boundaryPlacesOnCharts_of_hypothesis w p X hp t B n c co V _ _ hP
  obtain ⟨N, N0, e⟩ := h3 i ⟨V, hi⟩ r u' hP hr s hs x hV hx
  have z : ∀ j k, ¬ (j = 0 ∧ k = 1) → Θ i j k = 0 := fun j k o => eq_of_forall_Y0_e_eq w hp (M i) fun W m => by
    have := congrFun (congrFun (h1 i W m) j) k
    rw [th_unipotent_eq_of_mem_pp hf hp h (y i m)] at this
    rw [map_zero]; refine this.trans ?_
    fin_cases j <;> fin_cases k <;> simp at o ⊢
  have pw : ∀ N : ℕ, !![1, l s; 0, 1] ^ N = !![1, N * l s; 0, 1] := fun N => by
    induction N with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ N ih => rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;> simp [add_mul, add_comm]
  rw [pw, matrix_exp_of_sq_eq_zero (by ext j k; fin_cases j <;> fin_cases k <;> simp [sq, Matrix.mul_apply, z])] at e
  have e := congrFun (congrFun e 0) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, g3, smul_eq_mul, mul_assoc] at e
  have e : l s = _ := mul_left_cancel₀ (Nat.cast_ne_zero.2 N0) (e.trans (by rw [Matrix.one_apply_ne (by decide), zero_add]))
  rw [e, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  obtain ⟨b, hb⟩ := (ne i).2.1
  have q := chart_centre_valuation_ev (a := a i) (coeff_ne_zero_of_transcendental h.1 hb) (y i) hi hP
  have t0 : t - X.c (a i) ≠ 0 := fun z => h.1 (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, (sub_eq_zero.1 z).symm⟩)
  rw [mul_left_comm]
  refine congrArg _ ?_
  rcases hb with hb | hb
  · obtain ⟨-, -, q1, q2, -, q3⟩ := q.2.1 hb
    rw [q3, q2, q1]; simp [PadicComplex.coe_eq]
  · obtain ⟨-, -, -, -, q2, q3⟩ := q.2.2 hb
    have q0 : X.ev V (u' / (t - X.c (a i))) ≠ 0 := by simp [q3]
    have u0 : u' ≠ 0 := fun z => q0 (by simp [z, place_ev_zero hi.1])
    have := (div_mem_and_ev_div hi.1 ((g1 k).2.2 V _ _ hP) q2 q0).2
    rw [show u' * G k / (u' / (t - X.c (a i))) = (t - X.c (a i)) * G k by field_simp] at this
    rw [this, q3]; simp [PadicComplex.coe_eq, div_neg]
end ProPGrothendieck.PadicSimpsonCocycles
