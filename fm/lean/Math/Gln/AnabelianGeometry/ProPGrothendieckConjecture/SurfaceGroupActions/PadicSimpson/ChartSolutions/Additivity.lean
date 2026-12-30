import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.SolutionOnFixer

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] (ex : PadicExponential) (hp : p ≠ 2) {A A' : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedRing A'] [NormedAlgebra ℚ_[p] A'] [IsUltrametricDist A'] [CompleteSpace A'] (o : ‖(1 : A)‖ ≤ 1) {n : ℕ} {x y : Matrix (Fin n) (Fin n) A} (hx : ∀ i j, ‖x i j‖ ≤ (p : ℝ)⁻¹)
include ex hp o hx
theorem matrix_exp_add_of_commute_of_small (hy : ∀ i j, ‖y i j‖ ≤ (p : ℝ)⁻¹) (h : Commute x y) : exp (x + y) = exp x * exp y :=
  ((ex p (Mx (Fin n) A) hp (Mx.one_le o)).1 x y ((Mx.le_iff _ (by positivity)).2 hx) ((Mx.le_iff _ (by positivity)).2 hy)).2.2 h
theorem isUnit_matrix_exp_of_small : IsUnit (exp x) := exp_unit (E := Mx (Fin n) A) ex hp (Mx.one_le o) ((Mx.le_iff _ (by positivity)).2 hx)
theorem matrix_exp_map_of_contracting (o' : ‖(1 : A')‖ ≤ 1) (f : A →+* A') (hf : ∀ a, ‖f a‖ ≤ ‖a‖) : (exp x).map f = exp (x.map f) :=
  exp_nat (E := Mx (Fin n) A) (E' := Mx (Fin n) A') ex hp (Mx.one_le o) (Mx.one_le o') f.mapMatrix
    (Continuous.matrix_map continuous_id (AddMonoidHomClass.continuous_of_bound f 1 fun a => by rw [one_mul]; exact hf a))
    ((Mx.le_iff _ (by positivity)).2 hx) ((Mx.le_iff _ (by positivity)).2 fun i j => (hf _).trans (hx i j))
theorem matrix_exp_eq_one_add_of_mul_self_eq_zero₂ (h : x * x = 0) : exp x = 1 + x := by
  have a : HasSum (fun k : ℕ => (k.factorial : ℚ_[p])⁻¹ • x ^ k) (exp x) :=
    ((ex p (Mx (Fin n) A) hp (Mx.one_le o)).1 x x ((Mx.le_iff _ (by positivity)).2 hx) ((Mx.le_iff _ (by positivity)).2 hx)).1
  refine (a.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range 2) fun k hk => ?_)).trans (by simp [Finset.sum_range_succ])
  rw [pow_eq_zero_of_le (m := 2) (by rw [Finset.mem_range] at hk; omega) (by rw [sq, h]), smul_zero]
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c)
theorem chart_ring_norm_one_le_one : ‖(1 : M.A)‖ ≤ 1 := (M.nm _ _).2 fun V => by rw [map_one, norm_one]
theorem hu_iso (s : c.G) (a : M.A) : ‖s • a‖ ≤ ‖a‖ := (M.nm _ _).2 fun W => by
  rw [M.eq s ⟨_, smul_mem_Y_of_mem_G s⁻¹.2 W.2⟩ W _ (smul_inv_smul s.1 W.1).symm, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.norm_padicAbsGalois_smul]
  exact (M.nm a _).1 le_rfl _
theorem smul_chartElement_eq_self_of_fixed {s : c.G} (hs : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃) {f : X.Ω} (hf : f ∈ c.Rb) (e : s.1 f = f) : s • M.j f = M.j f := M.inj fun W => by
  have m := smul_mem_Y_of_mem_G s⁻¹.2 W.2
  have q : W.1 = s.1 • s⁻¹.1 • W.1 := (smul_inv_smul s.1 W.1).symm
  have k := ev_smul_apply_of_fixes_c m.1 (fun a => mem_pointwiseFixer_iff_forall.1 hs _ ⟨a, rfl⟩) (hf.2.choose_spec _ m).1
  rw [← q, e] at k
  rw [M.eq s ⟨_, m⟩ W _ q, M.ej _ hf, M.ej _ hf, res_eq_one_iff_fixes_Cs.2 hs, k]
  exact one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) _
theorem solvesRepEquation_trivial : solvesRepEquation M (n := 1) (fun _ => 1) ∅ 1 0 := fun s _ => ⟨Matrix.map_zero _ (smul_zero s), fun i j => by simp, by
  rw [smul_zero, exp_zero, Matrix.map_one _ M.k.map_zero M.k.map_one, Matrix.map_one _ (smul_zero s) (smul_one s)]⟩
variable {M}
theorem exists_additive_solution_on_fixer (ex : PadicExponential) (uk : OperatorCanonicalOnCircle) (hp : p ≠ 2) (g : c.g = Polynomial.X) {l : X.Au → ℂ_[p]} {S η} {d : (Matrix (Fin 2) (Fin 2) M.A)ˣ} (fS : S.Finite)
    (h : solvesRepEquation M (fun s => !![1, l s; 0, 1]) S d.1 η) (h1 : ‖(d.1 - 1) 1 1‖ < 1) {f : M.A} (hf : f = (d.1 * η * d⁻¹.1) 0 1) :
    ∃ (T : Set X.Ω) (u : M.A), T.Finite ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → s • f = f ∧ M.k (l s) + s • u = u + (c.κ s : ℚ_[p]) • f := by
  obtain ⟨a1, T, fT, a2⟩ := comparison_matrix_fixed_on_fixer uk hp g (P := !![1; 0]) ⟨∅, Set.finite_empty, fun s _ => by simp⟩ Set.finite_empty fS (solvesRepEquation_trivial M) h
  obtain ⟨b1, U, fU, b2⟩ := comparison_matrix_fixed_on_fixer uk hp g (P := !![0, 1]) (d' := 1) ⟨∅, Set.finite_empty, fun s _ => by simp⟩ fS Set.finite_empty h (solvesRepEquation_trivial M)
  have q1 : ∀ (x : Matrix (Fin 2) (Fin 2) M.A) i, (x * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ_[p]).map M.k) i 0 = x i 0 := fun x i => by simp [Matrix.mul_apply]
  have q2 : ∀ (x : Matrix (Fin 2) (Fin 2) M.A) i, ((!![0, 1] : Matrix (Fin 1) (Fin 2) ℂ_[p]).map M.k * x) 0 i = x 1 i := fun x i => by simp [Matrix.mul_apply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, inv_one, Units.val_one, Matrix.one_mul] at a1 a2 b1 b2
  have t1 : ∀ i, (d.1 * η * d⁻¹.1) i 0 = 0 := fun i => by rw [← q1 (d.1 * η * d⁻¹.1), Matrix.mul_assoc, Matrix.mul_assoc, a1, Matrix.mul_zero]; rfl
  have t2 : ∀ i, (d.1 * η * d⁻¹.1) 1 i = 0 := fun i => by rw [← q2 (d.1 * η * d⁻¹.1), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← b1, Matrix.zero_mul]; rfl
  have t : d.1 * η * d⁻¹.1 = !![0, f; 0, 0] := by rw [Matrix.eta_fin_two (d.1 * η * d⁻¹.1), t1, t1, t2, hf]
  rw [Units.mul_inv_eq_iff_eq_mul] at t
  have t' := t
  rw [← Units.eq_inv_mul_iff_mul_eq] at t'
  have nil : η * η = 0 := by
    nth_rw 1 [t']
    rw [mul_assoc, mul_assoc, t, ← mul_assoc _ _ d.1, show !![0, f; 0, 0] * !![0, f; 0, 0] = 0 by ext i j; fin_cases i <;> fin_cases j <;> simp, zero_mul, mul_zero]
  obtain ⟨v, hv⟩ : ∃ v, d.1 1 1 * v = 1 := by
    have : d.1 1 1 = 1 - -(d.1 - 1) 1 1 := by simp
    rw [this]; exact ⟨_, (Units.oneSub _ (by rwa [norm_neg])).mul_inv⟩
  have i0 : d.1 0 0 * d⁻¹.1 0 0 + d.1 0 1 * d⁻¹.1 1 0 = 1 := by simpa [Matrix.mul_apply] using congrFun (congrFun d.mul_inv 0) 0
  have e1 : ∀ i, η i 1 = d⁻¹.1 i 0 * (f * d.1 1 1) := fun i => by rw [t']; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  refine ⟨S ∪ T ∪ U, d.1 0 1 * v, (fS.union fT).union fU, fun s hs => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h s (hu_sub (by grind) hs)
  have f1 : ∀ i, s • d⁻¹.1 i 0 = d⁻¹.1 i 0 := fun i => by simpa only [Matrix.map_apply, q1] using congrFun (congrFun (a2 s (hu_sub (by grind) hs)) i) 0
  have f2 : s • d.1 1 1 = d.1 1 1 := by simpa only [Matrix.map_apply, q2] using congrFun (congrFun (b2 s (hu_sub (by grind) hs)) 0) 1
  have f3 : ∀ i, d⁻¹.1 i 0 * (s • f * d.1 1 1) = d⁻¹.1 i 0 * (f * d.1 1 1) := fun i => by simpa only [Matrix.map_apply, e1, smul_mul', f1, f2] using congrFun (congrFun c1 i) 1
  have f4 : d.1 1 1 * s • v = 1 := by rw [← f2, ← smul_mul', hv, smul_one]
  have f5 : s • v = v := by linear_combination v * f4 - (s • v) * hv
  rw [matrix_exp_eq_one_add_of_mul_self_eq_zero₂ ex hp (chart_ring_norm_one_le_one M) (x := (c.κ s : ℚ_[p]) • η) c2 (by rw [smul_mul_smul_comm, nil, smul_zero]), mul_add, mul_one, mul_smul_comm, t] at c3
  have f6 : s • d.1 0 1 + M.k (l s) * d.1 1 1 = d.1 0 1 + (c.κ s : ℚ_[p]) • f * d.1 1 1 := by simpa [Matrix.mul_apply, f2, Matrix.vecMul, dotProduct] using congrFun (congrFun c3 0) 1
  refine ⟨?_, ?_⟩
  · linear_combination v * d.1 0 0 * f3 0 + v * d.1 0 1 * f3 1 - (s • f - f) * d.1 1 1 * v * i0 - (s • f - f) * hv
  · rw [smul_mul', f5]
    linear_combination v * f6 - (M.k (l s) - (c.κ s : ℚ_[p]) • f) * hv
end
theorem hf3_of : W0 → RestrictionSmallCharts → FieldOnChart₂ → CircleChartsWithDerivation → RestrictionToSmallCircles → OperatorCanonicalOnCircle → ChartValueCharacterProperty := by
  intro w re he ck rs uk p _ X hp t B J n ρ h V hV l N h' ⟨S1, f1, hN⟩
  obtain ⟨c, M, W, z, r, g, e, rfl, -, y, a0⟩ := exists_small_circle_chart_through_place ck w.2.2.2.2.2.2.2.2.2.2.2.2.1 hp h.1 h.2.1 hV one_pos
  have hg := ((ck p X hp t h.1).2.2 c z r g e).2.2.2.2 M
  obtain ⟨d, η, S, fS, n1, k⟩ := exists_unit_solvesRepEquation_near_one re he hp h' M e y
  have q : cr X t 1 l W = ((X.ev W t - z : Qb p) : ℂ_[p])⁻¹ * M.e W ((d.1 * η * d⁻¹.1) 0 1) :=
    (congrFun (congrFun (hu_eq w re he ck rs uk hp h' hV (hg _ _ W _ (hd_of_solvesRepEquation a0 fS k))) 0) 1).symm
  obtain ⟨T, u, fT, k1⟩ := exists_additive_solution_on_fixer w.1 uk hp g fS k (n1 1 1) rfl
  generalize (d.1 * η * d⁻¹.1) 0 1 = f at q k1
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨δ, d0, hδ⟩ : ∃ δ > 0, ∀ i j, δ * ‖N i j‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨C, C0, hC⟩ : ∃ C > 0, ∀ i j, ‖N i j‖ ≤ C := ⟨‖(show Mx (Fin n) ℂ_[p] from N)‖ + 1, by positivity, fun i j => (Mx.ent _ i j).trans (by linarith)⟩
    exact ⟨(p : ℝ)⁻¹ / C, by positivity, fun i j => (mul_le_mul_of_nonneg_left (hC i j) (by positivity)).trans_eq (div_mul_cancel₀ _ C0.ne')⟩
  obtain ⟨S2, f2, hl⟩ := h'.2.2.2.2.2.1 δ d0
  obtain ⟨_, ⟨b, hb, rfl⟩, nb⟩ := M.de.exists_dist_lt u d0
  rw [dist_eq_norm] at nb
  have sm : ∀ a : M.A, ‖a‖ ≤ δ → ∀ i j, ‖(a • N.map M.k) i j‖ ≤ (p : ℝ)⁻¹ := fun a ha i j =>
    (norm_mul_le a _).trans ((mul_le_mul ha (M.k_norm _) (norm_nonneg _) d0.le).trans (hδ i j))
  have cm : ∀ a a' : M.A, Commute (a • N.map M.k) (a' • N.map M.k) := fun a a' => ((Commute.refl _).smul_left _).smul_right _
  obtain ⟨D, hD⟩ := isUnit_matrix_exp_of_small w.1 hp (chart_ring_norm_one_le_one M) (sm _ nb.le)
  have sol : solvesRepEquation M ρ (S1 ∪ S2 ∪ T ∪ {b}) D.1 (f • N.map M.k) := fun s hs => by
    have cs : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := Fx_antitone Set.subset_union_right hs
    obtain ⟨k2, k3⟩ := k1 s (hu_sub (by grind) hs)
    have m : ∀ a : M.A, (a • N.map M.k).map (MulSemiringAction.toRingHom c.G M.A s) = (s • a) • N.map M.k := fun a => Matrix.ext fun i j =>
      (smul_mul' s a _).trans (congrArg _ (fixerSolution_k M cs _))
    have l1 : ‖l s‖ ≤ δ := by simpa using (hl s (hu_sub (by grind) hs)).2 0 1
    have l2 := (M.k_norm _).trans l1
    have l3 := (hu_iso M s _).trans nb.le
    have k4 : M.k (l s) + s • (u - M.j b) = (u - M.j b) + (c.κ s : ℚ_[p]) • f := by
      rw [smul_sub, smul_chartElement_eq_self_of_fixed M cs hb (mem_pointwiseFixer_iff_forall.1 hs _ (by simp))]; linear_combination k3
    have l4 : ‖(c.κ s : ℚ_[p]) • f‖ ≤ δ := by
      rw [show (c.κ s : ℚ_[p]) • f = M.k (l s) + s • (u - M.j b) + -(u - M.j b) by rw [k4]; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le l2 l3)) (by rw [norm_neg]; exact nb.le))
    refine ⟨(m f).trans (by rw [k2]), fun i j => by simpa only [smul_assoc, Matrix.smul_apply] using sm _ l4 i j, ?_⟩
    have x1 := matrix_exp_map_of_contracting w.1 hp (chart_ring_norm_one_le_one M) (sm _ nb.le) (chart_ring_norm_one_le_one M) (MulSemiringAction.toRingHom c.G M.A s) (hu_iso M s)
    have x2 := matrix_exp_map_of_contracting w.1 hp (x := l s • N) (by simp) (fun i j => (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right l1 (norm_nonneg _)).trans (hδ i j))) (chart_ring_norm_one_le_one M) M.k M.k_norm
    rw [show (l s • N).map M.k = M.k (l s) • N.map M.k from Matrix.ext fun i j => map_mul M.k _ _] at x2
    rw [m] at x1
    change _ * D.1.map (MulSemiringAction.toRingHom c.G M.A s) = _
    rw [hD, hN s (hu_sub (by grind) hs), x1, x2, ← smul_assoc, ← matrix_exp_add_of_commute_of_small w.1 hp (chart_ring_norm_one_le_one M) (sm _ l2) (sm _ l3) (cm _ _), ← matrix_exp_add_of_commute_of_small w.1 hp (chart_ring_norm_one_le_one M) (sm _ nb.le) (sm _ l4) (cm _ _),
      ← add_smul, ← add_smul, k4]
  have cD : Commute D.1 (f • N.map M.k) := hD ▸ (cm _ _).exp_left
  rw [← hu_eq w re he ck rs uk hp h hV (hg _ _ W _ (hd_of_solvesRepEquation a0 (((f1.union f2).union fT).union (Set.finite_singleton b)) sol)), cD.eq, Units.mul_inv_cancel_right, q, mul_smul]
  congr 1
  exact Matrix.ext fun i j => (map_mul (M.e W) _ _).trans (congrArg _ (M.ek W _))
end ProPGrothendieck.PadicSimpsonCocycles
