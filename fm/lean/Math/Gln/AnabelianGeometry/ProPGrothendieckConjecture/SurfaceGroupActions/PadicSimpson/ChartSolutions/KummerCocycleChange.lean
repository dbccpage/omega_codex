import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.RestrictionMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.CompletedRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] (ex : PadicExponential) (hp : p ≠ 2) {A A' : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedRing A'] [NormedAlgebra ℚ_[p] A'] [IsUltrametricDist A'] [CompleteSpace A'] {n : ℕ}
include ex hp
theorem matrix_exp_add_of_commute_of_norm_le (o : ‖(1 : A)‖ ≤ 1) {x y : Matrix (Fin n) (Fin n) A} (hx : ∀ i j, ‖x i j‖ ≤ (p : ℝ)⁻¹) (hy : ∀ i j, ‖y i j‖ ≤ (p : ℝ)⁻¹) (c : Commute x y) :
    exp (x + y) = exp x * exp y :=
  ((ex p (Mx (Fin n) A) hp (Mx.one_le o)).1 x y ((Mx.le_iff _ (by positivity)).2 hx) ((Mx.le_iff _ (by positivity)).2 hy)).2.2 c
theorem isUnit_matrix_exp_of_norm_le (o : ‖(1 : A)‖ ≤ 1) {x : Matrix (Fin n) (Fin n) A} (hx : ∀ i j, ‖x i j‖ ≤ (p : ℝ)⁻¹) : IsUnit (exp x) :=
  exp_unit (E := Mx (Fin n) A) ex hp (Mx.one_le o) ((Mx.le_iff _ (by positivity)).2 hx)
theorem matrix_exp_map_of_norm_le (o : ‖(1 : A)‖ ≤ 1) (o' : ‖(1 : A')‖ ≤ 1) (f : A →+* A') (hf : ∀ a, ‖f a‖ ≤ ‖a‖) {x : Matrix (Fin n) (Fin n) A} (hx : ∀ i j, ‖x i j‖ ≤ (p : ℝ)⁻¹) :
    (exp x).map f = exp (x.map f) :=
  exp_nat (E := Mx (Fin n) A) (E' := Mx (Fin n) A') ex hp (Mx.one_le o) (Mx.one_le o') f.mapMatrix
    (Continuous.matrix_map continuous_id (AddMonoidHomClass.continuous_of_bound f 1 fun a => by rw [one_mul]; exact hf a))
    ((Mx.le_iff _ (by positivity)).2 hx) ((Mx.le_iff _ (by positivity)).2 fun i j => (hf _).trans (hx i j))
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c)
theorem chartRing_norm_one_le_one : ‖(1 : M.A)‖ ≤ 1 := (M.nm _ _).2 fun V => by simp
theorem k_zC_mul_eq_smul (x : ℤ_[p]) (a : M.A) : M.k (zC p x) * a = (x : ℚ_[p]) • a := by
  have kc : Continuous M.k := AddMonoidHomClass.continuous_of_bound M.k 1 fun a => by rw [one_mul]; exact M.k_norm a
  have ac : Continuous (algebraMap ℚ_[p] ℂ_[p]) := AddMonoidHomClass.continuous_of_bound _ 1 fun a => by rw [one_mul]; exact (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_algebraMap a).le
  have : ∀ q : ℚ_[p], M.k (algebraMap ℚ_[p] ℂ_[p] q) = q • (1 : M.A) := fun q =>
    (Padic.denseRange_ratCast p).induction_on q (isClosed_eq (kc.comp ac) (continuous_id.smul continuous_const)) fun x => by
      simpa using map_ratCast_smul (M.k.comp (algebraMap ℚ_[p] ℂ_[p])) ℚ_[p] ℚ_[p] x 1
  exact (congrArg (· * a) (this x)).trans (by simp)
theorem isChartSolution_of_kummerCocycle_change (ex : PadicExponential) (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (t : X.Ω) (z : Qb p) {n : ℕ} (ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]) (W : c.Y) (θ : Matrix (Fin n) (Fin n) ℂ_[p])
    (S : Set X.Ω) (d η : Matrix (Fin n) (Fin n) M.A) (u β : M.A) (x : c.G → ℤ_[p]) (fS : S.Finite) (hd : (d.map (M.e W)).det ≠ 0)
    (hv : ((X.ev W t - z : Qb p) : ℂ_[p]) • θ * d.map (M.e W) = M.e W β • (d * η).map (M.e W))
    (h : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) → s • β = β ∧ M.k (zC p (x s)) = s • u - u + (c.κ s : ℚ_[p]) • β ∧ η.map (s • ·) = η ∧ (∀ i j, ‖(x s : ℚ_[p]) • η i j‖ ≤ (p : ℝ)⁻¹) ∧
      (ρ s).map M.k * d.map (s • ·) = d * exp ((x s : ℚ_[p]) • η)) : IsChartSolution t c M z ρ W θ := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨N, N0, hN⟩ : ∃ N : ℝ, 0 < N ∧ ∀ i j, ‖η i j‖ ≤ N := ⟨‖(show Mx (Fin n) M.A from η)‖ + 1, by positivity, fun i j => (Mx.ent _ i j).trans (by linarith)⟩
  obtain ⟨_, ⟨f, hf, rfl⟩, hu⟩ := M.de.exists_dist_lt u (ε := (p : ℝ)⁻¹ / N) (by positivity)
  rw [dist_comm, dist_eq_norm] at hu
  obtain ⟨v, e⟩ : ∃ v, v = M.j f - u := ⟨_, rfl⟩
  rw [← e] at hu
  have sm : ∀ w : M.A, ‖w‖ = ‖v‖ → ∀ i j, ‖(w • η) i j‖ ≤ (p : ℝ)⁻¹ := fun w hw i j =>
    (norm_mul_le w (η i j)).trans ((mul_le_mul (hw.trans_le hu.le) (hN i j) (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ N0.ne'))
  have cm : Commute η (exp (v • η)) := ((Commute.refl η).smul_right v).exp_right
  refine ⟨insert f S, d * exp (v • η), β • η, fS.insert f, ?_, ?_, fun s hs => ?_⟩
  · rw [Matrix.map_mul, Matrix.det_mul]
    exact mul_ne_zero hd ((Matrix.isUnit_iff_isUnit_det _).1 ((isUnit_matrix_exp_of_norm_le ex hp (chartRing_norm_one_le_one M) (sm v rfl)).map (M.e W).mapMatrix)).ne_zero
  · rw [Matrix.map_mul, ← mul_assoc, hv, mul_smul_comm, mul_assoc, ← cm.eq, ← mul_assoc, smul_mul_assoc, ← Matrix.map_mul]
    ext i j; exact (map_mul (M.e W) _ _).symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := h s (Fx_antitone (Set.union_subset_union_left _ (Set.subset_insert _ _)) hs)
  have h3' : ∀ i j, s • η i j = η i j := fun i j => congrFun (congrFun h3 i) j
  have sf : s • M.j f = M.j f := by rw [M.j_act ev hp s hf, mem_pointwiseFixer_iff_forall.1 hs f (.inl (.inl rfl))]
  have q : (x s : ℚ_[p]) • η + (s • v) • η = v • η + (c.κ s : ℚ_[p]) • β • η := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← k_zC_mul_eq_smul, h2, e, smul_sub, sf]; ring
  have b : ∀ i j, ‖((c.κ s : ℚ_[p]) • β • η) i j‖ ≤ (p : ℝ)⁻¹ := fun i j => by
    rw [← sub_eq_iff_eq_add'.2 q, Matrix.sub_apply, Matrix.add_apply, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h4 i j) (sm _ (M.iso s v) i j))) ?_)
    rw [norm_neg]; exact sm v rfl i j
  refine ⟨by ext i j; simp [smul_mul', h1, h3'], b, ?_⟩
  have m : (d * exp (v • η)).map (s • ·) = d.map (s • ·) * exp ((s • v) • η) := by
    have := matrix_exp_map_of_norm_le ex hp (chartRing_norm_one_le_one M) (chartRing_norm_one_le_one M) (MulSemiringAction.toRingHom c.G M.A s) (fun a => (M.iso s a).le) (sm v rfl)
    rw [show (v • η).map (MulSemiringAction.toRingHom c.G M.A s) = (s • v) • η by ext i j; simp [smul_mul', h3']] at this
    rw [← this]; exact Matrix.map_mul (f := MulSemiringAction.toRingHom c.G M.A s)
  rw [m, ← mul_assoc, h5, mul_assoc, mul_assoc, ← matrix_exp_add_of_commute_of_norm_le ex hp (chartRing_norm_one_le_one M) (x := (x s : ℚ_[p]) • η) h4 (sm _ (M.iso s v)) (((Commute.refl η).smul_left _).smul_right _), q,
    matrix_exp_add_of_commute_of_norm_le ex hp (chartRing_norm_one_le_one M) (sm v rfl) b ((((Commute.refl η).smul_left _).smul_right _).smul_right _)]
end
end ProPGrothendieck.PadicSimpsonCocycles
