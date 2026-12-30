import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.Determinant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]
theorem p4_p0 : Tendsto (fun k : ℕ => (p : ℂ_[p]) ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
  rw [← map_natCast (zC p), e1_iso.norm_map_of_map_zero (map_zero _), PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
theorem prime_pow_ne_zero_padicComplex (k : ℕ) : (p : ℂ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
section
variable (hp : p ≠ 2) {E : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] (o : ‖(1 : E)‖ ≤ 1)
include hp o
theorem norm_nsmul_le_and_exp_nsmul {y : E} (h : ‖y‖ ≤ (p : ℝ)⁻¹) (n : ℕ) : ‖n • y‖ ≤ (p : ℝ)⁻¹ ∧ exp (n • y) = exp y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih.2]
    exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih.1 h), ((ex_holds₂ p E hp o).1 _ _ ih.1 h).2.2 ((Commute.refl y).smul_left n)⟩
theorem p4_log [Module ℂ_[p] E] {M L : E} (h : ‖M - 1‖ ≤ (p : ℝ)⁻¹) (t : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (M ^ p ^ k - 1)) atTop (𝓝 L)) : ‖L‖ ≤ (p : ℝ)⁻¹ ∧ exp L = M := by
  obtain ⟨y, a, rfl⟩ := (ex_holds₂ p E hp o).2 M h
  have := (hasFDerivAt_exp_zero_of_radius_pos (𝕂 := ℚ_[p]) (𝔸 := E) (by simpa using ex_ball (E := E) (x := 0) hp (by simp))).lim y (c := fun k : ℕ => ((p ^ k : ℕ) : ℚ_[p])⁻¹) (l := atTop) (by
    simp only [Nat.cast_pow, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  simp only [inv_inv, zero_add, Nat.cast_smul_eq_nsmul, (norm_nsmul_le_and_exp_nsmul hp o a _).2, exp_zero, inv_natCast_smul_eq ℚ_[p] ℂ_[p]] at this
  simp only [Nat.cast_pow] at this
  rw [tendsto_nhds_unique t this]
  exact ⟨a, rfl⟩
theorem p4_cm {M b : E} (h : ‖M - 1‖ ≤ (p : ℝ)⁻¹) {n : ℕ} (n0 : n ≠ 0) (c : Commute b (M ^ n)) : Commute b M := by
  obtain ⟨y, a, rfl⟩ := (ex_holds₂ p E hp o).2 M h
  rw [← (norm_nsmul_le_and_exp_nsmul hp o a n).2] at c
  have := (exp_comm ex_holds₂ hp o (norm_nsmul_le_and_exp_nsmul hp o a n).1 c).smul_right (n : ℚ_[p])⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀ (Nat.cast_ne_zero.2 n0)] at this
  exact this.exp_right
end
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M L : Matrix ι ι ℂ_[p]}
variable (M L) in
def P4L : Prop := Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (M ^ p ^ k - 1)) atTop (𝓝 L)
variable (M) in
def P4S : Prop := ∀ i j, ‖(M - 1) i j‖ ≤ (p : ℝ)⁻¹
theorem p4_S : ∀ᶠ M in 𝓝 (1 : Matrix ι ι ℂ_[p]), P4S M ∧ ‖M.det - 1‖ ≤ (p : ℝ)⁻¹ := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  refine (eventually_all.2 fun i => eventually_all.2 fun j => ContinuousAt.eventually_lt (f := fun M : Matrix ι ι ℂ_[p] => ‖(M - 1) i j‖) (g := fun _ => (p : ℝ)⁻¹)
    (by fun_prop) continuousAt_const (by simpa using p0) |>.mono fun _ => le_of_lt).and
    ((ContinuousAt.eventually_lt (f := fun M : Matrix ι ι ℂ_[p] => ‖M.det - 1‖) (g := fun _ => (p : ℝ)⁻¹) (by fun_prop) continuousAt_const (by simpa using p0)).mono fun _ => le_of_lt)
theorem p4_keep (hp : p ≠ 2) (h : P4S M) (t : P4L M L) (W : Submodule ℂ_[p] (ι → ℂ_[p])) (k : ∀ v ∈ W, v ᵥ* L ∈ W) : ∀ v ∈ W, v ᵥ* M ∈ W := fun v hv => by
  have o := Mx.one_le (n := ι) (A := ℂ_[p]) (by simp)
  obtain ⟨a, e⟩ := p4_log (E := Mx ι ℂ_[p]) hp o ((Mx.le_iff _ (by positivity)).2 h) t
  have s := ((ex_holds₂ p _ hp o).1 _ _ a a).1
  rw [e] at s
  have s' : HasSum (fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • L ^ n) M := s
  have := s'.map (Matrix.vecMulBilin ℂ_[p] ℂ_[p] v) (continuous_const.matrix_vecMul continuous_id)
  refine W.closed_of_finiteDimensional.mem_of_tendsto this (.of_forall fun T => W.sum_mem fun n hn => ?_)
  clear hn
  simp only [Function.comp, inv_natCast_smul_eq ℚ_[p] ℂ_[p], map_smul]
  refine W.smul_mem _ ?_
  change v ᵥ* L ^ n ∈ W
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul]; exact k _ ih
theorem p4_cm' (hp : p ≠ 2) (h : P4S M) {n : ℕ} (n0 : n ≠ 0) (c : Commute L (M ^ n)) : Commute L M :=
  p4_cm (E := Mx ι ℂ_[p]) hp (Mx.one_le (by simp)) ((Mx.le_iff _ (by positivity)).2 h) n0 c
theorem p4_det (hp : p ≠ 2) (h : ‖M.det - 1‖ ≤ (p : ℝ)⁻¹) (t : P4L M L) : ‖L.trace‖ ≤ (p : ℝ)⁻¹ ∧ exp L.trace = M.det := by
  obtain ⟨g, hg⟩ : ∃ g : C(ℂ_[p] × Matrix ι ι ℂ_[p], ℂ_[p]), ∀ r B, (1 + r • B).det = 1 + B.trace * r + g (r, B) * r ^ 2 := by
    let U : Matrix ι ι C(ℂ_[p] × Matrix ι ι ℂ_[p], ℂ_[p]) := .of fun i j => ⟨fun z => z.2 i j, by fun_prop⟩
    obtain ⟨g, hg⟩ : ∃ g, (1 + (ContinuousMap.fst : C(ℂ_[p] × Matrix ι ι ℂ_[p], ℂ_[p])) • U).det = 1 + U.trace * ContinuousMap.fst + g * ContinuousMap.fst ^ 2 := ⟨_, Matrix.det_one_add_smul ContinuousMap.fst U⟩
    refine ⟨g, fun r B => ?_⟩
    have := congrArg (ContinuousMap.evalAlgHom ℂ_[p] ℂ_[p] (r, B)) hg
    rw [AlgHom.map_det, map_add, map_add, map_add, map_one, map_one, map_mul, map_mul, map_pow, Matrix.trace, map_sum] at this
    exact this
  refine p4_log hp (by simp) h ?_
  have := ((continuous_id.matrix_trace.tendsto L).comp t).add ((((g.continuous.tendsto _).comp (p4_p0.prodMk_nhds t))).mul p4_p0)
  rw [mul_zero, add_zero] at this
  refine this.congr fun k => ?_
  have e := hg ((p : ℂ_[p]) ^ k) (((p : ℂ_[p]) ^ k)⁻¹ • (M ^ p ^ k - 1))
  rw [smul_inv_smul₀ (prime_pow_ne_zero_padicComplex k), add_sub_cancel, Matrix.det_pow] at e
  have := prime_pow_ne_zero_padicComplex (p := p) k
  simp only [Function.comp, id, e, smul_eq_mul]
  field_simp
  ring
theorem p4_ad {K E I : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] (γ : I → I) (X : I → E) (l : I → K) (A : Module.End K E) {q : ℕ} (q0 : (q : K) ≠ 0)
    (a : ∀ i, X (γ i) = A (X i)) (b : ∀ i, l (γ^[q] i) = l i) (c : ∀ v, (A ^ q) v = v → A v = v)
    (d : ∀ θ, Finsupp.linearCombination K X θ = 0 → Finsupp.linearCombination K l θ = 0) (i : I) : l (γ i) = l i := by
  obtain ⟨φ, hφ⟩ : Finsupp.linearCombination K l ∈ LinearMap.range (Finsupp.linearCombination K X).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]; exact d
  have f : ∀ i, φ (X i) = l i := fun i => by simpa using LinearMap.congr_fun hφ (.single i 1)
  have ap : ∀ n i, (A ^ n) (X i) = X (γ^[n] i) := fun n i => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply', a]
  let G := Submodule.span K (Set.range X)
  let S : Module.End K E := ∑ n ∈ Finset.range q, A ^ n
  have e : (A - 1) * S = A ^ q - 1 := mul_geom_sum A q
  have st : ∀ v ∈ G, S v ∈ G := (Submodule.span_le (p := G.comap S)).2 (by
    rintro _ ⟨i, rfl⟩
    change S _ ∈ G
    rw [LinearMap.sum_apply]
    exact G.sum_mem fun n _ => Submodule.subset_span ⟨_, (ap n i).symm⟩)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := S.restrict st)).1 ((injective_iff_map_eq_zero _).2 fun v z => by
    have z : S v = 0 := congrArg Subtype.val z
    have := c v (by simpa [z, sub_eq_zero] using (LinearMap.congr_fun e v).symm)
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun n _ => (Module.End.pow_apply A n _).trans (Function.iterate_fixed this n)] at z
    simpa [← Nat.cast_smul_eq_nsmul K, q0] using z) ⟨X i, Submodule.subset_span ⟨i, rfl⟩⟩
  have k : G ≤ LinearMap.ker (φ ∘ₗ (A ^ q - 1)) := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [ap, f, b])
  have := k v.2
  rw [← e, LinearMap.mem_ker, LinearMap.comp_apply, Module.End.mul_apply, show S v = X i from congrArg Subtype.val hv] at this
  simpa [← a, f, sub_eq_zero] using this
end ProPGrothendieck.HyperbolicCurves
