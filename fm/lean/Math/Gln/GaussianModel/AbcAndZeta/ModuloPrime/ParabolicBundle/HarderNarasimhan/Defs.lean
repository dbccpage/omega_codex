import Gln.ForMathlib.CatZeroCone.ConeEstimates
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.ParabolicDegree

open Filter Topology RankModule CatZeroCone EuclideanCone EuclideanCone.Ultralimit MetricLatticeHom
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

open WeightCone LimitBundleFiltration

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def harderNarasimhanFiltration₂ (ν : ι ↪ OnePoint K) (z : ι → X) : LimitBundleFiltration X :=
  ofFamily _ fun k =>
    (scale X k)⁻¹ • ((exists_isIntegralApproximation ν z).choose k).harderNarasimhanFiltration

noncomputable def harderNarasimhanFibre (ν : ι ↪ OnePoint K) (z : ι → X) (s : OnePoint K) : X :=
  (harderNarasimhanFiltration₂ ν z).fibre s

variable (ν : ι ↪ OnePoint K) (z z' : ι → X) (s t : OnePoint K)

theorem isGradientOn_harderNarasimhanFiltration₂ :
    IsGradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z) (harderNarasimhanFiltration₂ ν z) :=
  have model := (exists_isIntegralApproximation ν z).choose_spec
  model.isGradientOn_parabolicDegree ⟨model.isBoundedAlong_harderNarasimhanFiltration, rfl⟩

theorem fibre_harderNarasimhanFiltration₂ : (harderNarasimhanFiltration₂ ν z).fibre s = harderNarasimhanFibre ν z s := rfl

namespace IsIntegralApproximation

variable {ν z} {D : ℕ → ParabolicStructure M ι} (h : IsIntegralApproximation ν z D)
include h

theorem represents_harderNarasimhanFiltration₂ :
    Represents (fun k => (scale X k)⁻¹ • (D k).harderNarasimhanFiltration) (harderNarasimhanFiltration₂ ν z) :=
  ⟨h.isBoundedAlong_harderNarasimhanFiltration,
    (isGradientOn_harderNarasimhanFiltration₂ ν z).unique
      (h.isGradientOn_parabolicDegree ⟨h.isBoundedAlong_harderNarasimhanFiltration, rfl⟩)⟩

theorem represents_limitFibre :
    Represents (fun k => (scale X k)⁻¹ • (D k).harderNarasimhanAt s)
    ((harderNarasimhanFiltration₂ ν z).limitFibre s) := by
  simpa only [RealFiltration.map_smul] using!
    represents_mapUltralimit (Subbundle.fibre s) h.represents_harderNarasimhanFiltration₂

end IsIntegralApproximation

theorem harderNarasimhanFibre_eq_of_map_eq_harderNarasimhanFibre_map {Y : Type*} [CatZeroCone Y]
    [WeightCone K M Y] (j : Y → X) (same : scale Y = scale X)
    (hj : ∀ y, toUltralimit y = toUltralimit (j y)) (y : ι → Y) {w : Y}
    (eq : j w = harderNarasimhanFibre ν (j <| y ·) s) : harderNarasimhanFibre ν y s = w := by
  obtain ⟨D, model⟩ := exists_isIntegralApproximation ν y
  have model' : IsIntegralApproximation ν (j <| y ·) D :=
    ⟨model.markedPoint_eq, fun v => by simpa only [same, hj] using model.represents v⟩
  have curve : harderNarasimhanFiltration₂ ν y = harderNarasimhanFiltration₂ ν (j <| y ·) :=
    model.represents_harderNarasimhanFiltration₂.unique model'.represents_harderNarasimhanFiltration₂ fun k => by rw [same]
  refine ((isConeEmbedding_toUltralimit Y).eq_nearest_of_dist_le ?_).symm
  rw [curve, hj, hj, eq]
  exact (isConeEmbedding_toUltralimit X).dist_apply_nearest_le ..

section Naturality

variable {ν} {N : RankModule K} {Y : Type*} [CatZeroCone Y] [WeightCone K N Y] (f : M.Hom N)
  {φ : RationalMap K} {ν' : κ ↪ OnePoint K} {j : κ → ι} {m : κ → ℕ}

local notation "f⁎" => mapUltralimit (ValuedModule.Reduction.toMetricLatticeHom f.toReduction Unit)

theorem limitFibre_harderNarasimhanFiltration₂_naturality (same : scale Y = scale X) (cover : φ.HasFibres ν' ν j m)
    {y : κ → Y} (eq : ∀ w, toUltralimit (y w) = (m w : ℝ≥0) • f⁎ (toUltralimit (z (j w)))) :
    (harderNarasimhanFiltration₂ ν' y).limitFibre s =
      (φ.degree : ℝ≥0) • f⁎ ((harderNarasimhanFiltration₂ ν z).limitFibre (φ s)) := by
  obtain ⟨D, model⟩ := exists_isIntegralApproximation ν z
  let D' k := (D k).comap f j m ν'
  have image {x : ℕ → _} {ξ : FiltrationUltralimit M}
      (hx : Represents (fun k => (scale X k)⁻¹ • x k) ξ) (c : ℝ≥0) :
      Represents (fun k => (scale Y k)⁻¹ • c • f.mapFiltration (x k)) (c • f⁎ ξ) := by
    simpa only [same, RealFiltration.map_smul, smul_comm c] using!
      (represents_mapUltralimit _ hx).smul c
  have model' : IsIntegralApproximation ν' y D' :=
    ⟨fun _ => rfl, fun w => by simpa only [eq] using! image (model.represents (j w)) _⟩
  have stage (k) : (D' k).harderNarasimhanAt s =
      (φ.degree : ℝ≥0) • f.mapFiltration ((D k).harderNarasimhanAt (φ s)) :=
    (D k).harderNarasimhanAt_comap f (by rwa [model.markedPoint_eq]) s
  exact (model'.represents_limitFibre s).unique (image (model.represents_limitFibre _) _)
    fun k => by rw [stage]

variable (ν) in
theorem limitFibre_harderNarasimhanFiltration₂_eq_map (same : scale Y = scale X) {y : ι → Y}
    (eq : ∀ v, toUltralimit (y v) = f⁎ (toUltralimit (z v))) :
    (harderNarasimhanFiltration₂ ν y).limitFibre s = f⁎ ((harderNarasimhanFiltration₂ ν z).limitFibre s) := by
  classical
  simpa [RationalMap.mobius] using limitFibre_harderNarasimhanFiltration₂_naturality z s f same
    (RationalMap.hasFibres_mobius 1 fun _ => one_smul ..) (by simpa)

theorem harderNarasimhanFibre_pullback (cover : φ.HasFibres ν' ν j m) :
    harderNarasimhanFibre ν' (fun w => (m w : ℝ≥0) • z (j w)) s =
    (φ.degree : ℝ≥0) • harderNarasimhanFibre ν z (φ s) := by
  let f := ValuedModule.Hom.id M.toValuedModule
  have identity (ξ : FiltrationUltralimit M) : mapUltralimit (f.toMetricLatticeHom Unit) ξ = ξ :=
    (represents_mapUltralimit _ ξ.represents_out).unique ξ.represents_out fun _ => rfl
  have embeds := isConeEmbedding_toUltralimit X
  have limit : (harderNarasimhanFiltration₂ ν' fun w => (m w : ℝ≥0) • z (j w)).limitFibre s =
      (φ.degree : ℝ≥0) • (harderNarasimhanFiltration₂ ν z).limitFibre (φ s) := by
    simpa only [identity] using limitFibre_harderNarasimhanFiltration₂_naturality z s f rfl cover
      (by simp [identity, embeds.map_smul])
  exact (congrArg _ limit).trans (embeds.nearest_smul ..)

end Naturality

theorem harderNarasimhanFibre_mobius [DecidableEq K] (γ : GL (Fin 2) K) {ν' : ι ↪ OnePoint K}
    (hν : ∀ v, γ • ν' v = ν v) : harderNarasimhanFibre ν' z s = harderNarasimhanFibre ν z (γ • s) := by
  simpa [RationalMap.mobius] using! harderNarasimhanFibre_pullback z s
    (RationalMap.hasFibres_mobius γ hν)

theorem dist_harderNarasimhanFiltration₂_le :
    dist (harderNarasimhanFiltration₂ ν z) (harderNarasimhanFiltration₂ ν z') ≤ ∑ v, dist (z v) (z' v) :=
  (isGradientOn_harderNarasimhanFiltration₂ ν z).dist_le_of_lipschitz_sub (isGradientOn_harderNarasimhanFiltration₂ ν z')
    (parabolicDegree_sub_sub_le ..) (by positivity)

theorem norm_harderNarasimhanFiltration₂_sq_le : letI h := harderNarasimhanFiltration₂ ν z
    ‖harderNarasimhanFiltration₂ ν z'‖ ^ 2 ≤ ‖h‖ ^ 2 + 2 * ∑ v,
    (localParabolicDegree (ν v) (z' v) h - localParabolicDegree (ν v) (z v) h) +
      (∑ v, dist (z' v) (z v)) ^ 2 := by
  set h := harderNarasimhanFiltration₂ ν z
  set h' := harderNarasimhanFiltration₂ ν z'
  set δ := ∑ v, dist (z' v) (z v)
  have change : parabolicDegree ν z' h - parabolicDegree ν z h =
      ∑ v, (localParabolicDegree (ν v) (z' v) h - localParabolicDegree (ν v) (z v) h) := by
        simp [parabolicDegree]
  have tested := calc ‖h'‖ ^ 2
    _ ≤ parabolicDegree ν z' h' := (isGradientOn_harderNarasimhanFiltration₂ ν z').norm_sq_le
    _ ≤ parabolicDegree ν z h' + (parabolicDegree ν z' h - parabolicDegree ν z h) +
        δ * dist h' h := by linarith [parabolicDegree_sub_sub_le ν z' z h' h]
    _ ≤ ⟪h, h'⟫ + (parabolicDegree ν z' h - parabolicDegree ν z h) + δ * dist h' h := by
        grw [(isGradientOn_harderNarasimhanFiltration₂ ν z).le_inner h' (isGradientOn_harderNarasimhanFiltration₂ ν z').mem]
  linarith [two_mul_le_add_sq δ (dist h' h), dist_sq_eq h' h, inner_comm h h']

theorem dist_harderNarasimhanFibre_le :
    dist (harderNarasimhanFibre ν z s) (harderNarasimhanFibre ν z' s) ≤ ∑ v, dist (z v) (z' v) :=
  (dist_fibre_le _ _ s).trans (dist_harderNarasimhanFiltration₂_le ν z z')

@[fun_prop] theorem continuous_harderNarasimhanFiltration₂ : Continuous fun z : ι → X => harderNarasimhanFiltration₂ ν z := by
  refine (LipschitzWith.of_dist_le_mul (K := Fintype.card ι) fun z z' => ?_).continuous
  grw [dist_harderNarasimhanFiltration₂_le, dist_le_pi_dist z z']
  simp

@[fun_prop] theorem continuous_harderNarasimhanFibre : Continuous fun z :
    ι → X => harderNarasimhanFibre ν z s :=
  (LipschitzWith.mk_one (dist_fibre_le · · s)).continuous.comp (continuous_harderNarasimhanFiltration₂ ν)

theorem parabolicDegree_le_inner_harderNarasimhanFiltration₂ {ξ : LimitBundleFiltration X}
    (hξ : ξ.HasFiniteDegree) :
    parabolicDegree ν z ξ ≤ ⟪ξ, harderNarasimhanFiltration₂ ν z⟫ :=
  ((isGradientOn_harderNarasimhanFiltration₂ ν z).le_inner ξ hξ).trans_eq (inner_comm ..)

theorem sum_inner_le_inner_harderNarasimhanFiltration₂ (u : X) :
    ∑ v, ⟪z v, u⟫ ≤ ⟪harderNarasimhanFiltration₂ ν z, const u⟫ := by
  rw [← parabolicDegree_const ν]
  exact (isGradientOn_harderNarasimhanFiltration₂ ν z).le_inner _ (hasFiniteDegree_const _)

theorem sum_inner_le_inner_harderNarasimhanFibre (u : X) :
    ∑ v, ⟪z v, u⟫ ≤ ⟪harderNarasimhanFibre ν z s, u⟫ :=
  (sum_inner_le_inner_harderNarasimhanFiltration₂ ν z u).trans (inner_const_le_inner_fibre _ s u)

variable {z} in
theorem harderNarasimhanFiltration₂_eq_of_norm_le {ξ : LimitBundleFiltration X} (hξ : ξ.HasFiniteDegree)
    (short : ‖harderNarasimhanFiltration₂ ν z‖ ≤ ‖ξ‖) (full : ‖ξ‖ ^ 2 ≤ parabolicDegree ν z ξ) :
    harderNarasimhanFiltration₂ ν z = ξ := by
  refine eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_
  grw [inner_comm, ← parabolicDegree_le_inner_harderNarasimhanFiltration₂ ν z hξ, ← full, short, two_mul]
  exact EuclideanCone.norm_nonneg _

theorem norm_sq_add_sum_inner_le (y : ι → X) :
    ‖harderNarasimhanFiltration₂ ν z‖ ^ 2 + ∑ v, ⟪const (y v), harderNarasimhanFiltration₂ ν z⟫ ≤
      ⟪harderNarasimhanFiltration₂ ν z, harderNarasimhanFiltration₂ ν fun v => z v ∔ y v⟫ := by
  have gradient := isGradientOn_harderNarasimhanFiltration₂ ν z
  grw [gradient.norm_sq_le, parabolicDegree_add_sum_inner_le,
    parabolicDegree_le_inner_harderNarasimhanFiltration₂ ν _ gradient.mem]

theorem harderNarasimhanFiltration₂_zero : harderNarasimhanFiltration₂ ν (fun _ => (0 : X)) = 0 := by
  have norm_sq_nonpos : ‖harderNarasimhanFiltration₂ ν fun _ => (0 : X)‖ ^ 2 ≤ 0 := by
    grw [(isGradientOn_harderNarasimhanFiltration₂ ν _).norm_sq_le]
    simp [parabolicDegree, localParabolicDegree_zero_left, degree_nonneg]
  simpa using norm_sq_nonpos

theorem norm_harderNarasimhanFiltration₂_le : ‖harderNarasimhanFiltration₂ ν z‖ ≤ ∑ v, ‖z v‖ := by
  simpa only [harderNarasimhanFiltration₂_zero, EuclideanCone.norm_def] using
    dist_harderNarasimhanFiltration₂_le ν z fun _ => 0

theorem harderNarasimhanFiltration₂_comp_of_eq_zero (e : κ ↪ ι) (zero : ∀ v ∉ Set.range e, z v = 0) :
    harderNarasimhanFiltration₂ (e.trans ν) (fun k => z (e k)) = harderNarasimhanFiltration₂ ν z := by
  have same : parabolicDegree (e.trans ν) (fun k => z (e k)) = parabolicDegree ν z :=
    funext fun ξ => congrArg (· - ξ.degree) <| Fintype.sum_of_injective e e.injective _ _
      (fun v off => by rw [zero v off, localParabolicDegree_zero_left]) fun _ => rfl
  refine (isGradientOn_harderNarasimhanFiltration₂ ν z).unique ?_
  rw [← same]
  exact isGradientOn_harderNarasimhanFiltration₂ ..

theorem harderNarasimhanFibre_comp_equiv {a : K} (ne : a ≠ 0) (b : K) (e : ι ≃ ι)
    (nodes : ∀ v, (ν v).map (a * · + b) = ν (e v)) (u : K) :
    harderNarasimhanFibre ν (z <| e ·) u = harderNarasimhanFibre ν z (a * u + b : K) := by
  classical
  let γ : GL (Fin 2) K := .mkOfDetNeZero !![a, b; 0, 1] (by simpa)
  have affine (s : OnePoint K) : γ • s = s.map (a * · + b) := by
    cases s <;> simp [γ, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite]
  rw [harderNarasimhanFibre_mobius (e.toEmbedding.trans ν) _ _ γ fun v => (affine _).trans (nodes v),
    affine, harderNarasimhanFibre, harderNarasimhanFibre,
    ← harderNarasimhanFiltration₂_comp_of_eq_zero ν z e.toEmbedding (by simp)]
  rfl

section Shift

variable {z} {n n' : X}

theorem harderNarasimhanFibre_coneAdd_smul_of_inner_le
    (tight : ⟪harderNarasimhanFibre ν z s, n⟫ ≤ ∑ v, ⟪z v, n⟫) (a : ι → ℝ≥0) :
    harderNarasimhanFibre ν (fun v => z v ∔ a v • n) s = harderNarasimhanFibre ν z s ∔ (∑ v, a v) • n :=
  eq_coneAdd_sum_smul rfl (dist_harderNarasimhanFibre_le ..) tight
    (sum_inner_le_inner_harderNarasimhanFibre ..)

theorem harderNarasimhanFiltration₂_coneAdd_smul_of_inner_le (tight : ⟪harderNarasimhanFiltration₂ ν z, const n⟫ ≤ ∑ v, ⟪z v, n⟫)
    (a : ι → ℝ≥0) :
    harderNarasimhanFiltration₂ ν (fun v => z v ∔ a v • n) = harderNarasimhanFiltration₂ ν z ∔ (∑ v, a v) • const n :=
  eq_coneAdd_sum_smul (norm_const n) (dist_harderNarasimhanFiltration₂_le ..) tight
    (sum_inner_le_inner_harderNarasimhanFiltration₂ ..)

theorem harderNarasimhanFibre_coneAdd_smul_of_splits (hn' : IsOpposite n n')
    (hz : ∀ v, Splits n n' (z v)) (a : ι → ℝ≥0) :
    harderNarasimhanFibre ν (fun v => z v ∔ a v • n) s = harderNarasimhanFibre ν z s ∔ (∑ v, a v) • n :=
  harderNarasimhanFibre_coneAdd_smul_of_inner_le ν s
    (hn'.inner_le_sum_inner_of_splits hz (sum_inner_le_inner_harderNarasimhanFibre ν z s n')) a

end Shift

theorem harderNarasimhanFiltration₂_smul_eq_const_sum_smul (a : ι → ℝ≥0) (x : X) :
    harderNarasimhanFiltration₂ ν (a · • x) = const ((∑ v, a v) • x) := by
  simpa [harderNarasimhanFiltration₂_zero, const_smul] using
    harderNarasimhanFiltration₂_coneAdd_smul_of_inner_le ν (z := fun _ => 0) (n := x)
      (by simp [harderNarasimhanFiltration₂_zero]) a

variable {z} in
theorem harderNarasimhanFiltration₂_eq_const_of_forall_ne_eq_zero (i : ι) (zero : ∀ v ≠ i, z v = 0) :
    harderNarasimhanFiltration₂ ν z = const (z i) := by
  classical
  have data : z = ((Pi.single i 1 : ι → ℝ≥0) · • z i) := funext fun v => by
    obtain rfl | ne := eq_or_ne v i <;> simp [*, EuclideanCone.zero_smul]
  rw [data, harderNarasimhanFiltration₂_smul_eq_const_sum_smul]
  simp

theorem dist_harderNarasimhanFibre_elim_le (ν : Option ι ↪ OnePoint K) (w : X) :
    dist (harderNarasimhanFibre ν (·.elim w z) s) w ≤ ∑ i, ‖z i‖ := by
  have alone : harderNarasimhanFibre ν (·.elim w 0) s = w := by
    simp [harderNarasimhanFibre, harderNarasimhanFiltration₂_eq_const_of_forall_ne_eq_zero ν none, Option.forall]
  simpa [alone, ← EuclideanCone.norm_def] using
    dist_harderNarasimhanFibre_le ν (·.elim w z) (·.elim w 0) s

theorem localParabolicDegree_sub_degree_le_inner_const {ξ : LimitBundleFiltration X}
    (hξ : ξ.HasFiniteDegree) (x : X) :
    localParabolicDegree s x ξ - ξ.degree ≤ ⟪ξ, const x⟫ := by
  simpa [parabolicDegree, harderNarasimhanFiltration₂_eq_const_of_forall_ne_eq_zero _ ()] using!
    parabolicDegree_le_inner_harderNarasimhanFiltration₂ (.punit s) (fun _ => x) hξ

theorem LimitBundleFiltration.DegreeLE.localParabolicDegree_le {ξ : LimitBundleFiltration X} {d : ℝ}
    (h : ξ.DegreeLE d) (s) (x : X) :
    localParabolicDegree s x ξ ≤ ⟪ξ, const x⟫ + d := by
  linarith [localParabolicDegree_sub_degree_le_inner_const s ⟨d, h⟩ x, h.degree_le]

theorem harderNarasimhanFiltration₂_smul_coneAdd_smul (p q : ι → ℝ≥0) (x y : X) :
    harderNarasimhanFiltration₂ ν (fun v => p v • x ∔ q v • y) = const ((∑ v, p v) • x ∔ (∑ v, q v) • y) := by
  have tight : ⟪harderNarasimhanFiltration₂ ν (p · • x), const y⟫ = ∑ v, ⟪p v • x, y⟫ := by
    simp [harderNarasimhanFiltration₂_smul_eq_const_sum_smul, inner_const_const, EuclideanCone.inner_smul_left,
      Finset.sum_mul]
  rw [harderNarasimhanFiltration₂_coneAdd_smul_of_inner_le ν tight.le, harderNarasimhanFiltration₂_smul_eq_const_sum_smul,
    const_coneAdd, const_smul y]

variable {z} in
theorem harderNarasimhanFiltration₂_eq_const_of_coneAdd_smul {a : ι → ℝ≥0} {m n : X}
    (added : harderNarasimhanFiltration₂ ν (fun v => z v ∔ a v • n) = const (m ∔ (∑ v, a v) • n))
    (sees : ‖m‖ ^ 2 ≤ ∑ v, ⟪z v, m⟫) : harderNarasimhanFiltration₂ ν z = const m := by
  set h := harderNarasimhanFiltration₂ ν z
  let η : LimitBundleFiltration X := const ((∑ v, a v) • n)
  have gain : ∑ v, ⟪const (a v • n), h⟫ = ⟪h, η⟫ := by
    simp [η, const_smul, EuclideanCone.inner_smul_left, inner_comm h, Finset.sum_mul]
  have sq_le := calc ‖h‖ ^ 2
    _ ≤ ⟪h, const m ∔ η⟫ - ⟪h, η⟫ := by
        grw [← const_coneAdd, ← added, ← norm_sq_add_sum_inner_le, gain, add_sub_cancel_right]
    _ ≤ ‖h‖ * ‖m‖ := by grw [inner_sub_inner_le, dist_coneAdd_self, norm_const]
  have short : ‖h‖ ≤ ‖m‖ := by nlinarith [EuclideanCone.norm_nonneg m]
  exact harderNarasimhanFiltration₂_eq_of_norm_le ν (hasFiniteDegree_const m) (by rwa [norm_const])
    (by rwa [norm_const, parabolicDegree_const])

variable {z} in
theorem harderNarasimhanFiltration₂_eq_const_smul {i : ι} {N : ℕ} (card : Fintype.card ι = N + 1) {y w : X}
    (marked : z i = (N : ℝ≥0) • y) (balanced : ∀ v ≠ i, z v ∔ y = w) :
    harderNarasimhanFiltration₂ ν z = const ((N : ℝ≥0) • w) := by
  classical
  let a (v) : ℝ≥0 := if v = i then 0 else 1
  have count : ∑ v, a v = N := by simp [a, Finset.sum_ite, Finset.filter_ne', card]
  have data (v) : z v ∔ a v • y = a v • w ∔ (Pi.single i N : ι → ℝ≥0) v • y := by
    obtain rfl | ne := eq_or_ne v i <;> simp [a, *, EuclideanCone.zero_smul]
  have added : harderNarasimhanFiltration₂ ν (fun v => z v ∔ a v • y) =
      const ((N : ℝ≥0) • w ∔ (∑ v, a v) • y) := by
    simp [data, harderNarasimhanFiltration₂_smul_coneAdd_smul, count]
  have split (v) : ⟪z v, w⟫ = a v * (‖w‖ ^ 2 - ⟪y, w⟫) + (Pi.single i N : ι → ℝ) v * ⟪y, w⟫ := by
    obtain rfl | ne := eq_or_ne v i
    · simp [a, marked, EuclideanCone.inner_smul_left]
    · simp [a, ne, ← balanced v ne, norm_coneAdd_sq_eq_inner_add_inner, inner_comm]
  refine harderNarasimhanFiltration₂_eq_const_of_coneAdd_smul ν added (le_of_eq ?_)
  simp [EuclideanCone.norm_smul, EuclideanCone.inner_smul_right, ← Finset.mul_sum, split,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, count]
  ring

theorem harderNarasimhanFiltration₂_fin_two (ν : Fin 2 ↪ OnePoint K) (z : Fin 2 → X) :
    harderNarasimhanFiltration₂ ν z = const (z 0 ∔ z 1) := by
  simpa using harderNarasimhanFiltration₂_eq_const_smul (z := z) (i := 1) (y := z 1) (w := z 0 ∔ z 1) ν rfl
    (by simp) (by simp)

theorem harderNarasimhanFibre_fin_two (ν : Fin 2 ↪ OnePoint K) (z : Fin 2 → X) :
    harderNarasimhanFibre ν z s = z 0 ∔ z 1 := by
  rw [harderNarasimhanFibre, harderNarasimhanFiltration₂_fin_two, fibre_const]

variable {s t} in
theorem add_localParabolicDegree_sub_degree_le (hst : s ≠ t) {ξ : LimitBundleFiltration X}
    (hξ : ξ.HasFiniteDegree) (x y : X) :
    localParabolicDegree s x ξ + localParabolicDegree t y ξ - ξ.degree ≤ ⟪ξ, const (x ∔ y)⟫ := by
  simpa [parabolicDegree, harderNarasimhanFiltration₂_fin_two, Function.Embedding.embFinTwo_apply_zero,
    Function.Embedding.embFinTwo_apply_one] using
    parabolicDegree_le_inner_harderNarasimhanFiltration₂ (Function.Embedding.embFinTwo hst) ![x, y] hξ

section Mean

open scoped BigOperators

variable [Nonempty ι] (x : ι → X) {t : ℝ≥0}

noncomputable def meanHNFiltration (ν : ι ↪ OnePoint K) (t : ℝ≥0) : LimitBundleFiltration X :=
  (Fintype.card ι * t)⁻¹ • harderNarasimhanFiltration₂ ν fun i => t • x i

variable (ne : t ≠ 0)
include ne

theorem inv_mul_sum_eq_expect (f : ι → ℝ) :
    ((Fintype.card ι * t)⁻¹ : ℝ≥0) * ∑ i, t * f i = 𝔼 i, f i := by
  simp [← Finset.mul_sum, Fintype.expect_eq_sum_div_card, field]

theorem dist_meanHNFiltration_const_le (ν : ι ↪ OnePoint K) (o : X) :
    dist (meanHNFiltration x ν t) (const o) ≤ 𝔼 i, dist (x i) o := by
  have constant : meanHNFiltration (fun _ => o) ν t = const o := by
    simp [meanHNFiltration, harderNarasimhanFiltration₂_smul_eq_const_sum_smul, ← const_smul,
      smul_smul, ne, -mul_inv_rev]
  grw [← constant, meanHNFiltration, meanHNFiltration, dist_smul_smul, dist_harderNarasimhanFiltration₂_le]
  simp only [dist_smul_smul, inv_mul_sum_eq_expect ne, le_rfl]

variable {x} in
theorem norm_meanHNFiltration_le (ν : ι ↪ OnePoint K) {r : ℝ} (le : ∀ i, ‖x i‖ ≤ r) :
    ‖meanHNFiltration x ν t‖ ≤ r := by
  simpa only [LimitBundleFiltration.const_zero, EuclideanCone.norm_def] using
    (dist_meanHNFiltration_const_le x ne ν 0).trans
      (Finset.expect_le Finset.univ_nonempty fun i _ => le i)

theorem expect_inner_le_inner_meanHNFiltration (ν : ι ↪ OnePoint K) (o : X) :
    𝔼 i, ⟪x i, o⟫ ≤ ⟪meanHNFiltration x ν t, const o⟫ := by
  grw [meanHNFiltration, EuclideanCone.inner_smul_left, ← sum_inner_le_inner_harderNarasimhanFiltration₂]
  simp only [EuclideanCone.inner_smul_left, inv_mul_sum_eq_expect ne, le_rfl]

end Mean

section Filtrations

open RealFiltration

variable [WeightCone K M M.Filtration] (z : ι → M.Filtration)

theorem mean_harderNarasimhanFibre : (harderNarasimhanFibre ν z s).mean = ∑ v, (z v).mean := by
  have mul_le (c : ℝ) : c * ∑ v, (z v).mean ≤ c * (harderNarasimhanFibre ν z s).mean := by
    simpa only [inner_const_right, Finset.mul_sum] using
      sum_inner_le_inner_harderNarasimhanFibre ν z s (RealFiltration.const c)
  linarith [mul_le 1, mul_le (-1)]

variable {z} in
theorem harderNarasimhanFibre_translate (c : ι → ℝ) :
    harderNarasimhanFibre ν (fun v => (z v).translate (c v)) s = (harderNarasimhanFibre ν z s).translate
    (∑ v, c v) := by
  have shift (z : ι → M.Filtration) (ε : ℝ) (a : ι → ℝ≥0) :
      harderNarasimhanFibre ν (fun v => (z v).translate (a v * ε))
        s = (harderNarasimhanFibre ν z s).translate (∑ v, a v * ε) := by
    simpa [RealFiltration.smul_const, coneAdd_const, Finset.sum_mul] using
      harderNarasimhanFibre_coneAdd_smul_of_inner_le ν s (z := z) (n := .const ε)
        (by simp [inner_const_right, mean_harderNarasimhanFibre, Finset.mul_sum]) a
  have split (v) : c v = (c v).toNNReal * 1 + (-c v).toNNReal * -1 := by simp [← sub_eq_add_neg]
  rw [funext split]
  simp only [Finset.sum_add_distrib, ← RealFiltration.translate_translate, shift]

end Filtrations

end ParabolicBundle
