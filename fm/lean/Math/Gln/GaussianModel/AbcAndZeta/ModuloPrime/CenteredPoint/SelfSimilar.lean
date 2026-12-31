import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.Rotation
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.FullContact
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Plane.Superadditivity
import Gln.ForMathlib.Analysis.RealVariable.Superadditive

open Filter Topology Function Discrete Discrete.PartitionProfile CatZeroCone EuclideanCone
  ParabolicBundle ValuedModule GaussianModel OnePoint
open scoped NNReal RealInnerProductSpace

namespace ModP

section Generated

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {F : PartitionProfile → X} {x : ℝ≥0 → X}

variable (F) in
inductive IsGeneratedPath : (ℝ≥0 → X) → Prop
  | ray i : IsGeneratedPath (· • F i)
  | smul (b : ℝ≥0) {x} : IsGeneratedPath x → IsGeneratedPath (b • x)
  | fibre {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K} {s} {z : ι → ℝ≥0 → X} :
    s ∉ Set.range ν → (∀ v, IsGeneratedPath (z v)) →
      IsGeneratedPath fun c => harderNarasimhanFibre ν (z · c) s

variable (F) in
def centeredPoints : Set X := closure ((· 1) '' {x | IsGeneratedPath F x})

theorem IsGeneratedPath.mem_centeredPoints (hx : IsGeneratedPath F x) : x 1 ∈ centeredPoints F :=
  subset_closure ⟨x, hx, rfl⟩

theorem harderNarasimhanFibre_mem_centeredPoints_of_notMem {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K}
    {s} (off : s ∉ Set.range ν) {z : ι → X} (pure : ∀ v, z v ∈ centeredPoints F) :
    harderNarasimhanFibre ν z s ∈ centeredPoints F := by
  refine map_mem_closure (x := z) (continuous_harderNarasimhanFibre ν s)
    ((mem_closure_pi (I := .univ)).2 fun v _ => pure v) fun w mem => ?_
  choose x hx eq using Set.mem_univ_pi.1 mem
  exact ⟨_, IsGeneratedPath.fibre off hx, by simp only [eq]⟩

theorem isSubcone_centeredPoints : IsSubcone (centeredPoints F) where
  zero_mem := by
    simpa [EuclideanCone.zero_smul] using ((IsGeneratedPath.ray 0).smul 0).mem_centeredPoints
  smul_mem c u hu := map_mem_closure (continuous_const_smul c) hu <|
    Set.forall_mem_image.2 fun _ hx => ⟨_, hx.smul c, rfl⟩
  coneAdd_mem u hu u' hu' := by
    let ν : Fin 2 ↪ OnePoint K := ⟨![(0 : K), ∞], by simp⟩
    have off : ↑(1 : K) ∉ Set.range ν := by simp [ν]
    simpa [harderNarasimhanFibre_fin_two] using
      harderNarasimhanFibre_mem_centeredPoints_of_notMem off (z := ![u, u']) (by simp [hu, hu'])

theorem centeredPoints_subset_closure {J : Type*} {l : Filter J} {n n' : J → X}
    (opposite : ∀ j, IsOpposite (n j) (n' j)) (rays : ∀ i, ∀ᶠ j in l, Splits (n j) (n' j) (F i)) :
    centeredPoints F ⊆ closure {t | ∀ᶠ j in l, Splits (n j) (n' j) t} := by
  refine closure_mono (Set.forall_mem_image.2 fun x hx => ?_)
  induction hx with
  | ray i => simpa using rays i
  | smul c _ ih => exact ih.mono fun _ => (·.smul c)
  | fibre _ _ ih =>
    filter_upwards [eventually_all.2 ih] with j splits
    refine ((opposite j).inner_add_inner_nonpos _).antisymm ?_
    grw [← sum_inner_le_inner_harderNarasimhanFibre, ← sum_inner_le_inner_harderNarasimhanFibre,
      ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun v _ => (splits v).ge

variable [MulAction LocalPerm X] [MulAction Symmetry X] {a : Fin 2} {u : X}

variable (F) in
structure IsSymmetryAction : Prop where
  ofLocalPerm g (u : X) : Symmetry.ofLocalPerm g • u = g • u
  ray (g : Symmetry) i : g • F i = F (g • i)
  fibre (g : Symmetry) {ι} [Fintype ι] (ν : ι ↪ _) (z : ι → X) s :
    g • harderNarasimhanFibre ν z s = harderNarasimhanFibre ν (g • z ·) s

variable [SMulCommClass Symmetry ℝ≥0 X] (acts : IsSymmetryAction F)
include acts

theorem IsGeneratedPath.map (hx : IsGeneratedPath F x) (g : Symmetry) (b : ℝ≥0) :
    IsGeneratedPath F fun c => g • x (c * b) := by
  induction hx with
  | ray i => simpa only [smul_comm g, acts.ray, mul_comm _ b, mul_smul] using! (ray _).smul b
  | smul a _ ih => simpa only [Pi.smul_apply, smul_comm g] using! ih.smul a
  | fibre off _ ih => simpa only [acts.fibre] using fibre off ih

variable (a) in
theorem IsGeneratedPath.eventually_smul_eq (hx : IsGeneratedPath F x) :
    ∀ᶠ g in copyFilter a, g • x 1 = Symmetry.copy a • x 1 := by
  simp only [← acts.ofLocalPerm]
  induction hx with
  | ray i =>
    simpa only [one_smul, acts.ray] using! (i.eventually_smul_eq_copy a).mono fun _ => congrArg F
  | smul b _ ih => exact ih.mono fun g eq => by simp only [Pi.smul_apply, smul_comm _ b, eq]
  | fibre _ _ ih => exact (eventually_all.2 ih).mono fun g eq => by simp only [acts.fibre, eq]

variable [IsIsometricSMul Symmetry X]

theorem IsSymmetryAction.map_mem (pure : u ∈ centeredPoints F) (g : Symmetry) :
    g • u ∈ centeredPoints F :=
  map_mem_closure (continuous_const_smul g) pure <|
    Set.forall_mem_image.2 fun _ hx => ⟨_, hx.map acts g 1, by simp⟩

theorem IsSymmetryAction.smul_eq_copy {α : Type} {Z : SampleSpace → α}
    (pure : u ∈ centeredPoints F) (hu : DependsOnVar u Z) (hZ : IsLocal Z) {g : LocalPerm}
    (hg : g • Z = Z ∘ restrictCopy a) : g • u = Symmetry.copy a • u := by
  refine dist_eq_zero.1 <| .trans (Set.EqOn.closure (f := fun w => dist (g • u) (_ • w))
    (g := dist u) ?_ (by fun_prop) (by fun_prop) pure) (dist_self u)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, eq, hk⟩ := ((hx.eventually_smul_eq a acts).and (hZ.eventually_smul_eq a)).exists
  simp only [← eq, hu.smul_eq_smul (hg.trans hk.symm), ← acts.ofLocalPerm, dist_smul]

end Generated

variable {K : Type} [Field K] {G : GaussianModel K} {p : ℕ} [Fact p.Prime] [IsPrimeFieldClosure K p]
  {x y : ℝ≥0 → G.M.Filtration}

theorem isSymmetryAction : IsSymmetryAction G.filtration :=
  ⟨fun _ _ => rfl, (G.filtration_smul · · |>.symm),
    fun _ _ _ _ _ _ => (harderNarasimhanFibre_mapFiltration ..).symm⟩

namespace IsGeneratedPath

variable (hx : IsGeneratedPath G.filtration x)
include hx

local notation "ι" => Symmetry.copy
local notation "ψ" => Symmetry.rotation

local notation "q" n:max => (p : ℝ≥0) ^ Nat.factorial n

theorem eventually_apply_pow_factorial_mul : ∀ᶠ n in atTop, ∀ c, x (q n * c) = q n • x c := by
  induction hx with
  | ray => simp [mul_smul]
  | smul b _ ih => exact ih.mono fun n eq c => by simp [eq, smul_comm b]
  | @fibre _ _ ν s z _ _ ih =>
    filter_upwards [eventually_all.2 ih, eventually_harderNarasimhanFibre_inv_smul ν s]
      with n data scaled c
    calc _ = q n • harderNarasimhanFibre ν ((q n)⁻¹ • z · (q n * c)) s := by
          rw [scaled, smul_inv_smul₀ (NeZero.ne _)]
      _ = _ := by simp [data, NeZero.ne p]

theorem norm_eq_of_le (le : ∀ a : Fin 2 → ℝ≥0, a 0 ^ 2 + a 1 ^ 2 = 1 → ∀ c,
      ‖x (a 0 * c)‖ ^ 2 + ‖x (a 1 * c)‖ ^ 2 ≤ ‖x c‖ ^ 2) (c : ℝ≥0) : ‖x c‖ = c * ‖x 1‖ := by
  let g (v) := ‖x (.sqrt v)‖ ^ 2
  have superadditive (s t) : g s + g t ≤ g (s + t) := by
    obtain ⟨a, unit, left, right⟩ := Real.exists_mul_sqrt_eq s t
    simpa only [left, right] using le a unit (.sqrt (s + t))
  obtain ⟨n, periodic, one_lt⟩ :=
    (hx.eventually_apply_pow_factorial_mul.and
      ((tendsto_pow_factorial (p := p)).eventually_gt_atTop 1)).exists
  have homogeneous (v) : g ((q n) ^ 2 * v) = ((q n) ^ 2 :) * g v := by
    simp [g, NNReal.sqrt_mul, periodic, EuclideanCone.norm_smul, mul_pow]
  rw [← sq_eq_sq₀ (norm_nonneg (x c)) (mul_nonneg c.coe_nonneg (norm_nonneg (x 1))), mul_pow]
  have linear : g (c ^ 2) = (c ^ 2 :) * g 1 := Real.eq_mul_of_superadditive (fun _ => sq_nonneg _)
    superadditive (one_lt_pow₀ one_lt two_ne_zero) (fun v => (homogeneous v).le) _
  simpa [g] using linear

theorem inner_nonneg (g : Symmetry) {u} (rays : ∀ i, 0 ≤ ⟪g • G.filtration i, u⟫) (c) :
    0 ≤ ⟪g • x c, u⟫ := by
  induction hx with
  | ray => simp only [← G.filtration_nnreal_smul, rays]
  | smul _ _ ih => grw [Pi.smul_apply, smul_comm, EuclideanCone.inner_smul_left, ← ih, mul_zero]
  | fibre _ _ ih =>
    grw [isSymmetryAction.fibre, ← sum_inner_le_inner_harderNarasimhanFibre]
    exact Finset.sum_nonneg fun v _ => ih v

theorem inner_copy_nonneg (hy : IsGeneratedPath G.filtration y) (c c') :
    0 ≤ ⟪ι 0 • x c, ι 1 • y c'⟫ := by
  refine hx.inner_nonneg _ (fun i => ?_) c
  rw [inner_comm]
  exact hy.inner_nonneg _ (fun j => by rw [inner_comm, inner_copy_filtration]) c'

theorem rotate_eq {a : Fin 2 → ℝ≥0} (unit : a 0 ^ 2 + a 1 ^ 2 = 1) (c) :
    ψ unit • x c = ι 0 • x (a 0 * c) ∔ ι 1 • x (a 1 * c) := by
  induction hx generalizing a c with
  | ray =>
    simp only [← G.filtration_nnreal_smul, mul_smul, rotation_smul_filtration unit,
      G.filtration_rotate]
  | smul b _ ih => simp only [Pi.smul_apply, smul_comm _ b, ih unit, smul_coneAdd]
  | @fibre κ _ ν s z off hz ih =>
  let y (c) := harderNarasimhanFibre ν (z · c) s
  have amalgam (a : Fin 2 → ℝ≥0) (unit : a 0 ^ 2 + a 1 ^ 2 = 1) (c) :
      letI B := ‖y (a 0 * c)‖ ^ 2 + ‖y (a 1 * c)‖ ^ 2
      B ≤ ‖y c‖ ^ 2 ∧ (‖y c‖ ^ 2 ≤ B → ψ unit • y c = ι 0 • y (a 0 * c) ∔ ι 1 • y (a 1 * c)) := by
    let w (j v) := ι j • z v (a j * c)
    have copied (j) : harderNarasimhanFibre ν (w j) s = ι j • y (a j * c) :=
      (isSymmetryAction.fibre ..).symm
    have rotated : harderNarasimhanFibre ν (fun v => w 0 v ∔ w 1 v) s = ψ unit • y c := by
      simp only [w, y, ← ih _ unit, isSymmetryAction.fibre]
    have acute : 0 ≤ ∑ v, ∑ v', ⟪w 0 v, w 1 v'⟫ := by
      grw [← (hz _).inner_copy_nonneg (hz _)]
      simp
    obtain ⟨le, additive⟩ := norm_harderNarasimhanFibre_sq_superadditive_of_notMem (w 0) (w 1) off
    simp only [copied, rotated, norm_group_smul] at le additive
    exact ⟨by linarith, fun tight => additive (min_le_of_left_le (by linarith))⟩
  have linear : ∀ c : ℝ≥0, ‖y c‖ = c * ‖y 1‖ :=
    (fibre off hz).norm_eq_of_le (amalgam · · · |>.1)
  have coe_unit : (a 0 : ℝ) ^ 2 + a 1 ^ 2 = 1 := mod_cast unit
  have tight : ‖y c‖ ^ 2 = ‖y (a 0 * c)‖ ^ 2 + ‖y (a 1 * c)‖ ^ 2 := by
    simp [linear (_ * c), linear c, mul_pow, ← add_mul, coe_unit]
  exact (amalgam a unit c).2 tight.le

theorem norm_eq : ∀ c : ℝ≥0, ‖x c‖ = c * ‖x 1‖ := by
  refine hx.norm_eq_of_le fun a unit c => ?_
  grw [← norm_group_smul (ψ unit) (x c), hx.rotate_eq unit, norm_coneAdd_sq,
    ← hx.inner_copy_nonneg hx]
  simp [norm_group_smul]

end IsGeneratedPath

variable (x) in
def IsCenteredPath : Prop := x ∈ closure {x | IsGeneratedPath G.filtration x}

namespace IsCenteredPath

theorem filtration (x : PartitionProfile) : IsCenteredPath (· • G.filtration x) :=
  subset_closure (.ray x)

variable (hx : IsCenteredPath x) (hy : IsCenteredPath y)
include hx

theorem nnreal_smul (b : ℝ≥0) : IsCenteredPath (b • x) :=
  map_mem_closure (continuous_const_smul b) hx fun _ => .smul b

theorem smul_comp (g : LocalPerm) (b : ℝ≥0) : IsCenteredPath fun c => g • x (c * b) :=
  map_mem_closure (f := fun x c => g • x (c * b)) (by fun_prop) hx
    fun _ => (·.map isSymmetryAction (.ofLocalPerm g) b)

omit hx in
theorem fibre {ι : Type} [Fintype ι] {z : ι → ℝ≥0 → G.M.Filtration} (hz : ∀ v, IsCenteredPath (z v))
    (ν : ι ↪ OnePoint K) (s : OnePoint K) :
    IsCenteredPath fun c => harderNarasimhanFibre ν (z · c) s := by
  let f (z : ι → ℝ≥0 → G.M.Filtration) (c) := harderNarasimhanFibre ν (z · c) s
  suffices ∀ z, (∀ v, IsGeneratedPath G.filtration (z v)) → IsCenteredPath (f z) from
    isClosed_closure.closure_subset <| map_mem_closure (f := f) (by fun_prop)
      (mem_closure_pi.2 fun v _ => hz v) (this · <| Set.mem_univ_pi.1 ·)
  intro z generated
  obtain ⟨t, ht⟩ : ∃ t : ℕ ↪ OnePoint K, ∀ i, t i ≠ s ∧ t i ∉ Set.range ν :=
    ((eventually_cofinite_ne s).and
      (Set.finite_range ν).eventually_cofinite_notMem).exists_embedding
  let y (c) := harderNarasimhanFibre ν (z · c)
  let η (n : ℕ) (c) :=
    meanHNFiltration (fun i : Fin (n ^ 2) => y c (t i)) (Fin.valEmbedding.trans t) (n : ℝ≥0)⁻¹
  have interpolated (n) : IsGeneratedPath G.filtration fun c => (η n c).fibre s := by
    simp only [η, meanHNFiltration, LimitBundleFiltration.fibre_smul]
    have weights (i) : IsGeneratedPath G.filtration (y · (t i)) :=
      .fibre (ht i).2 generated
    exact .smul _ (.fibre (by simp [ht]) fun _ => (weights _).smul _)
  have limit (c) : Tendsto (fun n => (η n c).fibre s) atTop (𝓝 (y c s)) :=
    have continuous := (LipschitzWith.mk_one (LimitBundleFiltration.dist_fibre_le · · s)).continuous
    (continuous.tendsto _).comp (tendsto_meanHNFiltration (z · c) (ht · |>.2))
  exact mem_closure_of_tendsto (tendsto_pi_nhds.2 limit) (.of_forall interpolated)

include hy

theorem coneAdd : IsCenteredPath fun c => x c ∔ y c := by
  simpa only [harderNarasimhanFibre_fin_two] using! fibre (z := ![x, y])
    (Fin.forall_fin_two.2 ⟨hx, hy⟩) (.embFinTwo (coe_ne_infty 0)) ∞

omit hy in
theorem norm_eq (c : ℝ≥0) : ‖x c‖ = c * ‖x 1‖ :=
  Set.EqOn.closure (f := fun x => dist (x c) 0) (g := fun x => c * dist (x 1) 0)
    (fun _ h => IsGeneratedPath.norm_eq h c) (by fun_prop) (by fun_prop) hx

theorem inner_eq (c : ℝ≥0) : ⟪x c, y c⟫ = c ^ 2 * ⟪x 1, y 1⟫ ∧
    dist (x c) (y c) = c * dist (x 1) (y 1) := by
  have sum : ‖x c ∔ y c‖ ^ 2 = c ^ 2 * ‖x 1 ∔ y 1‖ ^ 2 := by rw [(hx.coneAdd hy).norm_eq, mul_pow]
  rw [norm_coneAdd_sq, norm_coneAdd_sq, hx.norm_eq, hy.norm_eq] at sum
  rw [← sq_eq_sq₀ dist_nonneg
    (by positivity), mul_pow, dist_sq_eq, dist_sq_eq, hx.norm_eq, hy.norm_eq]
  constructor <;> linarith

theorem eq_of_apply_one_eq (h : x 1 = y 1) (c : ℝ≥0) : x c = y c := by
    simpa [h] using (hx.inner_eq hy c).2

end IsCenteredPath

theorem mem_centeredPoints_iff {u} :
    u ∈ centeredPoints G.filtration ↔ ∃ x, IsCenteredPath x ∧ x 1 = u := by
  refine ⟨fun pure => ?_, fun ⟨x, hx, eq⟩ => eq ▸ mem_closure_image (continuousAt_apply ..) hx⟩
  obtain ⟨_, values, lim⟩ := mem_closure_iff_seq_limit.1 pure
  choose x hx eq using values
  have cauchy (c) : CauchySeq (x · c) := by
    simpa [cauchySeq_iff_tendsto_dist_atTop_0, eq,
      (IsCenteredPath.inner_eq (subset_closure (hx _)) (subset_closure (hx _)) c).2] using
      (cauchySeq_iff_tendsto_dist_atTop_0.1 lim.cauchySeq).const_mul (c : ℝ)
  choose y hy using fun c => cauchySeq_tendsto_of_complete (cauchy c)
  exact ⟨y, mem_closure_of_tendsto (tendsto_pi_nhds.2 hy) (.of_forall hx),
    tendsto_nhds_unique (hy 1) (funext eq ▸ lim)⟩

end ModP
