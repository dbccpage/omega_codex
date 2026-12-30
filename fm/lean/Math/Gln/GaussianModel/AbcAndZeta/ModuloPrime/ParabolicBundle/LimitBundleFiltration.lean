import Gln.ForMathlib.CatZeroCone.Embedding
import Gln.ForMathlib.ValuedLattice.RealFiltration.LimitMap
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.BundleFiltration

open Filter Topology RankModule CatZeroCone EuclideanCone EuclideanCone.Ultralimit MetricLatticeHom
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle

variable {K : Type} [Field K] {M : RankModule K}

variable (M) in
abbrev FiltrationUltralimit : Type 1 := Ultralimit (hyperfilter ℕ) fun _ => M.Filtration

class WeightCone (K : outParam Type) [Field K] (M : outParam (RankModule K)) (X : Type*)
    [CatZeroCone X] where
  scale (X) : ℕ → ℝ≥0
  scale_pos (X) (k : ℕ) : 0 < scale k
  tendsto_scale (X) : Tendsto (scale · : ℕ → ℝ) (hyperfilter ℕ) atTop
  toUltralimit : X → FiltrationUltralimit M
  isConeEmbedding_toUltralimit (X) : IsConeEmbedding toUltralimit

abbrev LimitBundleFiltration [Infinite K] (X : Type*) [CatZeroCone X]
    [WeightCone K M X] : Type 1 :=
  Ultralimit (hyperfilter ℕ) fun _ => BundleFiltration M

variable {X : Type*} [CatZeroCone X] [WeightCone K M X]

namespace WeightCone

abbrev comap {Y : Type*} [CatZeroCone Y] {j : Y → X} (hj : IsConeEmbedding j) :
    WeightCone K M Y :=
  ⟨scale X, scale_pos X, tendsto_scale X, toUltralimit ∘ j,
    (isConeEmbedding_toUltralimit X).comp hj⟩

variable (z : X)

theorem exists_hasIntegerJumps : ∃ (x : ℕ → M.Filtration) (R : ℕ → ℕ),
    Represents x (toUltralimit z) ∧ ∀ k, (scale X k • x k).HasIntegerJumps (R k) := by
  obtain ⟨y, hy⟩ := exists_represents (toUltralimit z)
  choose w R integer _ near using fun k => (scale X k • y k).exists_hasIntegerJumps_and_stepsIn
    (K := ⊤) dense_univ trivial trivial
  exact ⟨_, R, hy.inv_smul_of_dist_smul_le (tendsto_scale X) (.of_forall near), fun k => by
    simpa [(scale_pos X k).ne'] using integer k⟩

end WeightCone

open WeightCone

variable [Infinite K]

namespace LimitBundleFiltration

variable (ξ η : LimitBundleFiltration X) (s : OnePoint K) (z z' : X) (φ : RationalMap K)

def const : LimitBundleFiltration X := mapUltralimit (Subbundle.const M) (toUltralimit z)

def pullback : LimitBundleFiltration X := mapUltralimit (Subbundle.pullback φ) ξ

def limitFibre : FiltrationUltralimit M := mapUltralimit (Subbundle.fibre s) ξ

theorem exists_hasFiniteDegreeSteps (ξ : LimitBundleFiltration X) :
    ∃ ζ : ℕ → BundleFiltration M, Represents ζ ξ ∧ ∀ k, (ζ k).HasFiniteDegreeSteps :=
  BundleFiltration.HasFiniteDegreeSteps.dense.exists_represents ξ

theorem limitFibre_const : (const z).limitFibre s = toUltralimit z :=
  (represents_mapUltralimit _ (represents_mapUltralimit _ (represents_out _))).unique
    (represents_out _) fun _ => RealFiltration.ext fun _ => Subbundle.fibre_const _

variable (X) in
theorem isConeEmbedding_const : IsConeEmbedding (const : X → LimitBundleFiltration X) where
  map_inner z z' := by
    rw [← (isConeEmbedding_toUltralimit X).map_inner z]
    refine ge_antisymm (inner_le_inner_mapUltralimit ..) ?_
    rw [← limitFibre_const .infty, ← limitFibre_const .infty]
    exact inner_le_inner_mapUltralimit ..

theorem const_smul (c : ℝ≥0) : const (c • z) = c • const z := (isConeEmbedding_const X).map_smul ..

theorem const_zero : const (0 : X) = 0 := (isConeEmbedding_const X).map_zero

theorem inner_const_const : ⟪const z, const z'⟫ = ⟪z, z'⟫ := (isConeEmbedding_const X).map_inner ..

theorem norm_const : ‖const z‖ = ‖z‖ := (isConeEmbedding_const X).norm_map z

theorem const_coneAdd : const (z ∔ z') = const z ∔ const z' :=
  (isConeEmbedding_const X).map_coneAdd ..

theorem norm_pullback : ‖ξ.pullback φ‖ = ‖ξ‖ := norm_mapUltralimit ..

theorem limitFibre_pullback : (ξ.pullback φ).limitFibre s = ξ.limitFibre (φ s) :=
  (represents_mapUltralimit _ (represents_mapUltralimit _ ξ.represents_out)).unique
    (represents_mapUltralimit _ ξ.represents_out) fun _ => RealFiltration.ext fun _ =>
      Subbundle.fibre_pullback _

theorem inner_const_le_pullback : ⟪const z, ξ⟫ ≤ ⟪const z, ξ.pullback φ⟫ := by
  have constant := represents_mapUltralimit (Subbundle.const M) (toUltralimit z).represents_out
  have fixed : (const z).pullback φ = const z :=
    (represents_mapUltralimit _ constant).unique constant fun _ => RealFiltration.ext fun _ =>
      Subbundle.pullback_const φ
  exact (inner_le_inner_mapUltralimit ..).trans_eq congr(⟪$fixed, _⟫)

def fibre : X := (isConeEmbedding_toUltralimit X).nearest (ξ.limitFibre s)

variable {ξ s z} in
theorem fibre_eq_of_limitFibre_eq (h : ξ.limitFibre s = toUltralimit z) : ξ.fibre s = z := by
  rw [fibre, h, IsConeEmbedding.nearest_apply]

@[simp] theorem fibre_const : (const z).fibre s = z :=
  fibre_eq_of_limitFibre_eq (limitFibre_const s z)

theorem fibre_pullback : (ξ.pullback φ).fibre s = ξ.fibre (φ s) := by
  rw [fibre, limitFibre_pullback, fibre]

theorem dist_fibre_le : dist (ξ.fibre s) (η.fibre s) ≤ dist ξ η :=
  ((isConeEmbedding_toUltralimit X).dist_nearest_le ..).trans (dist_mapUltralimit_le ..)

theorem norm_fibre_le : ‖ξ.fibre s‖ ≤ ‖ξ‖ :=
  ((isConeEmbedding_toUltralimit X).norm_nearest_le _).trans_eq (norm_mapUltralimit ..)

theorem fibre_smul (c : ℝ≥0) : fibre (c • ξ) s = c • ξ.fibre s := by
  simp only [fibre, limitFibre, mapUltralimit_smul, IsConeEmbedding.nearest_smul]

theorem inner_limitFibre_le : ⟪ξ.limitFibre s, toUltralimit z⟫ ≤ ⟪ξ.fibre s, z⟫ :=
  (isConeEmbedding_toUltralimit X).inner_le_inner_nearest ..

variable {η s z} in
theorem inner_le_inner_fibre (h : η.limitFibre s = toUltralimit z) : ⟪ξ, η⟫ ≤ ⟪ξ.fibre s, z⟫ := by
  grw [← inner_limitFibre_le, ← h]
  exact inner_le_inner_mapUltralimit ..

theorem inner_const_le_inner_fibre : ⟪ξ, const z⟫ ≤ ⟪ξ.fibre s, z⟫ :=
  ξ.inner_le_inner_fibre (limitFibre_const s z)

end LimitBundleFiltration

end ParabolicBundle
