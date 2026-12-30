import Gln.ForMathlib.CatZeroCone.Gradient
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.LocalParabolicDegree
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.Degree
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.RiemannRoch

open Filter Topology RankModule CatZeroCone EuclideanCone EuclideanCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle

open WeightCone LimitBundleFiltration

variable {K : Type} [Field K] {M : RankModule K} {X : Type*} [CatZeroCone X] [WeightCone K M X]
    {ι : Type}

local notation "q" => scale X

structure IsIntegralApproximation (ν : ι ↪ OnePoint K) (z : ι → X)
    (D : ℕ → ParabolicStructure M ι) : Prop where
  markedPoint_eq : ∀ k, (D k).markedPoint = ν
  represents : ∀ v, Represents (fun k => (q k)⁻¹ • (D k).weightedFlag v) (toUltralimit (z v))

theorem exists_isIntegralApproximation (ν : ι ↪ OnePoint K) (z : ι → X) :
    ∃ D, IsIntegralApproximation ν z D := by
  choose x R limit jumps using fun v => exists_hasIntegerJumps (z v)
  exact ⟨fun k => ⟨ν, _, _, (jumps · k)⟩, fun _ => rfl, by simpa [(scale_pos X _).ne']⟩

variable [Infinite K] [Fintype ι]

def parabolicDegree (ν : ι ↪ OnePoint K) (z : ι → X)
    (ξ : LimitBundleFiltration X) : ℝ :=
  ∑ v, localParabolicDegree (ν v) (z v) ξ - ξ.degree

variable (ν : ι ↪ OnePoint K) (z z' : ι → X) {ξ η : LimitBundleFiltration X}

theorem parabolicDegree_const (y : X) :
    parabolicDegree ν z (.const y) = ∑ v, ⟪z v, y⟫ := by
  simp [parabolicDegree, localParabolicDegree_const, degree_const]

theorem parabolicDegree_sub_sub_le (ξ η : LimitBundleFiltration X) :
    parabolicDegree ν z ξ - parabolicDegree ν z' ξ -
      (parabolicDegree ν z η - parabolicDegree ν z' η) ≤ (∑ v, dist (z v) (z' v)) * dist ξ η := by
  simp only [parabolicDegree, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ => localParabolicDegree_sub_sub_le (ν v) (z v) (z' v) ξ η

theorem parabolicDegree_add_sum_inner_le (y : ι → X) (ξ : LimitBundleFiltration X) :
    parabolicDegree ν z ξ + ∑ v, ⟪.const (y v), ξ⟫ ≤
      parabolicDegree ν (fun v => z v ∔ y v) ξ := by
  rw [parabolicDegree, parabolicDegree, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  gcongr with v
  exact localParabolicDegree_add_inner_le (ν v) (z v) (y v) ξ

namespace IsIntegralApproximation

variable {ν z} {D : ℕ → ParabolicStructure M ι} (h : IsIntegralApproximation ν z D) {c : ℝ}
include h

theorem degreeLE_iff_exists_represents : ξ.DegreeLE (∑ v, localParabolicDegree (ν v) (z v) ξ - c) ↔
    ∃ (ζ : ℕ → BundleFiltration M) (C : ℕ → ℝ), Represents ζ ξ ∧ Tendsto C (hyperfilter ℕ) (𝓝 c) ∧
      ∀ k, (ζ k).HasFiniteDegreeSteps ∧ C k ≤ (D k).degree (ζ k) / q k := by
  let S (ζ : ℕ → BundleFiltration M) (k) := (D k).degree (ζ k) / q k + (ζ k).degree / q k
  have contacts {ζ} (hζ : Represents ζ ξ) :
      Tendsto (S ζ) (hyperfilter ℕ) (𝓝 (∑ v, localParabolicDegree (ν v) (z v) ξ)) := by
    refine (tendsto_finsetSum .univ fun v
      _ => tendsto_localDegree_div_scale (ν v) (h.represents v) hζ).congr fun k => ?_
    simp [S, ParabolicStructure.degree, ← add_div, Finset.sum_div, h.markedPoint_eq,
      (scale_pos X _).ne']
  constructor <;> rintro ⟨ζ, B, hζ, limit, bound⟩
  · refine ⟨ζ, S ζ - B, hζ, by simpa using! (contacts hζ).sub limit, fun k => ⟨(bound k).1, ?_⟩⟩
    grw [Pi.sub_apply, ← (bound k).2, add_sub_cancel_right]
  · refine ⟨ζ, S ζ - B, hζ, (contacts hζ).sub limit, fun k => ⟨(bound k).1, ?_⟩⟩
    grw [Pi.sub_apply, (bound k).2, add_sub_cancel_left]

theorem isBoundedAlong_harderNarasimhanFiltration :
    IsBoundedAlong (hyperfilter ℕ) fun k => (q k)⁻¹ • (D k).harderNarasimhanFiltration := by
  choose C hC using fun v => (h.represents v).bounded
  refine ⟨∑ v, C v, (eventually_all.2 hC).mono fun k norm_le => ?_⟩
  grw [← Finset.sum_le_sum fun v _ => norm_le v]
  simp only [EuclideanCone.norm_smul, ← Finset.mul_sum]
  grw [(D k).norm_harderNarasimhanFiltration_le]

theorem isGradientOn_parabolicDegree
    (hη : Represents (fun k => (q k)⁻¹ • (D k).harderNarasimhanFiltration) η) :
    IsGradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z) η := by
  have stage (k) := (D k).isGradientOn_harderNarasimhanFiltration
  let β (k) := (q k)⁻¹ • (D k).harderNarasimhanFiltration
  have equal (k) : ‖β k‖ ^ 2 ≤ (D k).degree (β k) / q k := by
    simp [β, (D k).degree_smul, (stage k).apply_self_eq_norm_sq, EuclideanCone.norm_smul, field]
  have attained : η.DegreeLE (∑ v, localParabolicDegree (ν v) (z v) η - ‖η‖ ^ 2) :=
    h.degreeLE_iff_exists_represents.2 ⟨β, _, hη, hη.tendsto_norm.pow 2,
      fun k => ⟨(stage k).mem.smul _, equal k⟩⟩
  refine ⟨⟨_, attained⟩, fun ξ hξ => ?_, le_sub_comm.1 attained.degree_le⟩
  obtain ⟨ζ, C, hζ, limit, ge⟩ :=
    (h.degreeLE_iff_exists_represents (c := parabolicDegree ν z ξ)).1
      (hξ.degreeLE.mono (sub_sub_cancel ..).ge)
  refine le_of_tendsto_of_tendsto' limit (hη.tendsto_inner hζ) fun k => ?_
  calc C k ≤ ⟪(D k).harderNarasimhanFiltration, ζ k⟫ / q k := by
        grw [(ge k).2, (stage k).le_inner _ (ge k).1]
    _ = ⟪β k, ζ k⟫ := by rw [EuclideanCone.inner_smul_left, NNReal.coe_inv, inv_mul_eq_div]

end IsIntegralApproximation

end ParabolicBundle
