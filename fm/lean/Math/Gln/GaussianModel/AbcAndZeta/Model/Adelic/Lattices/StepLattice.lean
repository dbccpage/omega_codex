import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Main
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Lattices.SubspaceHeightInequalities

open NumberField IsDedekindDomain ValuedModule RankModule Discrete Filter Topology PlaceModule
  MetricLattice Matrix

noncomputable section

namespace Gaussian.IsLocalDegreeFamily

variable {K ρ κ : Type} [Field K] [NumberField K] [Fintype ρ] [Fintype κ]
  {J : LabelledMatrixFun K (PartitionProfile × ℝ)}
  {Δ : HeightOneSpectrum (𝓞 K) → LabelledMatrixFun (𝓞 (AlgebraicClosure K)) _}
  (h : IsLocalDegreeFamily J Δ) (𝔭 : HeightOneSpectrum (𝓞 K))

def defect (v : Matrix ρ κ (𝓞 K)) (p : κ → PartitionProfile × ℝ) (n : ℕ) (d : ρ → ℕ) : ℝ :=
  residueLength (.box (h.step <| p ·)) (v.mapAlgebraMap K) n d -
    residueLength (.box ((h.isConvexDegree 𝔭).step <| p ·)) (v.mapAlgebraMap _) n d

theorem abs_sum_defect_le (s : Finset _) (v : Matrix ρ κ (𝓞 K)) (p) {n d} (le : ∀ j, d j ≤ n) :
    |∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * h.defect 𝔭 v p n d| ≤
      Fintype.card κ * Real.log 2 + v.hadamardSize := by
  classical
  let q (ξ : NNReal) : κ ⊕ ρ → PartitionProfile × ℝ := Sum.elim (ξ • p) (0, -d ·)
  let D (u : Matrix ρ κ (𝓞 K)) (ξ) := ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm *
    (borderedDegree J (fromRows 1 (u.mapAlgebraMap K)) (q ξ) -
      borderedDegree (Δ 𝔭) (fromRows 1 (u.mapAlgebraMap _)) (q ξ))
  have unit : (1 : Matrix κ κ (𝓞 K)).hadamardSize = Fintype.card κ * Real.log 2 := by
    simp [hadamardSize, one_add_one_eq_two]
  have bounds (u ξ) : 0 ≤ D u ξ ∧ D u ξ ≤ Fintype.card κ * Real.log 2 + u.hadamardSize := by
    let w : Matrix (κ ⊕ ρ) κ (𝓞 K) := fromRows 1 u
    have onto := w.bordered_mulVec_surjective
    have size : w.hadamardSize = Fintype.card κ * Real.log 2 + u.hadamardSize := by
      simp [w, ← unit, hadamardSize, rowNorm]
    rw [← size]
    refine ⟨s.sum_nonneg fun 𝔭 _ => mul_nonneg 𝔭.normalizedLogNorm_pos.le ?below, ?hadamard⟩
    case below => simpa [w, borderedDegree, fromCols_map, fromRows_map] using h.le 𝔭 onto _
    case hadamard =>
      simpa [w, fromCols_map, fromRows_map, -Fintype.sum_sum_type] using! h.sum_defect_le s onto _
  have limit : Tendsto (fun ξ => D v ξ - D 0 ξ) atTop
      (𝓝 (∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * h.defect 𝔭 v p n d)) := by
    have over_K := h.tendsto_residueLength (v.mapAlgebraMap K) p le
    have at_prime (𝔭) := (h.isConvexDegree 𝔭).tendsto_residueLength (v.mapAlgebraMap _) p le
    refine (tendsto_finsetSum s fun 𝔭 _ => (over_K.sub (at_prime 𝔭)).const_mul _).congr fun ξ => ?_
    simp [D, q, ← mul_sub, ← Finset.sum_sub_distrib, sub_sub_sub_comm]
  have zero (ξ) : D 0 ξ ≤ Fintype.card κ * Real.log 2 := by
    simpa [hadamardSize] using (bounds 0 ξ).2
  refine le_of_tendsto' limit.abs fun ξ => abs_le.2 ?_
  constructor <;> linarith [bounds v ξ, bounds 0 ξ, zero ξ, v.hadamardSize_nonneg]

theorem dim_span_step_eq (v : Matrix ρ κ (𝓞 K)) (p : κ → PartitionProfile × ℝ) :
    dim (Sub.span (v.mapAlgebraMap _) fun i => (h.isConvexDegree 𝔭).step (p i)) =
      dim (Sub.span (v.mapAlgebraMap K) fun i => h.model.step (p i)) := by
  let δ (m : ℕ) := h.defect 𝔭 v p m fun _ => m
  let C := (Fintype.card κ * Real.log 2 + v.hadamardSize) / 𝔭.normalizedLogNorm
  have pos := 𝔭.normalizedLogNorm_pos
  have near (m) : |δ m| ≤ C := by
    simpa [C, le_div_iff₀' pos, abs_of_pos pos] using h.abs_sum_defect_le {𝔭} v p fun _ => le_refl m
  have rates : Tendsto (fun m => δ m / m) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => by simp [div_le_div_of_nonneg_right, near])
      (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [h.dim_span_step, eq_comm, ← sub_eq_zero]
  exact tendsto_nhds_unique ((tendsto_residueLength_div ..).sub (tendsto_residueLength_div ..))
    (rates.congr fun _ => sub_div ..)

theorem exists_integralStructure :
    ∃ L : (h.isConvexDegree 𝔭).place.IntegralStructure (𝓞 K) h.model.M,
      L.IsEquivariant h.model.action (h.isConvexDegree 𝔭).action.genericFibre ∧
        ∀ p, L.app (h.model.step p) = (h.isConvexDegree 𝔭).step p := by
  obtain ⟨r, hr⟩ := exists_reduction GaussianModel.IsGenerated.dense h.model.bot_mem_range_step _
    (h.dim_span_step_eq 𝔭) (fun g p => (g • p.1, p.2)) h.model.step_smul
    (h.isConvexDegree 𝔭).step_smul
  exact ⟨⟨r⟩, hr⟩

def localLattices : LocalLattices h.model.action 𝔭 where
  place := (h.isConvexDegree 𝔭).place
  toIntegralStructure := (h.exists_integralStructure 𝔭).choose
  isValuedBy := ⟨fun a => mod_cast 𝔭.ord_algebraMap_nonneg a,
    fun a => (h.isConvexDegree 𝔭).smul_mem_hom (h.hasOrderGE 𝔭 a)⟩
  placeAction := (h.isConvexDegree 𝔭).action
  isEquivariant := (h.exists_integralStructure 𝔭).choose_spec.1

theorem localLattices_step (p : PartitionProfile × ℝ) :
    (h.localLattices 𝔭).app (h.model.step p) = (h.isConvexDegree 𝔭).step p :=
  (h.exists_integralStructure 𝔭).choose_spec.2 p

end Gaussian.IsLocalDegreeFamily
