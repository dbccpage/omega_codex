import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.CoordinateSums
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.CenteredPoint.SelfSimilar

open Filter Topology Discrete CatZeroCone EuclideanCone ParabolicBundle RankModule GaussianModel
  ValuedModule RealFiltration MetricLattice
open scoped NNReal RealInnerProductSpace

variable {K : Type} [Field K]

class GaussianModel.IsModP (G : GaussianModel K) (p : outParam ℕ) : Prop
    extends G.IsVarianceNormalized, IsPrimeFieldClosure K p

namespace ModP

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel K} [G.IsModP p]

local notation "ι" => PartitionProfile.Symmetry.copy

theorem inner_copy_copy {u v} (hu : u ∈ centeredPoints G.filtration)
    (hv : v ∈ centeredPoints G.filtration) : ⟪ι 0 • u, ι 1 • v⟫ = 0 := by
  refine isClosed_singleton.closure_subset
    (map_mem_closure₂ (f := (⟪ι 0 • ·, ι 1 • ·⟫)) (by fun_prop) hu hv ?_)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨a, unit, left, right⟩ := Real.exists_mul_sqrt_eq 1 1
  have sum {z} (hz : IsGeneratedPath G.filtration z) :
      ι 0 • z 1 ∔ ι 1 • z 1 = PartitionProfile.Symmetry.rotation unit • z (.sqrt (1 + 1)) := by
    rw [hz.rotate_eq unit, left, right, NNReal.sqrt_one]
  have double : ⟪ι 0 • x 1 ∔ ι 1 • x 1, ι 0 • y 1 ∔ ι 1 • y 1⟫ = (1 + 1) * ⟪x 1, y 1⟫ := by
    simp [sum hx, sum hy, inner_group_smul,
      (IsCenteredPath.inner_eq (subset_closure hx) (subset_closure hy) (.sqrt _)).1]
  have terms := (le_inner_coneAdd_coneAdd ..).trans_eq double
  rw [inner_group_smul, inner_group_smul, inner_comm (ι 1 • _)] at terms
  exact le_antisymm (by linarith [hy.inner_copy_nonneg hx 1 1]) (hx.inner_copy_nonneg hy 1 1)

noncomputable instance {p : ℕ} [G.IsModP p] [Fact p.Prime] : EntropyCone G.M.Filtration where
  point := G.filtration
  smul_point := smul_filtration
  point_add := G.filtration_ofCoeffs_add
  norm_point_sq := IsVarianceNormalized.norm_sq_eq
  centered := centeredPoints G.filtration
  isClosed_centered := isClosed_closure
  isSubcone_centered := isSubcone_centeredPoints
  smul_mem_centered g _ pure := isSymmetryAction.map_mem pure (.ofLocalPerm g)
  point_mem_centered x := subset_closure ⟨_, .ray x, one_smul ..⟩
  centered_subset_closure :=
    centeredPoints_subset_closure G.isOpposite_block G.eventually_splits_filtration
  inner_eq_zero h u hu v hv on_Z on_Z' := by
    obtain ⟨g, left, right⟩ := h.exists_smul_eq_comp_restrictCopy
    rw [← inner_group_smul g, isSymmetryAction.smul_eq_copy hu on_Z h.left left,
      isSymmetryAction.smul_eq_copy hv on_Z' h.right right]
    exact inner_copy_copy hu hv

theorem DependsOnVar.mean_eq_zero {α : Type} {Z : SampleSpace → α} {u : G.M.Filtration}
    [IsCentered u] (hu : DependsOnVar u Z) (hZ : IsLocal Z) : u.mean = 0 := by
  have nonpos (c) : c * u.mean ≤ 0 := u.inner_const_right c ▸
    hZ.independent_unit.inner_nonpos hu fun _ _ => RealFiltration.map_const _ c
  linarith [nonpos 1, nonpos (-1)]

section Additivity

variable {κ : Type} [Fintype κ] (ν : κ ↪ OnePoint K) (s : OnePoint K) (z z' : κ → G.M.Filtration)
  [pure : ∀ v, IsCentered (z v)] [∀ v, IsCentered (z' v)]

instance : IsCentered (harderNarasimhanFibre ν z s) := by
  choose x hx eq using fun v => mem_centeredPoints_iff.1 (pure v).mem
  exact ⟨mem_centeredPoints_iff.2 ⟨_, .fibre hx ν s, by simp only [eq]⟩⟩

theorem harderNarasimhanFibre_copy_coneAdd :
    letI h (y : κ → G.M.Filtration) := harderNarasimhanFibre ν y s
    (h fun v => ι 0 • z v ∔ ι 1 • z' v) = h (ι 0 • z ·) ∔ h (ι 1 • z' ·) :=
  have orthogonal (u v : G.M.Filtration) [hu : IsCentered u] [hv : IsCentered v] :
      ⟪ι 0 • u, ι 1 • v⟫ = 0 :=
    inner_copy_copy hu.mem hv.mem
  harderNarasimhanFibre_coneAdd_of_inner_le _ _ (by simp [← isSymmetryAction.fibre, orthogonal])

end Additivity

namespace CenteredFamily

variable {Γ Δ : Type} [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] (c : ℝ≥0)
  (x y : CenteredFamily G.M.Filtration Γ) {E : SampleSpace → Γ}

theorem exists_isCenteredPath :
    ∃ z : ℝ≥0 → CenteredFamily G.M.Filtration Γ, z 1 = x ∧ ∀ E, IsCenteredPath (z · E) := by
  obtain ⟨u, fixed, pure⟩ := x
  obtain ⟨z, path, rfl⟩ := mem_centeredPoints_iff.1 pure
  have moved (g : LocalPerm) : IsCenteredPath (g • z ·) := by simpa using path.smul_comp g 1
  have depends (c) : DependsOnVar (z c) (uniformVariable Γ) :=
    fun g hg => (moved g).eq_of_apply_one_eq path (fixed g hg) c
  have isPure (c) : z c ∈ centeredPoints _ :=
    mem_centeredPoints_iff.2 ⟨_, path.smul_comp 1 c, by simp⟩
  refine ⟨fun c => ⟨z c, depends c, isPure c⟩, rfl, fun E => ?_⟩
  unfold toFun
  exact moved _

noncomputable def dilate : CenteredFamily G.M.Filtration Γ := x.exists_isCenteredPath.choose c

@[simp] theorem one_dilate : x.dilate 1 = x := x.exists_isCenteredPath.choose_spec.1

variable (E) in
theorem isCenteredPath_dilate :
    IsCenteredPath (x.dilate · E) := x.exists_isCenteredPath.choose_spec.2 E

theorem dilate_one : (1 : CenteredFamily G.M.Filtration Γ).dilate c = c • 1 := ext fun E hE => by
  obtain ⟨u, eq⟩ := hE.exists_profile
  have point : G.filtration u = info _ E := eq G.M.Filtration
  simpa [hE, point] using (isCenteredPath_dilate 1 E).eq_of_apply_one_eq (.filtration (G := G) u)
    (by simp [hE, point]) c

theorem dilate_smul (a : ℝ≥0) : (a • x).dilate c = a • x.dilate c := ext fun E _ => by
  simpa using ((a • x).isCenteredPath_dilate E).eq_of_apply_one_eq
    ((x.isCenteredPath_dilate E).nnreal_smul a) (by simp) c

theorem dilate_dilate (a : ℝ≥0) : (x.dilate a).dilate c = x.dilate (c * a) := ext fun E _ => by
  simpa using ((x.dilate a).isCenteredPath_dilate E).eq_of_apply_one_eq
    ((x.isCenteredPath_dilate E).smul_comp 1 a) (by simp) c

theorem inner_dilate : ⟪x.dilate c, y.dilate c⟫ = c ^ 2 * ⟪x, y⟫ := by
  simpa using ((x.isCenteredPath_dilate (uniformVariable Γ)).inner_eq
    (y.isCenteredPath_dilate (uniformVariable Γ)) c).1

theorem LeAlong.dilate {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {f : Δ → Γ}
    {x : CenteredFamily G.M.Filtration Γ} {y}
    (h : LeAlong f x y) : LeAlong f (x.dilate c) (y.dilate c) := fun E D hED =>
  have path (L) := (x.isCenteredPath_dilate L).coneAdd (y.isCenteredPath_dilate D)
  dist_le_zero.2 ((path _).eq_of_apply_one_eq (path _) (by simpa using h hED) c)

end CenteredFamily

end ModP
