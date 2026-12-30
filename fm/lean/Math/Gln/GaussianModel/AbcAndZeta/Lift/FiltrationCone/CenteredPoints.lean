import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Entropy
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Frobenius
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.SubtractInformation
import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.ReductionModuloPrime
import Gln.GaussianModel.AbcAndZeta.Lift.FiltrationCone.GenericReduction
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP Filter Topology
  ParabolicBundle GaussianModel ValuedModule FastGrowingBounds PartitionProfile
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F ι : Type} [Field F] [NumberField F] {G : FiltrationCone F} [Fintype ι]
  {ν : ι ↪ OnePoint F} {s : OnePoint F} (off : s ∉ Set.range ν) {a : Fin 2}
  {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β}

theorem isSymmetryAction_ofConst : IsSymmetryAction (ofConst _ <| G.filtration · : _ → G) where
  ofLocalPerm _ _ := rfl
  ray g u := (ofConst_group_smul ..).symm.trans (congrArg _ (G.filtration_smul g u).symm)
  fibre g _ _ ν ξ s := by
    simp only [harderNarasimhanFibre, LimitBundleFiltration.fibre_eq_limitFibre]
    exact (limitFibre_harderNarasimhanFiltration₂_eq_map ν ξ s (G.action g) rfl fun _ => rfl).symm

variable (ν) in
theorem smul_harderNarasimhanFibre (s) (z : ι → G) (g : LocalPerm) :
    g • harderNarasimhanFibre ν z s = harderNarasimhanFibre ν (g • z ·) s :=
  isSymmetryAction_ofConst.fibre (.ofLocalPerm g) ..

section Generated

variable {ξ : G} (mem : ξ ∈ centeredPoints (ofConst _ <| G.filtration · : _ → G))
include mem

theorem exists_isCentered_represents :
    ∃ u : G.FiltrationsModP, (∀ q, IsCentered (u q)) ∧ Represents u (G.reduce ξ) := by
  let S := {τ : G.LimitFiltrationModP | ∃ u, (∀ q, IsCentered (u q)) ∧ Represents u τ}
  have closed : IsClosed S := by
    have pairs := isClosed_setOf_exists_represents (𝒰 := stageUltrafilter F)
      (X := fun q => (G.fibre q.2).M.Filtration) (E := Unit) (S := fun _ u _ => IsCentered u)
      (tendsto_fst_stageUltrafilter.mono_right Nat.hyperfilter_le_atTop)
      fun _ => ⟨0, (), inferInstance⟩
    simpa [S, and_comm] using pairs.preimage (Continuous.prodMk_left ())
  have embeds := G.isConeEmbedding_reduce
  refine closure_minimal ?_ (closed.preimage embeds.isometry.continuous) mem
  rintro _ ⟨x, hx, rfl⟩
  show G.reduce (x 1) ∈ S
  induction hx with
  | ray u =>
    refine ⟨fun q => EntropyCone.point _ u, inferInstance, ?_⟩
    simpa only [one_smul, EntropyCone.point, ← G.mapFiltration_filtration] using
      represents_reduce (A := G) (.const _)
  | smul c _ ih =>
    obtain ⟨u, pure, limit⟩ := ih
    rw [Pi.smul_apply, embeds.map_smul]
    exact ⟨(c • u ·), inferInstance, limit.smul c⟩
  | fibre off _ ih =>
    obtain ⟨_, _, fibres⟩ := exists_represents_harderNarasimhanFibre (A := G) off
    choose u pure limit using ih
    exact ⟨_, inferInstance, fibres limit⟩

theorem exists_represents_copy (hξ : DependsOnVar ξ Z) (hZ : IsLocal Z) {g : LocalPerm}
    (hg : g • Z = Z ∘ restrictCopy a) : ∃ u : G.FiltrationsModP, (∀ q, IsCentered (u q)) ∧
      Represents (Symmetry.copy a • u ·) (G.reduce (g • ξ)) := by
  rw [isSymmetryAction_ofConst.smul_eq_copy mem hξ hZ hg, reduce_symmetry_smul]
  exact (exists_isCentered_represents mem).imp fun _ => .imp_right (·.group_smul _)

end Generated

instance : EntropyCone G :=
  have const : IsConeEmbedding (ofConst _ : _ → G) := isConeEmbedding_ofConst
  { point u := ofConst _ (G.filtration u)
    smul_point g := isSymmetryAction_ofConst.ray (.ofLocalPerm g)
    point_add _ _ := by rw [G.filtration_ofCoeffs_add, const.map_coneAdd]
    norm_point_sq := by rw [const.norm_map, G.isVarianceNormalized.norm_sq_eq]
    centered := centeredPoints (ofConst _ <| G.filtration ·)
    isClosed_centered := isClosed_closure
    isSubcone_centered := isSubcone_centeredPoints
    smul_mem_centered g _ mem := isSymmetryAction_ofConst.map_mem mem (.ofLocalPerm g)
    point_mem_centered u := subset_closure ⟨_, .ray u, one_smul ..⟩
    centered_subset_closure :=
      centeredPoints_subset_closure (const.isOpposite <| G.isOpposite_block ·)
      (by simpa only [Splits, const.map_inner] using G.eventually_splits_filtration)
    inner_eq_zero h ξ mem η mem' hξ hη := by
      obtain ⟨g, left, right⟩ := h.exists_smul_eq_comp_restrictCopy
      obtain ⟨u, pure, limit⟩ := exists_represents_copy mem hξ h.left left
      obtain ⟨u', pure', limit'⟩ := exists_represents_copy mem' hη h.right right
      simpa [G.isConeEmbedding_reduce.map_inner, inner_copy_copy (pure _).mem (pure' _).mem,
        inner_group_smul, eq_comm] using limit.tendsto_inner limit' }

section Fibres

variable {z z' : ι → G} [∀ i, IsCentered (z i)] [∀ i, IsCentered (z' i)]
include off

theorem isCentered_harderNarasimhanFibre : IsCentered (harderNarasimhanFibre ν z s) :=
  ⟨harderNarasimhanFibre_mem_centeredPoints_of_notMem off fun _ => IsCentered.mem⟩

theorem harderNarasimhanFibre_coneAdd (h : Independent Z Z')
    (hz : ∀ i, DependsOnVar (z i) Z) (hz' : ∀ i, DependsOnVar (z' i) Z') :
    harderNarasimhanFibre ν (fun i => z i ∔ z' i) s =
      harderNarasimhanFibre ν z s ∔ harderNarasimhanFibre ν z' s := by
  obtain ⟨g, left, right⟩ := h.exists_smul_eq_comp_restrictCopy
  have embeds := G.isConeEmbedding_reduce
  let H (y : ι → G) := G.reduce (g • harderNarasimhanFibre ν y s)
  suffices (H fun i => z i ∔ z' i) = H z ∔ H z' from smul_left_cancel g <|
    embeds.isometry.injective (by rwa [group_smul_coneAdd, embeds.map_coneAdd])
  obtain ⟨ν', s', fibres⟩ := exists_represents_harderNarasimhanFibre (A := G) off
  let fibre (x : ι → G.FiltrationsModP) (q : Stage F) :=
    (dyadicScale q.1)⁻¹ • harderNarasimhanFibre (ν' q) (dyadicScale q.1 • x · q) (s' q)
  have represents {x y} (hx : ∀ i, Represents (x i) (G.reduce (g • y i))) :
      Represents (fibre x) (H y) := by
    simpa only [H, smul_harderNarasimhanFibre] using fibres hx
  choose u _ limit using fun i => exists_represents_copy IsCentered.mem (hz i) h.left left
  choose u' _ limit' using fun i => exists_represents_copy IsCentered.mem (hz' i) h.right right
  let x (i q) := Symmetry.copy 0 • u i q
  let x' (i q) := Symmetry.copy 1 • u' i q
  have sums (i) : Represents (fun q => x i q ∔ x' i q) (G.reduce (g • (z i ∔ z' i))) := by
    rw [group_smul_coneAdd, embeds.map_coneAdd]
    exact (limit i).coneAdd (limit' i)
  have add (q) : fibre (fun i q => x i q ∔ x' i q) q = fibre x q ∔ fibre x' q := by
    simp only [fibre, x, x', smul_coneAdd, ← smul_comm _ (dyadicScale q.1),
      harderNarasimhanFibre_copy_coneAdd]
  exact (represents sums).unique ((represents limit).coneAdd (represents limit')) add

end Fibres

open EntropyCone

instance : CatZeroCone (centered G) := isSubcone_centered.catZeroCone isClosed_centered

instance (ξ : centered G) : IsCentered ξ.1 := ⟨ξ.2⟩

variable (G) in
theorem isConeEmbedding_reduce_centered : IsConeEmbedding fun ξ : centered G => G.reduce ξ.1 :=
  ⟨fun _ _ => G.isConeEmbedding_reduce.map_inner ..⟩

end FiltrationCone
