import Gln.GaussianModel.AbcAndZeta.Model.Adelic.SlopeInequalityForBoxes
import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.Reduction
import Gln.ForMathlib.ValuedLattice.RealFiltration.LimitMap
import Gln.GaussianModel.AbcAndZeta.Lift.FiltrationCone.CenteredPoints
later_mathlib

open Function NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone
  EuclideanCone.Ultralimit ModP Filter Topology FastGrowingBounds ParabolicBundle FiltrationCone
  MetricLatticeHom
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {L α β : Type} [Field L] [NumberField L] {X : FiltrationCone L}
    (𝔭 : HeightOneSpectrum (𝓞 L))
  (P : ResiduePoint (𝓞 L)) {x x' y z z' : X} {Z : SampleSpace → α} {Z' : SampleSpace → β}

variable (X) in
abbrev FiltrationCone.LimitFibre : Type 1 := FiltrationUltralimit (X.fibre P).M

namespace ResiduePoint

def red (x : X) : X.LimitFibre P := ((X.reductionAt P).toMetricLatticeHom Unit).mapUltralimit x

theorem represents_red {u} (hu : Represents u x) :
    Represents (fun k => (X.reductionAt P).mapFiltration (u k)) (P.red x) :=
  represents_mapUltralimit _ hu

theorem norm_red (x : X) : ‖P.red x‖ = ‖x‖ := norm_mapUltralimit ..

theorem isNormPreservingContraction : IsNormPreservingContraction (P.red (X := X)) :=
  ⟨P.norm_red, fun _ _ => dist_mapUltralimit_le ..⟩

theorem inner_le_inner_red (x z : X) :
    ⟪x, z⟫ ≤ ⟪P.red x, P.red z⟫ := P.isNormPreservingContraction.inner_le_inner_map x z

@[simp] theorem red_zero : P.red (0 : X) = 0 := by simpa using P.norm_red (0 : X)

theorem red_smul (t : ℝ≥0) (x : X) :
    P.red (t • x) = t • P.red x := P.isNormPreservingContraction.map_smul t x

theorem red_localPerm (g : LocalPerm) (x : X) : P.red (g • x) = g • P.red x :=
  (P.represents_red (x.represents_out.group_smul g)).unique
    ((P.represents_red x.represents_out).group_smul g) fun _ =>
      X.mapFiltration_symmetry_smul P (.ofLocalPerm g) _

theorem red_point (u : PartitionProfile) :
    P.red (EntropyCone.point X u) = ofConst _ (EntropyCone.point _ u) :=
  (P.represents_red (.const _)).unique (.const _) fun _ =>
    X.mapFiltration_filtration P u

theorem red_info (hZ : Uniform Z) : P.red (info X Z) = ofConst _ (info _ Z) := by
  obtain ⟨u, eq⟩ := hZ.exists_profile
  rw [← eq, ← eq, red_point]

theorem red_info_pair (joint : Uniform (pair Z Z')) :
    P.red (info X (pair Z Z')) = P.red (info X Z) ∔ P.red (info X Z') := by
  rw [P.red_info joint, P.red_info joint.fst, P.red_info joint.snd, info_pair joint.independent,
    isConeEmbedding_ofConst.map_coneAdd]

theorem red_info_tuple {σ : Type} [Fintype σ] {α : σ → Type} {Z : ∀ i, SampleSpace → α i}
    (joint : Uniform (tuple Z)) :
    P.red (info X (tuple Z)) = coneSum .univ fun i => P.red (info X (Z i)) := by
  simp only [P.red_info (joint.apply _)]
  rw [P.red_info joint, info_tuple joint,
    map_coneSum isConeEmbedding_ofConst.map_zero isConeEmbedding_ofConst.map_coneAdd]

theorem isOpposite_red {o : X} (ho : IsOppositeInfo Z o) :
    IsOpposite (P.red (info X Z)) (P.red o) := by
  obtain ⟨g, I, reads, rfl⟩ := ho
  rw [IsOpposite, info_eq_smul reads, red_localPerm, red_localPerm, ← group_smul_coneAdd,
    P.red_info (uniform_pattern I), red_point,
    isConeEmbedding_ofConst.isOpposite (isOpposite_oppositeInfo I), group_smul_zero]

def PreservesInner (x z : X) : Prop := ⟪P.red x, P.red z⟫ ≤ ⟪x, z⟫

variable {P}

theorem PreservesInner.symm (h : P.PreservesInner x z) : P.PreservesInner z x := by
  simpa only [PreservesInner, EuclideanCone.inner_comm x,
    EuclideanCone.inner_comm (P.red x)] using h

theorem PreservesInner.inner_red_eq (h : P.PreservesInner x z) : ⟪P.red x, P.red z⟫ = ⟪x, z⟫ :=
  le_antisymm h (P.inner_le_inner_red x z)

theorem PreservesInner.smul (h : P.PreservesInner x z) (t : ℝ≥0) : P.PreservesInner x (t • z) := by
  rw [PreservesInner, P.red_smul, EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right,
    h.inner_red_eq]

theorem PreservesInner.red_coneAdd (h : P.PreservesInner x z) : P.red (x ∔ z) = P.red x ∔ P.red z :=
  P.isNormPreservingContraction.map_coneAdd_of_inner_le h

theorem isOpposite_of_red (h : IsOpposite (P.red z) (P.red z')) : IsOpposite z z' := by
  have short : ‖z ∔ z'‖ ^ 2 ≤ ‖P.red z ∔ P.red z'‖ ^ 2 := by
    grw [norm_coneAdd_sq, norm_coneAdd_sq, P.norm_red, P.norm_red, P.inner_le_inner_red]
  simpa [IsOpposite, show P.red z ∔ P.red z' = 0 from h] using short

theorem preservesInner_of_splits (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x) :
    P.PreservesInner x z :=
  calc ⟪P.red x, P.red z⟫ ≤ -⟪P.red x, P.red z'⟫ :=
        le_neg_iff_add_nonpos_right.2 (opposite.inner_add_inner_nonpos _)
    _ ≤ ⟪x, z⟫ := by grw [← P.inner_le_inner_red, hx.inner_eq_neg, neg_neg]

theorem isOpposite_red_coneAdd (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x)
    (hy : Splits z z' y) (sum : P.red x ∔ P.red y = P.red z) :
    IsOpposite (P.red x) (P.red (y ∔ z')) := by
  have splits {w} (hw : Splits z z' w) : Splits (P.red z) (P.red z') (P.red w) := by
    rw [Splits, (preservesInner_of_splits opposite hw).inner_red_eq,
      (preservesInner_of_splits opposite.symm hw.symm).inner_red_eq, hw]
  rw [(preservesInner_of_splits opposite.symm hy.symm).red_coneAdd]
  exact (splits hx).isOpposite_coneAdd opposite (splits hy) sum

variable (P) {o : X} (ho : IsOppositeInfo (pair Z Z') o) (joint : Uniform (pair Z Z'))
include ho joint

theorem red_info_coneAdd : P.red (info X Z' ∔ o) = P.red (info X Z') ∔ P.red o :=
  (preservesInner_of_splits (P.isOpposite_red ho).symm
    (ho.splits ((dependsOnVar_info joint.snd.isLocal).pair_right Z)).symm).red_coneAdd

theorem isOpposite_red_info : IsOpposite (P.red (info X Z)) (P.red (info X Z' ∔ o)) :=
  isOpposite_red_coneAdd (P.isOpposite_red ho)
    (ho.splits ((dependsOnVar_info joint.fst.isLocal).pair_left Z'))
    (ho.splits ((dependsOnVar_info joint.snd.isLocal).pair_right Z)) (P.red_info_pair joint).symm

theorem red_coneAdd_info_coneAdd [IsCentered x] (hx : DependsOnVar x Z') :
    P.red (x ∔ info X Z) ∔ P.red (info X Z' ∔ o) = P.red x := by
  have opposite := P.isOpposite_red_info ho joint
  have line := isOpposite_of_red opposite
  have unseen : ⟪x, info X Z⟫ = 0 :=
    joint.independent.symm.inner_eq_zero hx (dependsOnVar_info joint.fst.isLocal)
  have splits : Splits (info X Z) (info X Z' ∔ o) x := (line.inner_add_inner_nonpos x).antisymm
    (add_nonneg unseen.ge (ho.inner_info_coneAdd_nonneg joint.independent hx))
  have kept : P.PreservesInner (x ∔ info X Z) (info X Z' ∔ o) :=
    preservesInner_of_splits opposite.symm (splits.coneAdd line line.splits_left).symm
  rw [← kept.red_coneAdd, splits.coneAdd_coneAdd_eq_self line]

end ResiduePoint

abbrev IsDedekindDomain.HeightOneSpectrum.point : ResiduePoint (𝓞 L) :=
  ⟨𝔭.residueChar, 𝔭.exists_ringHom_ker_eq.choose⟩

theorem IsDedekindDomain.HeightOneSpectrum.ideal_point : 𝔭.point.ideal = 𝔭 :=
  HeightOneSpectrum.ext 𝔭.exists_ringHom_ker_eq.choose_spec

namespace FiltrationCone

def limitLatticePairing : BusemannPairing X 1 :=
  (X.lattices 𝔭).pairing.atScales _ dyadicScale_pos

theorem limitLatticePairing_localPerm_smul (g : LocalPerm) (y x : X) :
    (limitLatticePairing 𝔭).pair (g • y) (g • x) = (limitLatticePairing 𝔭).pair y x := by
  let Λ := X.lattices 𝔭
  refine tendsto_nhds_unique
    ((Λ.pairing.tendsto_atScales dyadicScale_pos (y.represents_out.group_smul g)
    (x.represents_out.group_smul g)).congr fun _ => congrArg (· / _) ?_)
    (Λ.pairing.tendsto_atScales dyadicScale_pos y.represents_out x.represents_out)
  rw [← smul_comm g]
  exact Λ.pairing_action Λ.isEquivariant (.ofLocalPerm g) ..

variable (X) in
structure LocalPairing extends BusemannPairing X 1 where
  pair_le_inner_red : ∀ y x, pair y x ≤ ⟪P.red y, P.red x⟫

def localPairing : LocalPairing X P :=
  let Λ := X.lattices P.ideal
  have out (x : X) := x.represents_out
  { toBusemannPairing := limitLatticePairing P.ideal
    pair_le_inner_red y x := by
      refine le_of_tendsto_of_tendsto' (Λ.pairing.tendsto_atScales dyadicScale_pos (out y) (out x))
        ((P.represents_red (out y)).tendsto_inner (P.represents_red (out x)))
        fun k => ?_
      rw [div_le_iff₀' (mod_cast dyadicScale_pos k), ← EuclideanCone.inner_smul_right,
        ← ValuedModule.Reduction.mapFiltration_smul]
      exact Λ.pairing_le_inner _ .. }

variable (X) in
abbrev localPairingAt : LocalPairing X 𝔭.point := localPairing _

theorem localPairingAt_pair (y x : X) :
    (X.localPairingAt 𝔭).pair y x = (limitLatticePairing 𝔭).pair y x :=
  congr((limitLatticePairing $𝔭.ideal_point).pair y x)

variable (X) in
def _root_.ResiduePoint.reducedPairing : LocalPairing X P where
  toBusemannPairing := (BusemannPairing.ofPoint 0).comap P.isNormPreservingContraction
  pair_le_inner_red _ _ := by simp [BusemannPairing.comap, BusemannPairing.ofPoint]

theorem _root_.ResiduePoint.reducedPairing_pair (y x : X) :
    (P.reducedPairing X).pair y x = ⟪P.red y, P.red x⟫ := by
  simp [ResiduePoint.reducedPairing, BusemannPairing.comap, BusemannPairing.ofPoint]

namespace LocalPairing

variable {P} (B : LocalPairing X P)

def SamePairing (x x' : X) : Prop := ∀ y, B.pair y x = B.pair y x'

theorem inner_le_pairing (y x : X) : ⟪y, x⟫ ≤ B.pair y x := by simpa using B.inner_le y x

theorem le_pairing_coneAdd_right (y : X) {x z : X} (clean : P.PreservesInner x z) :
    B.pair y x + ⟪y, z⟫ ≤ B.pair y (x ∔ z) := by
  simpa [inner_comm z] using B.pair_add_inner_le_pair_coneAdd_of_pair_le y
    ((B.pair_le_inner_red z x).trans (clean.symm.trans_eq (one_mul _).symm))

theorem pairing_coneAdd (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x)
    (hy : Splits z z' y) : B.pair y (x ∔ z) = B.pair y x + ⟪y, z⟫ := by
  have line : IsOpposite z z' := P.isOpposite_of_red opposite
  refine (B.le_pairing_coneAdd_right y (P.preservesInner_of_splits opposite hx)).antisymm'
    (sub_le_iff_le_add.1 ?_)
  calc B.pair y (x ∔ z) - ⟪y, z⟫ = B.pair y (x ∔ z) + ⟪y, z'⟫ := by
        rw [hy.inner_eq_neg, sub_eq_add_neg]
    _ ≤ B.pair y (x ∔ z ∔ z') := B.le_pairing_coneAdd_right y
        (P.preservesInner_of_splits opposite.symm (hx.coneAdd line line.splits_left).symm)
    _ = B.pair y x := by rw [hx.coneAdd_coneAdd_eq_self line]

theorem pairing_add_le_pairing_coneAdd_left {y z : X} (x : X) (clean : P.PreservesInner y z) :
    B.pair y x + B.pair z x ≤ B.pair (y ∔ z) x := by
  rw [← sub_nonpos, ← zero_mul ‖x‖]
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq le_rfl (EuclideanCone.norm_nonneg x) fun T => ?_
  have before : B.pair y (T • z) ≤ T * ⟪z, y⟫ := by
    grw [B.pair_le_inner_red, P.red_smul, EuclideanCone.inner_smul_right, clean.inner_red_eq,
      inner_comm]
  have after : T * (‖z‖ ^ 2 + ⟪z, y⟫) ≤ B.pair (y ∔ z) (T • z) := by
    grw [← inner_self_coneAdd, coneAdd_comm, inner_comm, ← EuclideanCone.inner_smul_right,
      B.inner_le_pairing]
  have four_point :
      2 * (T * (B.pair (y ∔ z) (T • z) - B.pair y (T • z) - (B.pair (y ∔ z) x - B.pair y x) +
      B.pair z x)) ≤ (T * ‖z‖) ^ 2 + (T * ‖z‖) ^ 2 + ‖x‖ ^ 2 := by
    simpa only [B.smul_left, dist_smul_smul, dist_comm _ y, dist_self_coneAdd, ← mul_sub,
      ← mul_add, one_mul,
      EuclideanCone.norm_smul] using B.four_points (T • (y ∔ z)) (T • y) (T • z) x
  linear_combination four_point + 2 * T * (before + after)

theorem samePairing_of_norm_sq_le (h : ‖x‖ ^ 2 ≤ B.pair x x') (h' : ‖x'‖ ^ 2 ≤ B.pair x' x) :
    B.SamePairing x x' := by
  have short : ‖x'‖ ^ 2 ≤ 1 * ‖x‖ * ‖x'‖ := h'.trans (le_of_abs_le (B.abs_pair_le x' x))
  exact fun y => B.pair_eq_of_defect_nonpos y
    (sub_nonpos.2 (by linarith [two_mul_le_add_sq ‖x‖ ‖x'‖]))

namespace SamePairing

variable {B} (h : B.SamePairing x x')
include h

theorem symm : B.SamePairing x' x := fun y => (h y).symm

theorem red_eq : P.red x = P.red x' := by
  have full {x x'} (h : B.SamePairing x x') : ‖P.red x‖ ^ 2 ≤ ⟪P.red x, P.red x'⟫ := by
    grw [P.norm_red, ← inner_self, B.inner_le_pairing, h x, B.pair_le_inner_red]
  exact eq_of_norm_sq_add_norm_sq_le_two_mul_inner
    (by grw [full h, full h.symm, inner_comm, two_mul])

theorem coneAdd (clean : P.PreservesInner x z) (clean' : P.PreservesInner x' z) :
    B.SamePairing (x ∔ z) (x' ∔ z) := by
  have full {x x'} (h : B.SamePairing x x') (clean : P.PreservesInner x' z) :=
    calc ‖x ∔ z‖ ^ 2 = ⟪x ∔ z, x⟫ + ⟪x ∔ z, z⟫ := norm_coneAdd_sq_eq_inner_add_inner x z
      _ ≤ B.pair (x ∔ z) x' + ⟪x ∔ z, z⟫ := by grw [← h (x ∔ z), B.inner_le_pairing]
      _ ≤ B.pair (x ∔ z) (x' ∔ z) := B.le_pairing_coneAdd_right _ clean
  exact B.samePairing_of_norm_sq_le (full h clean') (full h.symm clean)

end SamePairing

end LocalPairing

end FiltrationCone
