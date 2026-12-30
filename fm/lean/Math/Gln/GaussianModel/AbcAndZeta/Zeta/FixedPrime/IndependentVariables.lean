import Gln.ForMathlib.CatZeroCone.ConeEstimates
import Gln.GaussianModel.AbcAndZeta.Lift.FiltrationCone.LocalPairing
later_mathlib

open Function Discrete CatZeroCone EuclideanCone ModP NumberField FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {α β : Type}
    (P : ResiduePoint (𝓞 L))
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x y : X}

namespace ResiduePoint

open Ultralimit in
theorem inner_red_info_coneAdd_nonpos (hZ : Uniform Z) (hZ' : Uniform Z') {η : X.LimitFibre P}
    (invariant : DependsOnVar η fun _ => ()) : ⟪P.red (info X Z) ∔ P.red (info X Z'), η⟫ ≤ 0 := by
  let j : _ → X.LimitFibre P := ofConst _
  have embeds : IsConeEmbedding j := isConeEmbedding_ofConst
  let z := info (X.fibre P).M.Filtration Z ∔ info _ Z'
  have on_pair : DependsOnVar z (pair Z Z') :=
    ((dependsOnVar_info hZ.isLocal).pair_left Z').coneAdd
      ((dependsOnVar_info hZ'.isLocal).pair_right Z)
  have null : condProj (fun _ => ()) z = 0 :=
    (hZ.isLocal.prodMk hZ'.isLocal).independent_unit.condProj_eq_zero on_pair
  calc _ = ⟪j z, η⟫ := by rw [P.red_info hZ, P.red_info hZ', embeds.map_coneAdd]
    _ ≤ ⟪j (condProj (fun _ => ()) z), η⟫ := by
        grw [invariant.inner_le_inner_condProj,
          map_condProj embeds fun _ _ => ofConst_group_smul ..]
    _ = 0 := by rw [null, embeds.map_zero, EuclideanCone.inner_zero_left]

theorem preservesInner_of_le_inner_smul (hx : DependsOnVar x Z) (hy : DependsOnVar y Z)
    {g : LocalPerm} (indep : Independent (g • Z) Z)
    (le : ⟪P.red x, P.red y⟫ - ⟪x, y⟫ ≤ ⟪P.red (g • x), P.red y⟫)
    (null : ∀ η, DependsOnVar η (fun _ => ()) → ⟪P.red (x ∔ y), η⟫ ≤ 0) : P.PreservesInner x y := by
  have reduced {γ} {w : X} {D : SampleSpace → γ} (hw : DependsOnVar w D) :
      DependsOnVar (P.red w) D := fun k hk => by rw [← red_localPerm, hw k hk]
  set E := ⟪P.red (g • x), P.red y⟫
  let η := condProj (fun _ => ()) (P.red x)
  let d := dist (P.red (x ∔ y)) (P.red x ∔ P.red y)
  have carries := calc E
    _ ≤ ⟪condProj (fun _ => ()) (P.red (g • x)), P.red y⟫ :=
        ((reduced (hx.smul g)).pair_right _).inner_le_of_independent indep (fun _ _ _ => rfl)
          (reduced hy)
    _ = ⟪η, P.red y⟫ := by rw [red_localPerm, condProj_smul rfl]
  have near : d ^ 2 ≤ 2 * E := by
    grw [P.isNormPreservingContraction.dist_map_coneAdd_sq_le, ← le, dist_sq_eq, dist_sq_eq,
      P.norm_red, P.norm_red]
    linarith
  have seen := calc ‖η‖ ^ 2 + E
    _ ≤ ⟪P.red x ∔ P.red y, η⟫ := by
        grw [← inner_condProj_self, carries, inner_comm, inner_add_inner_le, inner_comm]
    _ ≤ d * ‖η‖ := by
        grw [inner_le_inner_add_of_dist_le (x := P.red (x ∔ y)) le_rfl,
          null η (dependsOnVar_condProj _ _), zero_add]
    _ ≤ ‖η‖ ^ 2 + d ^ 2 / 4 := by linarith [sq_nonneg (‖η‖ - d / 2)]
    _ ≤ ‖η‖ ^ 2 + E / 2 := by linarith
  exact sub_nonpos.1 (le.trans (by linarith))

end ResiduePoint
