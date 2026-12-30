import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.GaloisIsometricAutomorphisms

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Filter Topology

noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] (H : Subfield CC)

instance isometricAutFixingMulSemiringAction : MulSemiringAction (isometricAutFixing H) CC := inferInstance

theorem isometricAut_smul_def (σ : isometricAutFixing H) (x : CC) : σ • x = σ.1 x := rfl

def isometricAutKrullTopology : TopologicalSpace (isometricAutFixing H) := TopologicalSpace.induced (isometricAutRestrict H) inferInstance

theorem isTopologicalGroup_isometricAutFixing : @IsTopologicalGroup (isometricAutFixing H) (isometricAutKrullTopology H) _ := topologicalGroup_induced (isometricAutRestrict H)

theorem compactSpace_isometricAutKrullTopology (x0 : CC) (hx : x0 ∈ H) (h1 : 1 < ‖x0‖) (hcl : IsClosed (H : Set CC))
    (hD : closure {s : CC | isAlgebraicOverSubfield H s} = Set.univ) : @CompactSpace (isometricAutFixing H) (isometricAutKrullTopology H) := by
  letI := isometricAutKrullTopology H
  have hi : Topology.IsInducing (isometricAutRestrict H) := ⟨rfl⟩
  refine ⟨hi.isCompact_iff.2 ?_⟩
  rw [Set.image_univ, (isometricAutRestrict_surjective H x0 hx h1 hcl hD).range_eq]
  exact isCompact_univ

theorem gal_eval (x : relativeAlgebraicClosure H) :
    Continuous fun g : (relativeAlgebraicClosure H ≃ₐ[H] relativeAlgebraicClosure H) => ((g x : relativeAlgebraicClosure H) : CC) := by
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  have hO : IsOpen ((fun g => g0⁻¹ * g) ⁻¹'
      (MulAction.stabilizer (relativeAlgebraicClosure H ≃ₐ[H] relativeAlgebraicClosure H) x : Set (relativeAlgebraicClosure H ≃ₐ[H] relativeAlgebraicClosure H))) :=
    (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const.mul continuous_id)
  have hm : g0 ∈ (fun g => g0⁻¹ * g) ⁻¹'
      (MulAction.stabilizer (relativeAlgebraicClosure H ≃ₐ[H] relativeAlgebraicClosure H) x : Set (relativeAlgebraicClosure H ≃ₐ[H] relativeAlgebraicClosure H)) := by
    simp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hO.mem_nhds hm] with g hg
  have h2 : (g0⁻¹ * g) • x = x := hg
  rw [mul_smul, inv_smul_eq_iff] at h2
  exact congrArg Subtype.val h2.symm

theorem orbit_alg (x : relativeAlgebraicClosure H) :
    @Continuous _ _ (isometricAutKrullTopology H) _ fun σ : isometricAutFixing H => σ.1 (x : CC) := by
  letI := isometricAutKrullTopology H
  have h1 : Continuous (isometricAutRestrict H) := continuous_induced_dom
  refine ((gal_eval H x).comp h1).congr fun σ => ?_
  exact isometricAutRestrict_apply H σ x

theorem continuous_isometricAut_orbit (hD : closure {s : CC | isAlgebraicOverSubfield H s} = Set.univ) (x : CC) :
    @Continuous _ _ (isometricAutKrullTopology H) _ fun σ : isometricAutFixing H => σ.1 x := by
  letI := isometricAutKrullTopology H
  rw [Metric.continuous_iff']
  intro σ0 ε hε
  obtain ⟨y, hyL, hxy⟩ := (dense_relativeAlgebraicClosure H hD).exists_dist_lt x hε
  filter_upwards [Metric.continuous_iff'.1 (orbit_alg H ⟨y, hyL⟩) σ0 ε hε] with σ hσ
  have e1 : dist (σ.1 x) (σ.1 y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, σ.2.1]
  have e2 : dist (σ0.1 y) (σ0.1 x) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, σ0.2.1, norm_sub_rev]
  have hσ' : dist (σ.1 y) (σ0.1 y) < ε := hσ
  refine lt_of_le_of_lt (dist_triangle_max _ (σ.1 y) _) (max_lt (by rw [e1]; exact hxy) ?_)
  exact lt_of_le_of_lt (dist_triangle_max _ (σ0.1 y) _) (max_lt hσ' (by rw [e2]; exact hxy))

end

end AbsoluteGrothendieck.W71.GaussFieldBase
