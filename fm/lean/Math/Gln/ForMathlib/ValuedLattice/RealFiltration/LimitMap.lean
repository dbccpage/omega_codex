import Gln.ForMathlib.CatZeroCone.Ultralimit
import Gln.ForMathlib.ValuedLattice.RealFiltration.Map

open Filter Topology EuclideanCone EuclideanCone.Ultralimit
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {I : Type*} {𝒰 : Ultrafilter I}

namespace MetricLatticeHom

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
  (f : MetricLatticeHom L L') (ξ η : Ultralimit 𝒰 fun _ => RealFiltration L)
      {x : I → RealFiltration L}

def mapUltralimit :
    Ultralimit 𝒰 fun _ => RealFiltration L' := ξ.map fun _ => RealFiltration.map f

variable {ξ} in
theorem represents_mapUltralimit (hx : Represents x ξ) :
    Represents (fun i => (x i).map f) (mapUltralimit f ξ) :=
  hx.map (fun _ => RealFiltration.lipschitzWith_map f) fun _ => RealFiltration.map_zero f

@[simp] theorem norm_mapUltralimit : ‖mapUltralimit f ξ‖ = ‖ξ‖ :=
  tendsto_nhds_unique (represents_mapUltralimit f ξ.represents_out).tendsto_norm <| by
    simpa only [RealFiltration.norm_map] using ξ.represents_out.tendsto_norm

theorem dist_mapUltralimit_le : dist (mapUltralimit f ξ) (mapUltralimit f η) ≤ dist ξ η := by
  simpa using! (lipschitzWith_map (fun _ => RealFiltration.lipschitzWith_map f)
    fun _ => RealFiltration.map_zero f).dist_le_mul ξ η

theorem mapUltralimit_smul (t : ℝ≥0) : mapUltralimit f (t • ξ) = t • mapUltralimit f ξ :=
  IsNormPreservingContraction.map_smul ⟨f.norm_mapUltralimit, f.dist_mapUltralimit_le⟩ ..

theorem inner_le_inner_mapUltralimit : ⟪ξ, η⟫ ≤ ⟪mapUltralimit f ξ, mapUltralimit f η⟫ :=
  IsNormPreservingContraction.inner_le_inner_map ⟨f.norm_mapUltralimit, f.dist_mapUltralimit_le⟩ ..

end MetricLatticeHom
