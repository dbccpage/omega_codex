import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ModulesAtPoints.SubfieldModels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ModulesAtPoints.DiscModels

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent
noncomputable section

theorem pointFamilyModulesExist_holds (p : ℕ) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] (μ0 : ℝ) (m k r : ℕ) : PointFamilyModulesExist p CC μ0 m k r := by
  intro S W hC hL
  have hfr : ∀ z, ∃ b c, W.toTw0.Frame z b c := fun z => by
    haveI : CharZero (W.fd z).Ψ := charZero_of_injective_algebraMap (algebraMap CC _).injective
    exact exists_frame_of_idempotent_of_trace _ (pointMatrix_idempotent_mul_self W.toTw0 z) (trace_pointMatrix_idempotent W.toTw0 z)
  choose b c hf using hfr
  choose AT hT using exists_edge_matrix_gauge W hC b c hf
  choose AD hD using exists_disc_matrix_gauge W hL b c hf
  choose AP hP hs using fun z => exists_subfield_model_gauge_and_sym W.toTw1 hC z (b z) (c z) (hf z)
  choose sP hsP using hs
  choose sD hsD using fun z => exists_sym_of_frame W.toTw0 hC z (b z) (c z) (hf z)
  exact ⟨{ toTw2 := W, b := b, c := c, frame := hf, AT := AT, AT_g := hT, AD := AD, AD_g := hD, AP := AP,
           AP_g := hP, sP := sP, symmetry_tau := hsP, sD := sD, sD_τ := hsD }, rfl⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
