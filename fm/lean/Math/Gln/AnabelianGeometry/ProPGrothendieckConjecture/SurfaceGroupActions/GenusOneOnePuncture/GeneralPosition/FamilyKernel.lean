import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.TraceIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
theorem le_KF : MarkedFamilyOperatorStatement := by
  intro p _ X σ n _ _ _ _ ρ f M ν T nt cm o fi w w'
  obtain ⟨Ψ, r, τ, a, b, c⟩ := trace_snd_eq_neg_of_chi_equivariant unipotent_an_holds unipotent_rp_holds unipotent_kb_holds unipotent_kx_holds f M.cen nt cm o fi w w'
  have e := c M.u (.ofAdd 1) M.con.1 M.lop.2
  rw [M.lop.1, ← ring_inverse_map_eq_map_inv, ← (a _).1, show τ (rel _ _) = 1 by simp [rel, map_list_prod, List.map_ofFn, Function.comp_def], toAdd_one, neg_zero] at e
  simp only [rel, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, ← ring_inverse_map_eq_map_inv, b, (a _).2] at e
  exact e
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
