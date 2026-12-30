import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Polarisation
import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.SecondOrderJets
import Gln.GaussianModel.ArthurParameters.Degeneration.Specialisation.Main

namespace ArthurParameters.Cut.Carrier
open RamanujanBound Variety Filter Model
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective] [X.Integral] [IsDomain X.A] {Γ : Type} [Group Γ] {C : X.Covering Γ}
  [C.Smooth] {T : Bool → Cone k} (𝒦 : Carrier C T)

theorem degenerates (p : ℕ) [h : Fact p.Prime] [CharP k p] (z : (T false).Detector) : 𝒦.Degenerates z := by
  have : Fact (ringChar k).Prime := ringChar.eq k p ▸ h
  refine ⟨fun c => (Chart.dim_pt _ (Cone.mem_core.2 ((T false).memIdealOfMemInvariantSubvarieties z.mem))).le, fun A e w H => Eventually.frequently ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_gt_atTop (𝒦.reach i), eventually_all.2 fun i => eventually_forall_ge_atTop.2 (𝒦.eventually_jets i 0 1)] with N big jets
  let D : 𝒦.Depths := ⟨A, N, e, w, (H · |>.1), (H · |>.2.1), (H · |>.2.2), big⟩
  have := D.eventually_polarised fun i => by
    simpa only [zero_add] using jets i D.P (Nat.le_of_dvd D.P_pos (dvd_mul_right ..)) (fun _ => 1) fun c => map_zero (𝒦.chart c).deg ▸ SetLike.one_mem_graded _
  obtain ⟨R, _, good, h⟩ := (eventually_full.and (eventually_good.and (this.and (eventually_all.2 fun c => eventually_detects c z)))).exists
  exact ⟨R.rees, good, R.nonempty_special good, h⟩

end ArthurParameters.Cut.Carrier
