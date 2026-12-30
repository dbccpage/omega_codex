import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part06
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
open PadicSections.GrothendieckTeichmullerTheory.X PadicSections.GrothendieckTeichmullerTheory.Y

theorem natDegree_le_and_ne_zero_of_mem_fo {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (hd : 0 < d) (h : SurfaceForm₂ K)
    (hh : h ∈ D.SurfaceFormSet) : h.2.2.natDegree ≤ d ∧ (h.1 = 0 → h.2.1 = 0 → h.2.2 ≠ 0) := by
  rcases hh with (⟨s, rfl⟩ | ⟨g, rfl⟩) | ⟨l, rfl⟩
  · simp only [ClosedPlaneData.g0, Option.elim, Prod.snd_sub]
    exact ⟨(natDegree_X_sub_C_le _).trans hd, fun _ _ => X_sub_C_ne_zero _⟩
  · simp only [ClosedPlaneData.g1, Option.elim, Prod.snd_sub, Prod.fst_sub, zero_sub, natDegree_neg, sub_zero]
    exact ⟨D.deg.1 g.1 g.2, fun _ h1 => absurd h1 one_ne_zero⟩
  · simp only [ClosedPlaneData.g2, Option.elim, Prod.snd_sub, Prod.fst_sub, zero_sub, natDegree_neg, sub_zero]
    exact ⟨D.deg.2 l.1 l.2, fun h1 => absurd h1 one_ne_zero⟩

theorem assemblyEvaluation_holds : EVf := by
  intro K _ ι d f hd _ _ _ _ D x
  have hfin : D.SurfaceFormSet.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let κ : SurfaceForm₂ K → ℂ := fun h => -((formShiftedPolyPart ι d x h).coeff d) / (ι h.1 * ι x + ι h.2.1)
  refine ⟨(hfin.toFinset.image κ).filter (· ≠ 0), by simp, ?_⟩
  intro θ R hθ
  have ev := (Filter.eventually_all_finite hfin).mpr (fun h hh =>
    eventually_eval_add_monomial_linear_ne_zero d (formShiftedPolyPart ι d x h) (ι h.1) (ι h.1 * ι x + ι h.2.1)
      (natDegree_formShiftedPolyPart_le ι d x h hd (natDegree_le_and_ne_zero_of_mem_fo D hd h hh).1) (formShiftedPolyPart_ne_zero ι d x h (natDegree_le_and_ne_zero_of_mem_fo D hd h hh).2) θ R hθ)
  filter_upwards [ev] with w hw k hk hR hK h hh
  rw [fv_shift_eq_formShiftedPolyPart_add]
  refine hw h hh k hk hR (fun hne => hK _ ?_)
  rw [Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨h, hfin.mem_toFinset.mpr hh, rfl⟩, hne⟩
end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
