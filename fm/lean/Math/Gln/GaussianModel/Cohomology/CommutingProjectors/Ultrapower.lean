import Gln.GaussianModel.Cohomology.CommutingProjectors.Defs
import Gln.GaussianModel.Cohomology.Complexes.Limit.Main
import Gln.GaussianModel.Cohomology.State.Main
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Filter Topology
variable {k ι R L : Type} [Field k] [OpField R] [Algebra k R] [OpField L] [Algebra k L] {X : Variety k} [X.Projective] [X.IsSmooth]

namespace Spin
variable {F : ι → Type} [∀ i, OpField (F i)] [∀ i, Algebra k (F i)] {U : Ultrafilter ι} {π : (∀ i, F i) →ₐ[k] L} [IsFieldUltra U π]

theorem lim_dot {x x'} {y y' : ClassSpace X L} (h : Lim U π x y) (h' : Lim U π x' y') : Tendsto (fun i => x i ⬝ x' i) U (𝓝 (y ⬝ y')) := by
  simpa only [dot_def] using (h.mul h').chi

theorem lim_comp {x x'} {y y' : CorrespondenceSpace X X L} (h : Lim U π x y) (h' : Lim U π x' y') : Lim U π (fun i => x i ⊚ x' i) (y ⊚ y') := by
  simp only [CorrespondenceSpace.comp_def]; exact ((h.pull _).mul (h'.pull _)).push _

omit [X.IsSmooth] in
theorem lim_const (x : ClassSpace X R) : Lim (hyperfilter ℕ) (ultraMk k R (hyperfilter ℕ)) (fun _ => x) (ClassSpace.map (toSat k R).alg x) := by
  simpa using Lim.const (U := hyperfilter ℕ) (π := ultraMk k R _) (fun _ => .id k R) (toSat k R).alg (fun _ => rfl) x

theorem app_sat [Infinite k] [IsHard (lin R)] {e : CorrespondenceSpace X X R} (z : ∀ x, app e x = 0) (y) : app (ClassSpace.map (toSat k R).alg e) y = 0 := eq_zero_of_chi fun y' => by
  obtain ⟨_, -, H⟩ := ClassSpace.exists_family X
  obtain ⟨x, h, -⟩ := H (hyperfilter ℕ) (ultraMk k R _) y
  obtain ⟨x', h', -⟩ := H (hyperfilter ℕ) (ultraMk k R _) y'
  simpa [dot_box, z, ← dot_def, eq_comm] using lim_dot (lim_const e) (h.cross h')

end Spin
open Spin

protected theorem IsCov.sat {c : CorrespondenceSpace X X R} (h : IsCov c) : IsCov (ClassSpace.map (toSat k R).alg c) := by
  obtain ⟨C, p, h⟩ := h
  obtain ⟨D, _, d⟩ := ClassSpace.exists_lim X
  refine ⟨C * D ^ 2, by positivity, fun G M s => ?_⟩
  obtain ⟨_, -, H⟩ := ClassSpace.exists_family (X.prod X)
  obtain ⟨g, lim, -⟩ := H (hyperfilter ℕ) (ultraMk k R _) G
  have pM := s.nonneg
  rw [mul_assoc]
  refine ge_of_tendsto (x := 𝓝[>] (D ^ 2 * M)) (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const_mul C).tendsto _)) <| eventually_nhdsWithin_of_forall fun N (l : _ < N) =>
    le_of_tendsto (lim_dot (lim_const c) lim) (.mono ?_ fun i => h (g i) N)
  have ex i : ∃ (E : Ext k R) (w : ClassSpace X E), ‖w‖ ≤ 1 ∧ (ClassSpace.map E.emb.alg (g i) ⬝ (w ⊠ w) ≤ N → SquaresLE (g i) N) := by
    by_contra! n
    exact (n ⟨.id k R⟩ 0 (by simp)).2 fun L _ _ φ w l => (n ⟨φ⟩ w l).1
  choose E w small best using ex
  obtain ⟨v, lim', le⟩ := d (hyperfilter ℕ) (FieldProd.lim k (E ·) (hyperfilter ℕ)) w 1 small
  refine ((lim_dot (lim.map (E · |>.emb.alg) (FieldProd.ofPower _ (E · |>.emb)).alg (by simp)) (lim'.cross lim')).eventually_le_const ?_).mono best
  grw [s.le, le]; linarith

end GaussianCohomology
