import Gln.GaussianModel.Cohomology.Variety.Ample
import Gln.GaussianModel.Cohomology.Window.Main

namespace GaussianCohomology.State
open RamanujanBound Variety Window

theorem exists_long {k : Type} [Field k] (X : Variety k) [X.Projective] [X.IsSmooth] : ∃ (r n : ℕ) (_ : NeZero r) (S : X.System (Fin (r + 1))),
    X.VeryAmple S.deg ∧ Submodule.span k (.range S.val) = X.deg S.deg ∧ Long S n ∧ 0 < n := by
  obtain ⟨h, v⟩ := X.exists_veryAmple
  obtain ⟨r, s, e⟩ := X.exists_span_deg h
  obtain ⟨s, e⟩ : ∃ s : Fin (r + 1 + 1) → X.A, Submodule.span k (.range s) = X.deg h := ⟨Fin.cons 0 (Fin.cons 0 s), by simpa⟩
  let S : X.System _ := ⟨h, s, fun i => e ▸ Submodule.subset_span ⟨i, rfl⟩, by
    simpa only [← e, Ideal.span, Submodule.span_span_of_tower] using generated_iff.1 v.generated⟩
  obtain ⟨n, l⟩ := ((eventually_long (S := S) v e).and (Filter.eventually_gt_atTop 0)).exists
  exact ⟨_, n, inferInstance, S, v, e, l⟩

end GaussianCohomology.State
