import Gln.GaussianModel.Cohomology.Field.Saturated

namespace Arakelov.Theta
open Filter Topology GaussianCohomology GaussianFoundations.Laurent

class Solvable (R : Type) [OpField R] : Prop where
  out {ι J : Type} [Fintype ι] [Countable J] (a b : J → ι → R) (c : J → R) :
    (∀ s : Finset J, ∀ ε > 0, ∃ x : ι → R, ∀ j ∈ s, ‖-c j + ∑ i, a j i * x i * b j i‖ ≤ ε) → ∃ x : ι → R, ∀ j, ∑ i, a j i * x i * b j i = c j

instance {R : Type} [OpField R] [Saturated R] : Solvable R := ⟨fun {ι} _ _ _ a b c h => by
  classical
  obtain ⟨x, -, z⟩ := Saturated.exists_solution (t := fun j (x : ι → R) => -c j + ∑ i, a j i * x i * b j i) (S := fun _ => .univ) (a := 0) (b := 0)
    (fun j => .add (.const _) (Finset.univ.induction_on (motive := fun s => IsTerm fun x : ι → R => ∑ i ∈ s, a j i * x i * b j i) (.const 0) fun i s n h => by
      simp only [Finset.sum_insert n]; exact .add (.mul (.mul (.const _) (.var i)) (.const _)) h)) fun s ε p =>
    (h s ε p).imp fun _ l => ⟨fun _ => OpField.lies _, fun j m => ⟨le_trans (by simp [p.le]) (norm_nonneg _), by simpa using l j m⟩⟩
  exact ⟨x, fun j => (neg_add_eq_zero.1 (norm_le_zero_iff.1 (z j).2)).symm⟩⟩

end Arakelov.Theta
