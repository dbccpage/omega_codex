import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LineRemoval

noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Main Fibres
open Grand.Limit (Divisors)

variable {P : Type} [Divisors P] {G : Given} (C : Choices G) [C.HasGrids]

abbrev level (f : P → P) (q : P × ℝ) : P × ℝ := (f q.1, 0)

theorem pulls_level {f : P → P} (h : Exact.Pulls f) : Exact.Pulls (level f) := (h.comp .fst).line (zero_mem _)

theorem majorant_line (q : P × ℝ) : Grand.Limit.majorant q = Grand.Limit.majorant q.1 + |q.2| := rfl

theorem isMiddle_shortWing (a) : IsMiddle (C.shortWing a) (level id) :=
  ⟨pulls_level fun _ => id, fun _ => rfl, by simp, by simp, funext fun q => by simp [majorant_line]⟩

theorem isMiddle_level_level (a) : IsMiddle (C.oneFactorWithLines a) (level (level id)) :=
  ⟨pulls_level (pulls_level fun _ => id), fun _ => rfl, by simp, by simp, funext fun q => by simp [majorant_line]; ring⟩

theorem isMiddle_shortWings (a) : IsMiddle (C.shortWings a) (level (level (level id))) :=
  ⟨pulls_level (pulls_level (pulls_level fun _ => id)), fun _ => rfl, List.forall_mem_cons.2 ⟨fun _ => rfl, List.forall_mem_singleton.2 fun _ => rfl⟩, by simp,
    funext fun q => by simp [majorant_line]; ring⟩

theorem isMiddle_wings (a) : IsMiddle (C.wings a) (level (level (level (level id)))) :=
  ⟨pulls_level (pulls_level (pulls_level (pulls_level fun _ => id))), fun _ => rfl, List.forall_mem_cons.2 ⟨fun _ => rfl, List.forall_mem_singleton.2 fun _ => rfl⟩, by simp,
    funext fun q => by simp [majorant_line]; ring⟩

variable (G) in
def OnFour (p : ∀ ⦃C : Choices G⦄ ⦃P : Type⦄ [Divisors P] ⦃d : ℕ⦄ [NeZero d] ⦃X : Summit.Model P d⦄, FactorWithLines C.pr C.total X → (P → P) → Prop) : Prop :=
  ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], (∀ a, p (C.shortWing a) (level id) ∧ p (C.oneFactorWithLines a) (level (level id))) ∧
    ∀ a, p (C.shortWings a) (level (level (level id))) ∧ p (C.wings a) (level (level (level (level id))))

end FormsAsCovers.Summit.Far.Short
