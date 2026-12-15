import Mathlib.GroupTheory.FreeGroup.Basic
variable {A : Type*} {G : Type*} [Group G]

def evaluate_free_word (phi : A → G) : FreeGroup A →* G :=
  FreeGroup.lift phi

theorem evaluate_free_word_generator (phi : A → G) (a : A) :
    evaluate_free_word phi (FreeGroup.of a) = phi a := by
  simp [evaluate_free_word]
