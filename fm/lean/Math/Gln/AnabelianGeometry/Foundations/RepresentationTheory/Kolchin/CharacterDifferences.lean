import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Statement
import Mathlib

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open BigOperators

theorem univ_fin_succ_eq_insert_image (r : ℕ) :
    (Finset.univ : Finset (Fin (r+1))) = insert 0 (Finset.univ.image Fin.succ) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem sum_finset_fin_succ_split {R : Type} [AddCommMonoid R] (r : ℕ) (g : Finset (Fin (r+1)) → R) :
    ∑ S : Finset (Fin (r+1)), g S =
      ∑ T : Finset (Fin r), g (T.image Fin.succ) +
      ∑ T : Finset (Fin r), g (insert 0 (T.image Fin.succ)) := by
  have h0 : (0 : Fin (r+1)) ∉ Finset.univ.image Fin.succ := by simp
  rw [← Finset.powerset_univ, univ_fin_succ_eq_insert_image, Finset.sum_powerset_insert h0, Finset.powerset_image,
    Finset.sum_image, Finset.sum_image, Finset.powerset_univ]
  · intro a _ b _ hab; exact Finset.image_injective (Fin.succ_injective r) hab
  · intro a _ b _ hab; exact Finset.image_injective (Fin.succ_injective r) hab

theorem diffLin_holds : DiffLin := by
  intro A R ι _ _ r
  induction r with
  | zero => intro h s c f x; rfl
  | succ r ih =>
    intro h s c f x
    simp only [iterDiff]
    rw [ih, ih, ← Finset.sum_sub_distrib]
    simp only [mul_sub]

theorem diffChar_holds : DiffChar := by
  intro A R _ _ r
  induction r with
  | zero => intro h ψ x; simp [iterDiff]
  | succ r ih =>
    intro h ψ x
    simp only [iterDiff]
    rw [ih, ih, Fin.prod_univ_succ, AddChar.map_add_eq_mul]
    ring

theorem diffSum_holds : DiffSum := by
  intro A R _ _ r
  induction r with
  | zero =>
    intro h f x
    simp [iterDiff]
    rw [Subsingleton.elim (default : Finset (Fin 0)) ∅]
    simp
  | succ r ih =>
    intro h f x
    simp only [iterDiff]
    rw [ih, ih, sum_finset_fin_succ_split]
    have h0 : ∀ T : Finset (Fin r), (0 : Fin (r+1)) ∉ T.image Fin.succ := by
      intro T; simp [Fin.succ_ne_zero]
    simp only [Finset.card_image_of_injective _ (Fin.succ_injective r),
      Finset.sum_image (fun a _ b _ hab => Fin.succ_injective r hab),
      Finset.card_insert_of_notMem (h0 _), Finset.sum_insert (h0 _)]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro T _
      have hc : T.card ≤ r := by simpa using T.card_le_univ
      rw [Nat.succ_sub hc, pow_succ]
      ring
    · apply Finset.sum_congr rfl
      intro T _
      rw [Nat.add_sub_add_right, add_assoc]

end FunctionFieldLFunctionRoots
end G
end PadicSections
