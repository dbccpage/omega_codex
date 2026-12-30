import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Evaluation

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

open Classical in
theorem sum_single_const_apply {P : Finset (HPlace k F)} {c : ℤ} (Q : HPlace k F) :
    (∑ Q' ∈ P, Finsupp.single Q' c) Q = if Q ∈ P then c else 0 := by
  classical
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  exact Finset.sum_ite_eq' P Q (fun _ => c)

theorem deg_sum_single_const (hF : IsFunField k F) (P : Finset (HPlace k F)) (c : ℤ) :
    HDiv.deg (∑ Q' ∈ P, Finsupp.single Q' c) = c * P.card := by
  have := map_sum (degHom k F) (fun Q' => Finsupp.single Q' c) P
  change HDiv.deg (∑ Q' ∈ P, Finsupp.single Q' c) = ∑ Q' ∈ P, HDiv.deg (Finsupp.single Q' c) at this
  rw [this]
  have h1 : ∀ Q' : HPlace k F, HDiv.deg (Finsupp.single Q' c) = c := fun Q' => by
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), PadicSections.V.CPDeg1_main k F hF Q']
    simp
  simp only [h1, Finset.sum_const, nsmul_eq_mul]
  ring

theorem mem_place_of_mem_adjoin (Q : HPlace k F) (s : Set F) (hs : ∀ x ∈ s, x ∈ Q.1) :
    ∀ a ∈ Algebra.adjoin k s, a ∈ Q.1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap c => exact Q.2.1 c
  | add x y _ _ hx hy => exact Q.1.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact Q.1.mul_mem _ _ hx hy

end G
end PadicSections

end
