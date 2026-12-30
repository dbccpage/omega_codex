import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.FinitenessHypotheses

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem OFin_key {p n : ℕ} {k F : Type} [Field k] [Field F] [Algebra k F]
    (hJ : ExactFormBihomogeneousLocus k F p) {B D G : HDiv k F} (hG : G = B - (n : ℤ) • D) {N : ℕ}
    (b : Module.Basis (Fin N) k (LSp G)) (i : ℕ) (hpi : p * i / n < p)
    (hGG : HasInjectiveFrobeniusMember p n B i D) :
    ∃ h : MvPolynomial (Fin N ⊕ Fin 1) k,
      (∃ s : Fin N → k, MvPolynomial.eval (Sum.elim s (fun _ => 1)) h ≠ 0) ∧
      ∀ (x : Fin N → k) (E : HDiv k F), LinearSystemMember (fun j => (b j : F)) x ≠ 0 →
        IsDivOf k F (LinearSystemMember (fun j => (b j : F)) x) E →
        MvPolynomial.eval (Sum.elim x (fun _ => 1)) h ≠ 0 →
        ¬ HasExactFormDivisorGe (((p * i : ℕ) : ℤ) • D + ((p * i / n : ℕ) : ℤ) • (E + G) -
          ((p * i / n + 1 : ℕ) : ℤ) • B) := by
  classical
  obtain ⟨A, hA0, ⟨f, hf0, hfE⟩, hno⟩ := hGG
  obtain ⟨HH, -, hHH⟩ := hJ (((p * i : ℕ) : ℤ) • D + ((p * i / n : ℕ) : ℤ) • G -
    ((p * i / n + 1 : ℕ) : ℤ) • B) (p * i / n) hpi N 1 (fun j => (b j : F)) (fun _ => 1)
  have hX : ∀ E : HDiv k F, (((p * i : ℕ) : ℤ) • D + ((p * i / n : ℕ) : ℤ) • G -
      ((p * i / n + 1 : ℕ) : ℤ) • B) + ((p * i / n : ℕ) : ℤ) • E -
      ((p * i / n + 1 : ℕ) : ℤ) • (0 : HDiv k F) =
      ((p * i : ℕ) : ℤ) • D + ((p * i / n : ℕ) : ℤ) • (E + G) -
        ((p * i / n + 1 : ℕ) : ℤ) • B := by
    intro E
    rw [smul_zero, sub_zero, smul_add]
    abel
  have hAE : A = (A - B + (n : ℤ) • D) + G := by rw [hG]; abel
  have hfL : f ∈ LSp G := mem_riemannRochSpace_of_isDivOf_add_nonneg hfE (by rw [← hAE]; exact hA0)
  obtain ⟨s, hs⟩ : ∃ s : Fin N → k, LinearSystemMember (fun j => (b j : F)) s = f :=
    ⟨b.repr ⟨f, hfL⟩, by rw [← coe_sum_smul_basis_eq_JLin b, b.sum_repr]⟩
  have h1 : ¬ ∀ h ∈ HH, MvPolynomial.eval (Sum.elim s (fun _ => 1)) h = 0 := by
    rw [← hHH s (fun _ => 1) _ 0 (by rw [hs]; exact hf0) (by rw [JLin_one_one]; exact one_ne_zero)
      (by rw [hs]; exact hfE) (by rw [JLin_one_one]; exact isDivOf_one_zero₅), hX, ← hAE]
    exact hno
  push Not at h1
  obtain ⟨h, hh, hne⟩ := h1
  refine ⟨h, ⟨s, hne⟩, fun x E hx hE hev => ?_⟩
  rw [← hX, hHH x (fun _ => 1) E 0 hx (by rw [JLin_one_one]; exact one_ne_zero) hE
    (by rw [JLin_one_one]; exact isDivOf_one_zero₅)]
  exact fun hall => hev (hall h hh)

end G
end PadicSections
end
