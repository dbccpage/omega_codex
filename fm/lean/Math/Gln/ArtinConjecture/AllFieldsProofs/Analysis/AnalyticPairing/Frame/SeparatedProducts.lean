import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame.SplitSep
open Matrix
variable {N : ℕ} {R : Type} [CommRing R]

def Sep (φ : Matrix (Fin N) (Fin N) R → Matrix (Fin N) (Fin N) R → R) : Prop :=
  ∃ (n : ℕ) (g h : Fin n → MvPolynomial (Fin N × Fin N) R),
    ∀ A B, φ A B = ∑ t, (g t).eval (fun e => A e.1 e.2) * (h t).eval (fun e => B e.1 e.2)

namespace Sep

theorem of_mul (g h : MvPolynomial (Fin N × Fin N) R) :
    Sep (fun A B => g.eval (fun e => A e.1 e.2) * h.eval (fun e => B e.1 e.2)) :=
  ⟨1, fun _ => g, fun _ => h, fun _ _ => by simp⟩

theorem const (c : R) : Sep (N := N) (fun _ _ => c) :=
  ⟨1, fun _ => MvPolynomial.C c, fun _ => 1, fun _ _ => by simp⟩

theorem add {φ ψ : Matrix (Fin N) (Fin N) R → Matrix (Fin N) (Fin N) R → R} (h₁ : Sep φ) (h₂ : Sep ψ) : Sep (φ + ψ) := by
  obtain ⟨n, g, h, e⟩ := h₁
  obtain ⟨n', g', h', e'⟩ := h₂
  exact ⟨n + n', Fin.append g g', Fin.append h h', fun A B => by simp [e, e', Fin.sum_univ_add]⟩

theorem mul {φ ψ : Matrix (Fin N) (Fin N) R → Matrix (Fin N) (Fin N) R → R} (h₁ : Sep φ) (h₂ : Sep ψ) : Sep (φ * ψ) := by
  obtain ⟨n, g, h, e⟩ := h₁
  obtain ⟨n', g', h', e'⟩ := h₂
  refine ⟨n * n', fun t => g (finProdFinEquiv.symm t).1 * g' (finProdFinEquiv.symm t).2,
    fun t => h (finProdFinEquiv.symm t).1 * h' (finProdFinEquiv.symm t).2, fun A B => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun t => ?_
  simp only [map_mul, Equiv.symm_apply_apply]
  ring

theorem sum {ι : Type} (s : Finset ι) {φ : ι → Matrix (Fin N) (Fin N) R → Matrix (Fin N) (Fin N) R → R}
    (h : ∀ i ∈ s, Sep (φ i)) : Sep (∑ i ∈ s, φ i) :=
  Finset.sum_induction _ Sep (fun _ _ => add) (const 0) h

theorem poly (P : MvPolynomial (Fin N × Fin N) R) : Sep (fun A B => P.eval fun e => (B * A) e.1 e.2) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact const c
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P e hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hP.mul ?_
    have h : (fun A B : Matrix (Fin N) (Fin N) R => (B * A) e.1 e.2) = ∑ l, fun A B => A l e.2 * B e.1 l := by
      funext A B
      simp only [Finset.sum_apply, mul_apply, mul_comm]
    rw [h]
    refine sum _ fun l _ => ?_
    convert of_mul (MvPolynomial.X (l, e.2)) (MvPolynomial.X (e.1, l) : MvPolynomial (Fin N × Fin N) R) using 1
    simp only [MvPolynomial.eval_X]

theorem expand {S : Type} [Fintype S] {φ : S → Matrix (Fin N) (Fin N) R → Matrix (Fin N) (Fin N) R → R} (h : ∀ s, Sep (φ s)) :
    ∃ (n : ℕ) (g g' : Fin n → S → MvPolynomial (Fin N × Fin N) R), ∀ A B : S → Matrix (Fin N) (Fin N) R,
      ∏ s, φ s (A s) (B s) = ∑ t, ∏ s, (g t s).eval (fun e => A s e.1 e.2) * (g' t s).eval (fun e => B s e.1 e.2) := by
  classical
  choose n g g' e using h
  let E := Fintype.equivFin (∀ s, Fin (n s))
  refine ⟨_, fun t s => g s (E.symm t s), fun t s => g' s (E.symm t s), fun A B => ?_⟩
  simp only [e, Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv E _ _ fun t => by simp

end Sep

end ArtinAllFieldsProofs.AnalyticPairing.Frame.SplitSep
