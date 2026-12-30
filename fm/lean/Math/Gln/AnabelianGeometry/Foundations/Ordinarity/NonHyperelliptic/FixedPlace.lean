import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem hyperellipticOddPrimeAutFixesPlace_of_mobius (q : ℕ) (hM : MobiusFixesPlace.{u}) (hB : QuadraticPlaceFibreLeTwo.{u}) : HyperellipticOddPrimeAutFixesPlace.{u} q := by
  intro k F _ _ _ _ _ _ _ _ hF x hx τ p hp hpo hτk hτp hK
  obtain ⟨V, hV⟩ := hM k F hF x hx τ p hp.pos hτk hτp hK
  have hpush : ∀ (W : HPlace k F) (y : F), y ∈ (HPlace.push τ W).1 ↔ τ.σ.symm y ∈ W.1 :=
    fun W y => ValuationSubring.mem_comap
  have hit : ∀ (n : ℕ) (W : HPlace k F) (y : F),
      y ∈ ((HPlace.push τ)^[n] W).1 ↔ (τ.σ.symm : F → F)^[n] y ∈ W.1 := by
    intro n
    induction n with
    | zero => intro W y; rfl
    | succ n ih =>
      intro W y
      rw [Function.iterate_succ_apply', hpush, ih, Function.iterate_succ_apply]
  have hinv : Function.LeftInverse (τ.σ : F → F) (τ.σ.symm : F → F) := fun y => τ.σ.apply_symm_apply y
  have hsp : ∀ y : F, (τ.σ.symm : F → F)^[p] y = y := fun y => by
    have h1 := (hinv.iterate p) y
    rw [hτp] at h1
    exact h1
  have hsymm : ∀ y : F, τ.σ.symm y = (τ.σ : F → F)^[p - 1] y := fun y => by
    have h1 : (τ.σ : F → F)^[p - 1] (τ.σ (τ.σ.symm y)) = (τ.σ : F → F)^[p] (τ.σ.symm y) := by
      rw [← Function.iterate_succ_apply]
      congr 1
      have := hp.pos
      omega
    rw [hτp, RingEquiv.apply_symm_apply] at h1
    exact h1.symm
  have hyp197 : ∀ (n : ℕ) (y : F), y ∈ IntermediateField.adjoin k {x} →
      (τ.σ : F → F)^[n] y ∈ IntermediateField.adjoin k {x} := by
    intro n
    induction n with
    | zero => intro y hy; exact hy
    | succ n ih => intro y hy; rw [Function.iterate_succ_apply']; exact hK _ (ih y hy)
  have hover : ∀ (n : ℕ) (y : F), y ∈ IntermediateField.adjoin k {x} →
      (y ∈ ((HPlace.push τ)^[n] V).1 ↔ y ∈ V.1) := by
    intro n
    induction n with
    | zero => intro y _; rfl
    | succ n ih =>
      intro y hy
      have hy' : τ.σ.symm y ∈ IntermediateField.adjoin k {x} := by
        rw [hsymm]; exact hyp197 _ y hy
      rw [Function.iterate_succ_apply', hpush, ih _ hy', ← hV _ hy', RingEquiv.apply_symm_apply]
  have hpV : (HPlace.push τ)^[p] V = V := by
    apply Subtype.ext
    ext y
    rw [hit, hsp]
  rcases hB k F hF x hx V (HPlace.push τ V) (HPlace.push τ (HPlace.push τ V))
      (fun y hy => (hover 1 y hy).symm) (fun y hy => (hover 2 y hy).symm) with h | h | h
  · exact ⟨V, h.symm⟩
  · obtain ⟨m, hm⟩ := hpo
    have h2 : ∀ j : ℕ, (HPlace.push τ)^[2 * j] V = V := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [show 2 * (j + 1) = 2 + 2 * j by ring, Function.iterate_add_apply, ih]
        exact h.symm
    refine ⟨V, ?_⟩
    have h3 := hpV
    rw [hm, show 2 * m + 1 = 1 + 2 * m by ring, Function.iterate_add_apply, h2 m] at h3
    exact h3
  · exact ⟨V, HPlace.push_injective τ h.symm⟩

end O
end PadicSections
