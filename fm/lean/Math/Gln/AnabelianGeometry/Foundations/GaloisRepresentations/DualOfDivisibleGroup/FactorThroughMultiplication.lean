import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Statement

noncomputable section

namespace PadicSections
namespace G

theorem exists_pow_nsmul_eq_of_divisible {X : Type} [AddCommGroup X] {l : ℕ} (hs : ∀ x : X, ∃ y : X, l • y = x) :
    ∀ c : ℕ, ∀ x : X, ∃ y : X, (l ^ c) • y = x := by
  intro c
  induction c with
  | zero => intro x; exact ⟨x, by simp⟩
  | succ c ih =>
    intro x
    obtain ⟨y, hy⟩ := hs x
    obtain ⟨z, hz⟩ := ih y
    exact ⟨z, by rw [pow_succ', ← smul_smul, hz, hy]⟩

theorem exists_factor_nsmul_of_vanishing_on_torsion {X : Type} [AddCommGroup X] (n : ℕ) (hs : ∀ x : X, ∃ y : X, n • y = x)
    (f : X →+ X) (hf : ∀ x, n • x = 0 → f x = 0) : ∃ C : X →+ X, ∀ x, f x = C (n • x) := by
  choose s hs' using hs
  have key : ∀ x y : X, n • x = n • y → f x = f y := by
    intro x y h
    have : f (x - y) = 0 := hf _ (by rw [nsmul_sub, h, sub_self])
    rw [map_sub, sub_eq_zero] at this
    exact this
  refine ⟨AddMonoidHom.mk' (fun y => f (s y)) ?_, ?_⟩
  · intro a b
    rw [← map_add]
    apply key
    rw [hs', nsmul_add, hs', hs']
  · intro x
    show f x = f (s (n • x))
    apply key
    rw [hs']

theorem padicQuotientInt_exists_prime_nsmul_eq (l : ℕ) [Fact l.Prime] : ∀ x : PadicQuotientInt l, ∃ y : PadicQuotientInt l, l • y = x := by
  intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨Submodule.Quotient.mk (z / (l : ℚ_[l])), ?_⟩
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  have hl : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rw [nsmul_eq_mul]
  field_simp

end G
end PadicSections
