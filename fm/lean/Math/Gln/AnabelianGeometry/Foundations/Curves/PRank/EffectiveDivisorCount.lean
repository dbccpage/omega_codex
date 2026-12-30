import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.ClassNumberTransfer

namespace PadicSections
namespace G
open PadicSections.K AbsoluteGrothendieck.ClassGroupPTorsion

theorem deg_equivMapDomain {X X' : Type} (e : X ≃ X') (E : X →₀ ℤ) :
    dg (Finsupp.equivMapDomain e E) = dg E := by
  unfold dg
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem equivMapDomain_mem_eff {X X' : Type} (τ : Equiv.Perm X) (τ' : Equiv.Perm X') (e : X ≃ X')
    (he : ∀ x, e (τ x) = τ' (e x)) (n : ℕ) {E : X →₀ ℤ} (hE : E ∈ Eff τ n) :
    Finsupp.equivMapDomain e E ∈ Eff τ' n := by
  obtain ⟨h0, hi, hd⟩ := hE
  refine ⟨?_, ?_, ?_⟩
  · intro y
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivMapDomain_apply]
    exact h0 (e.symm y)
  · intro y
    simp only [Finsupp.equivMapDomain_apply]
    have : e.symm (τ' y) = τ (e.symm y) := by
      apply e.injective; rw [he]; simp
    rw [this, hi]
  · rw [deg_equivMapDomain, hd]

theorem perm_pow_semiconj_of_semiconj {X X' : Type} (τ : Equiv.Perm X) (τ' : Equiv.Perm X') (e : X ≃ X')
    (he : ∀ x, e (τ x) = τ' (e x)) (r : ℕ) : ∀ x, e ((τ ^ r) x) = (τ' ^ r) (e x) := by
  induction r with
  | zero => intro x; simp
  | succ r ih => intro x; rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, he]

theorem ncard_eff_eq_of_semiconj {X X' : Type} (τ : Equiv.Perm X) (τ' : Equiv.Perm X') (e : X ≃ X')
    (he : ∀ x, e (τ x) = τ' (e x)) (n : ℕ) : (Eff τ' n).ncard = (Eff τ n).ncard := by
  have hs : ∀ y, e.symm (τ' y) = τ (e.symm y) := by
    intro y; apply e.injective; rw [he]; simp
  symm
  refine Set.ncard_congr (fun E _ => Finsupp.equivMapDomain e E) (fun E hE => equivMapDomain_mem_eff τ τ' e he n hE)
    ?_ ?_
  · intro a b _ _ h
    ext x
    have := congrArg (fun F : X' →₀ ℤ => F (e x)) h
    simpa [Finsupp.equivMapDomain_apply] using this
  · intro E' hE'
    refine ⟨Finsupp.equivMapDomain e.symm E', equivMapDomain_mem_eff τ' τ e.symm hs n hE', ?_⟩
    ext y; simp [Finsupp.equivMapDomain_apply]

end G
end PadicSections
