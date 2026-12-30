import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion

theorem abstractClassNumberFormula_of_zetaRoots (hZ : ZetaRootsFromDivisorCounts) : AbstractClassNumberFormula := by
  intro X τ P0 Pr Q g ax l _
  have h0' : ∀ r : ℕ, (τ ^ r) P0 = P0 := fun r =>
    Equiv.Perm.pow_apply_eq_self_of_apply_eq_self ax.fix0 r
  have hfix' : ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, 1 ≤ m → {x : X | ((τ ^ r) ^ m) x = x}.Finite :=
    fun r hr m hm => by rw [← pow_mul]; exact ax.fin _ (Nat.mul_pos hr hm)
  have hQ : ∀ r : ℕ, 1 ≤ r → 2 ≤ Q ^ r := fun r hr =>
    Nat.one_lt_pow (by omega) ax.two_le
  have hcnt := fun r (hr : 1 ≤ r) => mul_ncard_effective_eq_sum newton_eulerProductLogDeriv_holds (τ ^ r) ℚ (hfix' r hr)
  have hcls := fun r (hr : 1 ≤ r) =>
    classesOnLine_holds₂ X (τ ^ r) P0 Pr (Q ^ r) g (hQ r hr) (h0' r) ax.degree_principal (hcnt r hr).1 (ax.cnt r hr)
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := hZ l Q g (fun r n => (Eff (τ ^ r) n).ncard)
    (fun m => ({x : X | (τ ^ m) x = x}.ncard : ℤ)) (fun r => Nat.card (InvariantDegreeZeroClasses (τ ^ r) Pr)) ax.two_le
    (fun r hr => ⟨by exact_mod_cast (hcnt r hr).2.1, fun n => by
      have h := (hcnt r hr).2.2 n
      simp only [← pow_mul] at h
      exact_mod_cast h⟩)
    (fun r hr n hn => by
      have h := ((hcls r hr).2 n hn).1
      push_cast at h
      exact h)
    (fun hg r hr => ax.cntK hg r hr)
  exact ⟨s, hs1, hs2, hs3, fun r hr => ⟨(hcls r hr).1, hs4 r hr⟩⟩

end K
end PadicSections
