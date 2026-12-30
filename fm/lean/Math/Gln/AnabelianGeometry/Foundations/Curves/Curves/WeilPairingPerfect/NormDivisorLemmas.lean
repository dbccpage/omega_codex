import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.RootDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Fibres
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.FreeAction

namespace PadicSections
namespace K

open B V

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] {l : ℕ} {f : F}

theorem ClPerfDivN_sum [FiniteDimensional F F'] (c : ClPerf_Cov k F F' l f) (P : HPlace k F)
    (W : HPlace k F')
    (hfree : ∀ τ τ' : F' ≃ₐ[F] F', HPlace.push (ConstantPreservingAut₄ (k := k) τ) W =
      HPlace.push (ConstantPreservingAut₄ (k := k) τ') W → τ = τ')
    (exists_place_above₆ : ∀ P' : HPlace k F', c.res P' = P ↔ ∃ τ : F' ≃ₐ[F] F', P' = HPlace.push (ConstantPreservingAut₄ τ) W)
    (E : HDiv k F') : c.push E P = ∑ τ : F' ≃ₐ[F] F', E (HPlace.push (ConstantPreservingAut₄ (k := k) τ) W) := by
  classical
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E1 E2 h1 h2 => rw [map_add, Finsupp.add_apply, h1, h2, ← Finset.sum_add_distrib]; rfl
  | single P' m =>
    simp only [ClPerf_Cov.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      Finsupp.single_apply]
    by_cases hP : c.res P' = P
    · rw [if_pos hP]
      obtain ⟨τ0, rfl⟩ := (exists_place_above₆ P').1 hP
      rw [Finset.sum_eq_single τ0]
      · rw [if_pos rfl]
      · intro τ _ hτ
        rw [if_neg]
        intro h
        exact hτ (hfree τ τ0 h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hP]
      symm
      apply Finset.sum_eq_zero
      intro τ _
      rw [if_neg]
      rintro rfl
      exact hP ((exists_place_above₆ _).2 ⟨τ, rfl⟩)

theorem ClPerfDivN_prod (E : HDiv k F') (h : F') (hE : IsDivOf k F' h E)
    (s : Finset (F' ≃ₐ[F] F')) :
    IsDivOf k F' (∏ τ ∈ s, τ h) (∑ τ ∈ s, HDiv.push (ConstantPreservingAut₄ (k := k) τ) E) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro V t _; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isDivOf_mul_add₄ (isDivOf_push₆ (ConstantPreservingAut₄ a) hE) ih

theorem zpow_exponent_inj_of_ne_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (h0 : a ≠ 0)
    (h1 : a ≠ 1) (m m' : ℤ) (h : a ^ m = a ^ m') : m = m' := by
  have h3 : a ^ (m - m') = 1 := by rw [zpow_sub₀ h0, h, div_self (zpow_ne_zero _ h0)]
  rw [zpow_eq_one_iff_right₀ zero_le h1] at h3
  linarith

end K
end PadicSections
