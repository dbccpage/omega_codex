import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.ChainStatement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Conjugation

noncomputable section

namespace PadicSections
namespace G

open B

theorem unramifiedAbelianHurwitz_of_kummer_chain (hC : KummerIntermediateFieldChain) (hU : UnramifiedIntermediateStep)
    (hS : UnramifiedKummerDivisorDivisible) : UnramifiedAbelianHurwitz := by
  intro k E E' _ _ _ _ _ _ _ p l g hk hp hcp hl hlp hF hg hfd hgal hab hexp hunr
  classical
  have hlk : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  obtain ⟨r, K, hK0, hKr, hdeg, hstep⟩ := hC k E E' p l hk hp hcp hl hlp hfd hgal hab hexp
  have base : ∀ F : IntermediateField E E', F = ⊥ → IsFunField k F ∧ IsGenus k F g := by
    intro F hF0
    subst hF0
    let e : E ≃+* (⊥ : IntermediateField E E') := (IntermediateField.botEquiv E E').symm.toRingEquiv
    have hc : ∀ c : k, e (algebraMap k E c) =
        algebraMap k (⊥ : IntermediateField E E') ((RingEquiv.refl k) c) := by
      intro c
      apply Subtype.ext
      simp [e, IntermediateField.botEquiv_symm, ← IsScalarTower.algebraMap_apply]
    exact ⟨UnivA.isFunField_transfer (RingEquiv.refl k) e hc hF,
      grdOne2Conj_genus (RingEquiv.refl k) e hc hg⟩
  have key : ∀ i ≤ r, IsFunField k (K i) ∧ IsGenus k (K i) ((l : ℤ) ^ i * (g - 1) + 1) := by
    intro i
    induction i with
    | zero => intro _; simpa using base (K 0) hK0
    | succ i ih =>
      intro hi
      obtain ⟨hFi, hgi⟩ := ih (by omega)
      obtain ⟨hle, y, f, hy, htop, hf⟩ := hstep i (by omega)
      letI : Algebra (K i) (K (i + 1)) := (IntermediateField.inclusion hle).toAlgebra
      haveI : IsScalarTower k (K i) (K (i + 1)) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      haveI : IsScalarTower E (K i) (K (i + 1)) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      haveI : IsScalarTower (K i) (K (i + 1)) E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      haveI : IsScalarTower k (K (i + 1)) E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      have hfdi : FiniteDimensional (K i) (K (i + 1)) :=
        Module.Finite.of_restrictScalars_finite E (K i) (K (i + 1))
      have hunri : grdOne2GenUnr k (K i) (K (i + 1)) := hU k E (K i) (K (i + 1)) E' hfd hunr
      obtain ⟨D, hD, hdvd⟩ := hS k (K i) (K (i + 1)) l hk hl hFi hfdi y f hy hunri
      have h2 := isGenus_unramified_kummer_step hk hl hlk hFi hgi y f hy htop hf D hD hdvd
      refine ⟨h2.1, ?_⟩
      have e : (l : ℤ) * ((l : ℤ) ^ i * (g - 1) + 1 - 1) + 1 = (l : ℤ) ^ (i + 1) * (g - 1) + 1 := by
        ring
      rw [← e]
      exact h2.2
  obtain ⟨hFr, hgr⟩ := key r le_rfl
  have top : ∀ F : IntermediateField E E', F = ⊤ → IsFunField k F →
      IsGenus k F ((l : ℤ) ^ r * (g - 1) + 1) →
      IsFunField k E' ∧ IsGenus k E' ((l : ℤ) ^ r * (g - 1) + 1) := by
    intro F hF0 hf hg'
    subst hF0
    let e : (⊤ : IntermediateField E E') ≃+* E' := IntermediateField.topEquiv.toRingEquiv
    have hc : ∀ c : k, e (algebraMap k (⊤ : IntermediateField E E') c) =
        algebraMap k E' ((RingEquiv.refl k) c) := fun _ => rfl
    exact ⟨UnivA.isFunField_transfer (RingEquiv.refl k) e hc hf,
      grdOne2Conj_genus (RingEquiv.refl k) e hc hg'⟩
  rw [hdeg]
  push_cast
  exact top (K r) hKr hFr hgr

end G
end PadicSections
