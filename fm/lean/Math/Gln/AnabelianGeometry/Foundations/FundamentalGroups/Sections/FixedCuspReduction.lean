import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

namespace PadicSections
namespace G
namespace FixedCuspReduction

open B

theorem mem_of_root {F : Type} [Field F] (V : ValuationSubring F) (x : F) (m : ℕ) (hm : 2 ≤ m)
    (hx : x ^ m = x) : x ∈ V := by
  by_cases h0 : x = 0
  · rw [h0]; exact V.zero_mem
  have hA : x ^ (m - 1) = 1 :=
    mul_right_cancel₀ h0 (by rw [← pow_succ, show m - 1 + 1 = m by omega, hx, one_mul])
  have h3 : x ^ (m - 2) = x⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega, hA])
  rcases V.mem_or_inv_mem x with h | h
  · exact h
  · have : x = x⁻¹ ^ (m - 2) := by rw [inv_pow, h3, inv_inv]
    rw [this]; exact pow_mem h _


variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def conjTowerAut {S : Set (HPlace k L)} (σL : L ≃+* L) (gq : twT k L A l S ≃+* twT k L A l S)
    (hgq : ∀ y : L, gq (algebraMap L _ y) = algebraMap L _ (σL y)) (σ : towerGaloisGroup₂ k L A l S) :
    towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := (gq.symm.trans σ.toRingEquiv).trans gq) (fun y => by
    have hs : gq.symm (algebraMap L _ y) = algebraMap L _ (σL.symm y) := by
      apply gq.injective
      rw [RingEquiv.apply_symm_apply, hgq, RingEquiv.apply_symm_apply]
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hs]
    change gq (σ (algebraMap L _ (σL.symm y))) = _
    rw [AlgEquiv.commutes, hgq, RingEquiv.apply_symm_apply])

theorem conjTowerAut_apply {S : Set (HPlace k L)} (σL : L ≃+* L) (gq : twT k L A l S ≃+* twT k L A l S)
    (hgq : ∀ y : L, gq (algebraMap L _ y) = algebraMap L _ (σL y)) (σ : towerGaloisGroup₂ k L A l S) (x) :
    conjTowerAut σL gq hgq σ x = gq (σ (gq.symm x)) := rfl

theorem fix_below (hsep : InertiaGroupsSeparated) {N : ℕ} (Sp : Fin N → HPlace k L) (Su : Fin N → HPlace k' L')
    (hT : twTowHyp k' L' A' l (Set.range Su))
    (be : towerGaloisGroup₂ k L A l (Set.range Sp) ≃ₜ* towerGaloisGroup₂ k' L' A' l (Set.range Su)) (σL : L ≃+* L)
    (gq : twT k L A l (Set.range Sp) ≃+* twT k L A l (Set.range Sp))
    (hgq : ∀ y : L, gq (algebraMap L _ y) = algebraMap L _ (σL y))
    (W₁ : towerPlace k L A l (Set.range Sp)) (hW₁ : ∀ x, gq x ∈ W₁.1 ↔ x ∈ W₁.1)
    (j : Fin N) (Wq : towerPlace k' L' A' l (Set.range Su)) (hWq : twOverSet k' L' {Su j} _ Wq.1)
    (hst : (twStab W₁).map be.toMulEquiv.toMonoidHom = twStab Wq)
    (phb : twT k' L' A' l (Set.range Su) ≃+* twT k' L' A' l (Set.range Su)) (hkeep : HR.KeepsS l Su phb)
    (hconj : ∀ σ σ' : towerGaloisGroup₂ k L A l (Set.range Sp), twIsConj gq σ σ' → twIsConj phb (be σ) (be σ'))
    (hroot : ∀ c : k', ∃ m : ℕ, 2 ≤ m ∧ c ^ m = c) :
    ∀ x, phb x ∈ Wq.1 ↔ x ∈ Wq.1 := by
  have hne : Wq.1.comap phb.toRingHom ≠ ⊤ := by
    intro h
    apply Wq.2.1
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    have : phb.symm x ∈ Wq.1.comap phb.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at this
    simpa using this
  have hk : ∀ c : k', algebraMap L' (twT k' L' A' l (Set.range Su)) (algebraMap k' L' c) ∈
      Wq.1.comap phb.toRingHom := by
    intro c
    obtain ⟨m, hm, hc⟩ := hroot c
    rw [ValuationSubring.mem_comap]
    apply mem_of_root _ _ m hm
    rw [← map_pow, ← map_pow, ← map_pow, hc]
  let Wq2 : towerPlace k' L' A' l (Set.range Su) := ⟨Wq.1.comap phb.toRingHom, hne, hk⟩
  have hm2 : ∀ x, x ∈ Wq2.1 ↔ phb x ∈ Wq.1 := fun x => Iff.rfl
  have hover : ∀ W : towerPlace k' L' A' l (Set.range Su), twOverSet k' L' {Su j} _ W.1 →
      twOverSet k' L' (Set.range Su) _ W.1 := by
    rintro W ⟨V, hV, hc⟩
    rw [Set.mem_singleton_iff] at hV
    exact ⟨V, hV ▸ Set.mem_range_self j, hc⟩
  have hWq2 : twOverSet k' L' {Su j} _ Wq2.1 := (hkeep j Wq.1).1 hWq
  have hle : twStab Wq ≤ twStab Wq2 := by
    intro τ hτ
    rw [← hst] at hτ
    obtain ⟨σ, hσ, rfl⟩ := hτ
    have hσ' : conjTowerAut σL gq hgq σ ∈ twStab W₁ := by
      intro a
      rw [conjTowerAut_apply, hW₁, hσ, ← hW₁, RingEquiv.apply_symm_apply]
    have hc := hconj σ (conjTowerAut σL gq hgq σ) (fun x => conjTowerAut_apply σL gq hgq σ x)
    have hb : be (conjTowerAut σL gq hgq σ) ∈ twStab Wq := by
      rw [← hst]; exact ⟨_, hσ', rfl⟩
    intro a
    rw [hm2, hm2]
    have h1 := hc (phb a)
    rw [RingEquiv.symm_apply_apply] at h1
    change phb ((be σ) a) ∈ Wq.1 ↔ phb a ∈ Wq.1
    rw [← h1]
    exact hb (phb a)
  have hEq : Wq = Wq2 := by
    by_contra hne2
    have hbot := (hsep k' L' A' l (Set.range Su) hT).2 Wq Wq2 (hover Wq hWq) (hover Wq2 hWq2) hne2
    have hnb := (hsep k' L' A' l (Set.range Su) hT).1 Wq (hover Wq hWq)
    apply hnb
    rw [eq_bot_iff, ← hbot]
    exact le_inf le_rfl hle
  intro x
  rw [← hm2, ← hEq]

end FixedCuspReduction
end G
end PadicSections
