import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

variable {k' : Type} [Field k'] {n l : ℕ} {a : Fin n → Option k'}

theorem markedLineTower_aut_pow_succ_apply (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (r : ℕ) (x : MarkedLineTower l a) :
    (ph ^ (r + 1)) x = ph ((ph ^ r) x) := by
  rw [pow_succ']; rfl

theorem succ_symm (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (r : ℕ) (x : MarkedLineTower l a) :
    (ph ^ (r + 1)).symm x = (ph ^ r).symm (ph.symm x) := by
  rw [pow_succ']; rfl

theorem aut_pow_fixes_coordinate (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (hT : FixesLineCoordinate l a ph) : ∀ r, FixesLineCoordinate l a (ph ^ r)
  | 0 => rfl
  | r + 1 => by
    show (ph ^ (r + 1)) (tM l a) = tM l a
    rw [markedLineTower_aut_pow_succ_apply, aut_pow_fixes_coordinate ph hT r]; exact hT

theorem aut_pow_on_constants_pow (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) {Q : ℕ} (hP : ActsAsPowOnConstants l a Q ph) :
    ∀ r, ActsAsPowOnConstants l a (Q ^ r) (ph ^ r)
  | 0 => fun c => by simp
  | r + 1 => fun c => by
    rw [markedLineTower_aut_pow_succ_apply, aut_pow_on_constants_pow ph hP r c, hP, ← pow_mul, ← pow_succ]

theorem exists_frobenius_algebraMap_ratFunc_eq (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) {Q : ℕ} (hT : FixesLineCoordinate l a ph) (hP : ActsAsPowOnConstants l a Q ph)
    (y : RatFunc k') : ∃ y', ph (algebraMap (RatFunc k') (MarkedLineTower l a) y) = algebraMap (RatFunc k') (MarkedLineTower l a) y' := by
  have hpoly : ∀ q : Polynomial k', ∃ y', ph (algebraMap (RatFunc k') (MarkedLineTower l a)
      (algebraMap (Polynomial k') (RatFunc k') q)) = algebraMap (RatFunc k') (MarkedLineTower l a) y' := by
    intro q
    induction q using Polynomial.induction_on with
    | C c =>
      refine ⟨algebraMap k' (RatFunc k') (c ^ Q), ?_⟩
      rw [RatFunc.algebraMap_C]
      exact hP c
    | add p q hp hq =>
      obtain ⟨y1, h1⟩ := hp
      obtain ⟨y2, h2⟩ := hq
      exact ⟨y1 + y2, by rw [map_add, map_add, map_add, h1, h2, map_add]⟩
    | monomial m c h =>
      obtain ⟨y1, h1⟩ := h
      refine ⟨y1 * RatFunc.X, ?_⟩
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, h1, RatFunc.algebraMap_X, map_mul]
      congr 1
  induction y using RatFunc.induction_on with
  | f p q hq =>
    obtain ⟨y1, h1⟩ := hpoly p
    obtain ⟨y2, h2⟩ := hpoly q
    exact ⟨y1 / y2, by rw [map_div₀, map_div₀, h1, h2, map_div₀]⟩

theorem exists_markedLineGaloisGroup_conj_frobenius (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) {Q : ℕ} (hT : FixesLineCoordinate l a ph) (hP : ActsAsPowOnConstants l a Q ph)
    (σ : MarkedLineGaloisGroup l a) : ∃ τ : MarkedLineGaloisGroup l a, twIsConj ph τ σ := by
  refine ⟨AlgEquiv.ofRingEquiv (f := (ph.trans σ.toRingEquiv).trans ph.symm) ?_, ?_⟩
  · intro y
    obtain ⟨y', hy'⟩ := exists_frobenius_algebraMap_ratFunc_eq ph hT hP y
    simp only [RingEquiv.trans_apply]
    rw [hy']
    erw [σ.commutes y']
    rw [← hy', RingEquiv.symm_apply_apply]
  · intro x
    show σ x = ph (ph.symm (σ (ph (ph.symm x))))
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

theorem markedLine_rel_pow {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (F : Subgroup E) (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) {Q : ℕ} (hT : FixesLineCoordinate l a ph) (hP : ActsAsPowOnConstants l a Q ph)
    (al : MarkedLineGaloisGroup l a ≃ₜ* F) (e : E) (hR : Rel F l a ph al e) : ∀ r, Rel F l a (ph ^ r) al (e ^ r)
  | 0 => by
    intro σ σ' h
    have : σ' = σ := AlgEquiv.ext fun x => (h x).trans rfl
    rw [this, pow_zero]; group
  | r + 1 => by
    intro σ σ' h
    obtain ⟨τ, hτ⟩ := exists_markedLineGaloisGroup_conj_frobenius ph hT hP σ'
    have h1 := hR τ σ' hτ
    have h2 : twIsConj (ph ^ r) σ τ := by
      intro x
      have e1 := hτ (ph x)
      rw [RingEquiv.symm_apply_apply] at e1
      have e2 := h (ph x)
      rw [succ_symm, RingEquiv.symm_apply_apply, markedLineTower_aut_pow_succ_apply] at e2
      apply ph.injective
      rw [← e1, e2]
    have h3 := markedLine_rel_pow F ph hT hP al e hR r σ τ h2
    rw [h1, h3]
    group

end HR
end G
end PadicSections
