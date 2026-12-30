import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.Statements

namespace PadicSections
namespace G

theorem key_eq_of_free_orbit_of_commute {Ga A : Type} [Group Ga] [MulAction Ga A] (g₁ u w : Ga)
    (hcw : w * g₁ = g₁ * w)
    (a₂ a₂' a₁ a₁' : A) (h1 : a₁ = g₁ • a₂) (h1' : a₁' = g₁ • a₂') (hu : a₁' = u • a₁)
    (hw : a₂' = w • a₂) (hfree : ∀ g : Ga, g • a₂ = a₂ → g = 1) : u = w := by
  have h : (u * g₁) • a₂ = (w * g₁) • a₂ := by
    rw [mul_smul, ← h1, ← hu, h1', hw, ← mul_smul, hcw]
  have h2 : ((w * g₁)⁻¹ * (u * g₁)) • a₂ = a₂ := by
    rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
  have := hfree _ h2
  rw [inv_mul_eq_one] at this
  exact (mul_right_cancel this).symm

theorem key_exists_uniform_smul (hU : HomEqOfValuesAmongHoms) {P Ga A : Type} [Group P] [Group Ga] [Fintype Ga]
    [AddCommGroup A] [DistribMulAction Ga A] (r : ℕ) [Module (ZMod r) A]
    (hr : r.Prime) (hn : Fintype.card Ga < r) (W : Subgroup P) [W.Normal] [Finite (P ⧸ W)]
    (ka₁ ka₂ : P →* Multiplicative A) (hW₁ : ∀ y ∈ W, ka₁ y = 1) (hW₂ : ∀ y ∈ W, ka₂ y = 1)
    (hO : ∀ y, ∃ g : Ga, Multiplicative.toAdd (ka₁ y) = g • Multiplicative.toAdd (ka₂ y)) :
    ∃ g₁ : Ga, ∀ y, Multiplicative.toAdd (ka₁ y) = g₁ • Multiplicative.toAdd (ka₂ y) := by
  classical
  let _ : Fintype (P ⧸ W) := Fintype.ofFinite _
  let k₁ : P ⧸ W →* Multiplicative A := QuotientGroup.lift W ka₁ (fun y hy => hW₁ y hy)
  let k₂ : P ⧸ W →* Multiplicative A := QuotientGroup.lift W ka₂ (fun y hy => hW₂ y hy)
  let e : Fin (Fintype.card Ga) ≃ Ga := (Fintype.equivFin Ga).symm
  let act : Ga → (Multiplicative A →* Multiplicative A) := fun g =>
    AddMonoidHom.toMultiplicative (DistribSMul.toAddMonoidHom A g)
  let ka : Fin (Fintype.card Ga) → (P ⧸ W →* Multiplicative A) := fun i => (act (e i)).comp k₂
  obtain ⟨i, hi⟩ := hU r (Fintype.card Ga) (P ⧸ W) A hr hn ka k₁ (by
    intro y
    induction y using QuotientGroup.induction_on with
    | H y =>
      obtain ⟨g, hg⟩ := hO y
      refine ⟨e.symm g, ?_⟩
      have e1 : k₁ (y : P ⧸ W) = ka₁ y := rfl
      have e2 : k₂ (y : P ⧸ W) = ka₂ y := rfl
      simp only [ka, act, MonoidHom.comp_apply, e1, e2, Equiv.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      simpa using hg)
  refine ⟨e i, fun y => ?_⟩
  have := congrArg (fun f => Multiplicative.toAdd (f (QuotientGroup.mk y : P ⧸ W))) hi
  have e1 : k₁ (y : P ⧸ W) = ka₁ y := rfl
  have e2 : k₂ (y : P ⧸ W) = ka₂ y := rfl
  simp only [ka, act, MonoidHom.comp_apply, e1, e2] at this
  simpa using this

end G
end PadicSections
