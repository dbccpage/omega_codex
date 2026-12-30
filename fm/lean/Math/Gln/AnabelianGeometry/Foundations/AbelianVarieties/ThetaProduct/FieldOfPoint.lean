import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductPointFields

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h h' : ℕ}

theorem pointField_neg_le_self (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (X : T.M) : T.fl (-X) ≤ T.fl X := by
  have := hT.o5d 0 X
  rw [zero_sub, hT.o5c 0 T.Λ.zero_mem, bot_sup_eq] at this
  exact this

theorem pointField_add_le_sup (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (X Y : T.M) : T.fl (X + Y) ≤ T.fl X ⊔ T.fl Y := by
  have := hT.o5d X (-Y)
  rw [sub_neg_eq_add] at this
  exact this.trans (sup_le_sup_left (pointField_neg_le_self T hT Y) _)

theorem pointField_nsmul_le_self (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (n : ℕ) (X : T.M) : T.fl (n • X) ≤ T.fl X := by
  induction n with
  | zero => rw [zero_smul, hT.o5c 0 T.Λ.zero_mem]; exact bot_le
  | succ n ih => rw [succ_nsmul]; exact (pointField_add_le_sup T hT _ _).trans (sup_le ih le_rfl)

theorem fix_sup (σ : Ω ≃ₐ[K] Ω) (E E' : IntermediateField K Ω) (hE : ∀ a ∈ E, σ a = a)
    (hE' : ∀ a ∈ E', σ a = a) : ∀ a ∈ E ⊔ E', σ a = a := by
  have key : ∀ F : IntermediateField K Ω, (∀ a ∈ F, σ a = a) →
      F ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    intro F hF
    rw [IntermediateField.le_iff_le, Subgroup.zpowers_le]
    exact (IntermediateField.mem_fixingSubgroup_iff F σ).2 hF
  intro a ha
  have := (sup_le (key E hE) (key E' hE')) ha
  exact (IntermediateField.mem_fixedField_iff _ a).1 this σ (Subgroup.mem_zpowers σ)

variable (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h')
include hT hT'

theorem o5a : ∀ X, ((ThetaVarietyData.prod T T').fl X).FG := fun X => IntermediateField.fg_sup (hT.o5a X.1) (hT'.o5a X.2)

theorem o5c : ∀ y ∈ (ThetaVarietyData.prod T T').Λ, (ThetaVarietyData.prod T T').fl y = ⊥ := by
  intro y hy
  obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 hy
  show T.fl y.1 ⊔ T'.fl y.2 = ⊥
  rw [hT.o5c _ h1, hT'.o5c _ h2, bot_sup_eq]

theorem o5d : ∀ X Y, (ThetaVarietyData.prod T T').fl (X - Y) ≤ (ThetaVarietyData.prod T T').fl X ⊔ (ThetaVarietyData.prod T T').fl Y := by
  intro X Y
  show T.fl (X.1 - Y.1) ⊔ T'.fl (X.2 - Y.2) ≤ (T.fl X.1 ⊔ T'.fl X.2) ⊔ (T.fl Y.1 ⊔ T'.fl Y.2)
  refine sup_le ((hT.o5d _ _).trans (sup_le_sup le_sup_left le_sup_left))
    ((hT'.o5d _ _).trans (sup_le_sup le_sup_right le_sup_right))

theorem o5e : ∀ X (σ : Ω ≃ₐ[K] Ω), (∀ a ∈ (ThetaVarietyData.prod T T').fl X, σ a = a) → σ • X - X ∈ (ThetaVarietyData.prod T T').Λ := by
  intro X σ hσ
  have h1 := hT.o5e X.1 σ (fun a ha => hσ a ((le_sup_left : T.fl X.1 ≤ T.fl X.1 ⊔ T'.fl X.2) ha))
  have h2 := hT'.o5e X.2 σ (fun a ha => hσ a ((le_sup_right : T'.fl X.2 ≤ T.fl X.1 ⊔ T'.fl X.2) ha))
  exact AddSubgroup.mem_prod.2 ⟨h1, h2⟩

theorem o5f : ∀ X (σ : Ω ≃ₐ[K] Ω), σ • X - X ∈ (ThetaVarietyData.prod T T').Λ → ∀ a ∈ (ThetaVarietyData.prod T T').fl X, σ a = a := by
  intro X σ hσ
  obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 hσ
  exact fix_sup σ _ _ (hT.o5f X.1 σ h1) (hT'.o5f X.2 σ h2)

theorem o5g : ∀ X (L : IntermediateField K Ω), (∀ a ∈ (ThetaVarietyData.prod T T').fl X, a ^ p ∈ L) →
    ∃ e : ℕ, (ThetaVarietyData.prod T T').fl (p ^ e • X) ≤ L := by
  intro X L hL
  obtain ⟨e1, he1⟩ := hT.o5g X.1 L (fun a ha => hL a ((le_sup_left : T.fl X.1 ≤ T.fl X.1 ⊔ T'.fl X.2) ha))
  obtain ⟨e2, he2⟩ := hT'.o5g X.2 L (fun a ha => hL a ((le_sup_right : T'.fl X.2 ≤ T.fl X.1 ⊔ T'.fl X.2) ha))
  refine ⟨e1 + e2, ?_⟩
  show T.fl (p ^ (e1 + e2) • X.1) ⊔ T'.fl (p ^ (e1 + e2) • X.2) ≤ L
  rw [pow_add, mul_comm, mul_smul, mul_comm, mul_smul]
  exact sup_le ((pointField_nsmul_le_self T hT _ _).trans he1) ((pointField_nsmul_le_self T' hT' _ _).trans he2)

end ThetaProductPointFields

end PadicSections.G.ThetaVarieties
