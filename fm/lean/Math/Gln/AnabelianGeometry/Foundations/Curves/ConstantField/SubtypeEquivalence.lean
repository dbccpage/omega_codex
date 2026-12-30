import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem exists_subtype_equiv_of_compatible_equiv {A B X Y : Type} (R1 : A → X) (R2 : B → Y) (e : A ≃ B)
    (p : X → Prop) (q : Y → Prop)
    (hs1 : ∀ x, p x → ∃ V, R1 V = x) (hs2 : ∀ y, q y → ∃ W, R2 W = y)
    (hpq : ∀ V, p (R1 V) → q (R2 (e V))) (hqp : ∀ W, q (R2 W) → p (R1 (e.symm W)))
    (hc : ∀ V W, R1 V = R1 W ↔ R2 (e V) = R2 (e W)) :
    ∃ β : {x // p x} ≃ {y // q y}, ∀ (V : A) (P : {x // p x}), P.1 = R1 V → (β P).1 = R2 (e V) := by
  classical
  let c1 : {x // p x} → A := fun P => Classical.choose (hs1 P.1 P.2)
  have c1s : ∀ P, R1 (c1 P) = P.1 := fun P => Classical.choose_spec (hs1 P.1 P.2)
  let c2 : {y // q y} → B := fun Q => Classical.choose (hs2 Q.1 Q.2)
  have c2s : ∀ Q, R2 (c2 Q) = Q.1 := fun Q => Classical.choose_spec (hs2 Q.1 Q.2)
  let f : {x // p x} → {y // q y} := fun P => ⟨R2 (e (c1 P)), hpq _ ((c1s P).symm ▸ P.2)⟩
  let g : {y // q y} → {x // p x} := fun Q => ⟨R1 (e.symm (c2 Q)), hqp _ ((c2s Q).symm ▸ Q.2)⟩
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · intro P
    apply Subtype.ext
    change R1 (e.symm (c2 (f P))) = P.1
    rw [← c1s P]
    refine (hc _ _).2 ?_
    rw [Equiv.apply_symm_apply, c2s]
  · intro Q
    apply Subtype.ext
    change R2 (e (c1 (g Q))) = Q.1
    rw [← c2s Q]
    have h := (hc (c1 (g Q)) (e.symm (c2 Q))).1 (c1s (g Q))
    rwa [Equiv.apply_symm_apply] at h
  · intro V P hP
    change R2 (e (c1 P)) = R2 (e V)
    exact (hc _ _).1 ((c1s P).trans hP)

theorem tBetaLeaf : TResLeaf → ConstantFieldProperties₂ → TBetaLeaf := by
  intro hR hK l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al z z' be hS hA H hH hH' k k' _ _ _ _ hk hk'
  have hF₂ : B.IsFunField ka₂ K₂ := hS.2.2.2.2.2.1
  have hF₁ : B.IsFunField ka₁ K₁ := hS.2.2.2.2.1
  have r2 := hR ka₂ K₂ l hF₂ H hH
  have r1 := hR ka₁ K₁ l hF₁ (partner al H) hH'
  have m2 := (hK ka₂ K₂ l H k hk).2.2.2
  have m1 := (hK ka₁ K₁ l (partner al H) k' hk').2.2.2
  have hb : be ⊤ = ⊤ := hA.1
  have hbs : be.symm ⊤ = ⊤ := by rw [Equiv.symm_apply_eq, hb]
  exact exists_subtype_equiv_of_compatible_equiv (restrictValuationSubring (FixedFieldInfDelta H)) (restrictValuationSubring (FixedFieldInfDelta (partner al H))) be _ _
    (fun x _ => r2.2 x) (fun y _ => r1.2 y)
    (fun V hV => ⟨m1 _, fun h => hV.2 ((r2.1 V).2 (by
        have h1 := (r1.1 (be V)).1 h
        rw [← hb] at h1
        exact be.injective h1))⟩)
    (fun W hW => ⟨m2 _, fun h => hW.2 ((r1.1 W).2 (by
        have h1 := (r2.1 (be.symm W)).1 h
        rw [← hbs] at h1
        exact be.symm.injective h1))⟩)
    (fun V W => hA.2.2.1 H hH V W)

end G
end PadicSections

end
