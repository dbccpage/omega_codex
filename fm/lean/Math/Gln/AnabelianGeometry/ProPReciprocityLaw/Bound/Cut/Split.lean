import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Splitting
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.Terms

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Cut

open MumfordTateTateForms.LG MumfordTateTateForms.LU.S

def firstConstantEquiv (r : ℕ) (V : Type) : Fin (r + 1) ⊕ V ≃ Unit ⊕ Fin r ⊕ V where
  toFun := Sum.elim (Fin.cases (.inl ()) fun a => .inr (.inl a)) fun v => .inr (.inr v)
  invFun := Sum.elim (fun _ => .inl 0) (Sum.map Fin.succ id)
  left_inv := by
    rintro (a | v)
    · cases a using Fin.cases <;> rfl
    · rfl
  right_inv := by rintro (_ | a | v) <;> rfl

theorem exists_split (j : ℕ) {r : ℕ} {V : Type} (v : Fin r → V) :
    ∃ c : ℕ, ∀ (s : ℕ) (F : MvPolynomial (Fin r ⊕ V) ℤ), Low s F →
      ∃ S : (Fin r → Fin j) → MvPolynomial V ℤ, (∀ μ, Low (c * (s + 1)) (S μ)) ∧
        ∀ (A : Type) [CommRing A] (𝔪 : Ideal A) (t : Fin r → A) (x : V → A),
          (∀ a, x (v a) - t a ∈ 𝔪) → aeval (Sum.elim t x) F -
            ∑ μ : Fin r → Fin j, (∏ a, t a ^ (μ a : ℕ)) * aeval x (S μ) ∈ 𝔪 ^ j := by
  induction r with
  | zero =>
    refine ⟨1, fun s F hF => ⟨fun _ => rename (Equiv.emptySum (Fin 0) V) F,
      fun _ => low_rename_equiv _ (low_of_le₂ hF (by omega)), fun A _ 𝔪 t x _ => ?_⟩⟩
    have h : x ∘ Equiv.emptySum (Fin 0) V = Sum.elim t x := by
      ext (a | w)
      exacts [a.elim0, rfl]
    simp [aeval_rename, h]
  | succ r ih =>
    obtain ⟨c₁, h₁⟩ := MumfordTateTateForms.LU.S.truncatedSeriesSplitting_holds j (Fin r ⊕ V) (.inr (v 0))
    obtain ⟨c₂, h₂⟩ := ih fun a => v a.succ
    refine ⟨c₂ * (c₁ + 1), fun s F hF => ?_⟩
    obtain ⟨G, hG, hFG⟩ := h₁ s _ (low_rename_equiv (firstConstantEquiv r V) hF)
    choose S hS hGS using fun m => h₂ _ _ (hG m)
    refine ⟨fun μ => S (μ 0) (Fin.tail μ), fun μ => low_of_le₂ (hS _ _) ?_,
      fun A _ 𝔪 t x hx => ?_⟩
    · rw [mul_assoc, add_mul]
      exact Nat.mul_le_mul_left _ (by omega)
    have h : Sum.elim (fun _ => t 0) (Sum.elim (fun a => t a.succ) x) ∘ firstConstantEquiv r V =
        Sum.elim t x := by
      ext (a | w)
      · cases a using Fin.cases <;> rfl
      · rfl
    have hmem := add_mem (hFG A 𝔪 (t 0) (Sum.elim (fun a => t a.succ) x) (hx 0))
      (Ideal.sum_mem (t := Finset.univ) _ fun (m : Fin j) _ =>
        Ideal.mul_mem_left _ (t 0 ^ (m : ℕ)) (hGS m A 𝔪 (fun a => t a.succ) x fun a => hx a.succ))
    rw [aeval_rename, h] at hmem
    rw [← (Fin.consEquiv fun _ => Fin j).sum_comp, Fintype.sum_prod_type]
    simpa [Fin.consEquiv, Fin.prod_univ_succ, mul_sub, Finset.mul_sum, mul_assoc] using hmem

end MainClauses.AnabelianReciprocity.ProP.Bound.Cut
