import Gln.ArtinConjecture.AllFields.CharacterSpaces.Ends.Step
noncomputable section
namespace ArtinAllFields.Ends.PartI
open ArtinSoluble Iwasawa Fld.Lev IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O R : Type} [CommRing O] [IsCoef p O]
  [CommRing R] [IsLocalRing R] {n : ℕ} {D : Ends E O}

theorem sat_regular (P : D.PartI) (hS : S.Large) {x : Pt O (S.Tor (n + 1)) R} (hx : S.IsStalkPt x) {X : Ideal R}
    (hX : ∀ r, r ∈ X ↔ ∃ k : ℕ, ∀ b ∈ S.bdry O (n + 1) ^ k, x b * r ∈ D.hat₀ D.e₀ x) : IsRegularLocalRing (R ⧸ X) := by
  obtain ⟨Y, h⟩ := Common.exists_sh P hS hx
  exact h.eq hX ▸ h.regular

theorem saturation_sup_globalCharacterIdeal (P : D.PartI) (hS : S.Large) {x : Pt O (S.Tor (n + 2)) R} (hx : S.IsStalkPt x) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (y : Pt O (S.Tor (n + 1)) A) (g : A →+* R),
      S.IsStalkPt y ∧ IsLocalHom g ∧ x.pull (S.trunc (n + 1)) = y.map g ∧ ∀ (X : Ideal R) (Y : Ideal A),
      (∀ r, r ∈ X ↔ ∃ k : ℕ, ∀ b ∈ S.bdry O (n + 2) ^ k, x b * r ∈ D.hat₀ D.e₀ x) →
      (∀ r, r ∈ Y ↔ ∃ k : ℕ, ∀ b ∈ S.bdry O (n + 1) ^ k, y b * r ∈ D.hat₀ D.e₀ y) →
      ∀ (𝔰 : Ideal (S.𝔸 O (n + 1))) (θ : S.BoundedMeasures 𝔰), D.IsKatz θ → (x.pull (S.trunc (n + 1))).centre ≤ 𝔰 →
        X ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map x =
          Y.map g ⊔ (S.GlobalCharacterIdeal O (Fin.last _) ⊔ tors O _).map x ⊔ Ideal.span {aug R _ (θ.L x), S.int (θ.L x) F.dε} := by
  obtain ⟨A, _, _, y, g, h⟩ := Common.exists_lower hx
  refine ⟨A, _, inferInstance, y, g, h.down, h.isLocalHom, h.eq, fun X Y hX hY 𝔰 θ hθ le => ?_⟩
  obtain ⟨Y', H⟩ := Common.exists_sh P hS h.down
  obtain ⟨X', H', e⟩ := h.step_katz hS n.succ_pos (P.atLevel hS _) (P.atLevel hS _) H hθ le
  rw [← H.eq hY, ← H'.eq hX, e, Ideal.map_sup, sup_comm (Y'.map g)]

end ArtinAllFields.Ends.PartI
