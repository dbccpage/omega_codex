import Gln.ForMathlib.GroupTheory.RelIndex

noncomputable section
namespace GroupIndex
open scoped Classical

variable {G : Type} [CommGroup G]

theorem relIndex_le_index_and_exists_pairing_eq (P X Y : Subgroup G) (B : G →* (G →* ℂˣ)) (hY : Y.index ≠ 0)
    (hB : ∀ x, B x = 1 ↔ x ∈ P) (h : ∀ x ∈ X, ∀ y ∈ Y, B x y = 1) :
    P.relIndex X ≤ Y.index ∧ (Y.index ≤ P.relIndex X →
      ∀ χ : G →* ℂˣ, (∀ y ∈ Y, χ y = 1) → ∃ x ∈ X, B x = χ) := by
  have : Finite (G ⧸ Y) := Nat.finite_of_card_ne_zero hY
  have hc : Nat.card (G ⧸ Y →* ℂˣ) = Y.index := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ ℂ
  have : Finite (G ⧸ Y →* ℂˣ) := Nat.finite_of_card_ne_zero (hc ▸ hY)
  let Φ : X →* (G ⧸ Y →* ℂˣ) := MonoidHom.mk'
    (fun x => QuotientGroup.lift Y (B x) (fun y hy => h x x.2 y hy)) (by
      intro a b
      ext g
      simp
      rfl)
  have hΦ : ∀ (x : X) (g : G), Φ x g = B x g := fun x g => rfl
  have hk : Φ.ker = P.subgroupOf X := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← hB]
    constructor
    · intro h1; ext g; rw [← hΦ, h1]; rfl
    · intro h1; ext g
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, hΦ, h1]; rfl
  have hi : P.relIndex X = Nat.card Φ.range := by
    rw [Subgroup.relIndex, ← hk, Subgroup.index_ker]
  refine ⟨by rw [hi, ← hc]; exact Subgroup.card_le_card_group _, fun hle χ hχ => ?_⟩
  have ht : Φ.range = ⊤ := Subgroup.eq_top_of_le_card _ (by rw [hc, ← hi]; exact hle)
  obtain ⟨x, hx⟩ : QuotientGroup.lift Y χ hχ ∈ Φ.range := by rw [ht]; trivial
  refine ⟨x, x.2, ?_⟩
  ext g
  rw [← hΦ, hx]; rfl

theorem exists_pairing_eq_of_index_mul_le (P E D₁ D₂ : Subgroup G) (B : G →* (G →* ℂˣ)) (hP₁ : P ≤ D₁) (hP₂ : P ≤ D₂)
    (hB : ∀ x, B x = 1 ↔ x ∈ P)
    (h₁ : ∀ x ∈ D₂ ⊓ E, ∀ y ∈ D₁ ⊔ E, B x y = 1) (h₂ : ∀ x ∈ D₁ ⊓ E, ∀ y ∈ D₂ ⊔ E, B x y = 1)
    (hd₁ : D₁.index ≠ 0) (hd₂ : D₂.index ≠ 0)
    (hle : D₁.index * D₂.index ≤ P.relIndex E * P.relIndex E)
    (χ : G →* ℂˣ) (hχ : ∀ y ∈ D₁ ⊔ E, χ y = 1) : ∃ x ∈ D₂ ⊓ E, B x = χ := by
  obtain ⟨i1, j1⟩ := relIndex_mul_index_sup_and_relIndex_inf_mul P E D₁ hP₁
  obtain ⟨i2, j2⟩ := relIndex_mul_index_sup_and_relIndex_inf_mul P E D₂ hP₂
  have hb₁ : (D₁ ⊔ E).index ≠ 0 := fun h => hd₁ (by rw [← i1, h, mul_zero])
  have hb₂ : (D₂ ⊔ E).index ≠ 0 := fun h => hd₂ (by rw [← i2, h, mul_zero])
  have he₁ : D₁.relIndex E ≠ 0 := fun h => hd₁ (by rw [← i1, h, zero_mul])
  have he₂ : D₂.relIndex E ≠ 0 := fun h => hd₂ (by rw [← i2, h, zero_mul])
  refine (relIndex_le_index_and_exists_pairing_eq P _ _ B hb₁ hB h₁).2 ?_ χ hχ
  have k2 := (relIndex_le_index_and_exists_pairing_eq P _ _ B hb₂ hB h₂).1
  nth_rewrite 1 [← j1] at hle
  rw [← j2, ← i1, ← i2] at hle
  generalize D₁.relIndex E = e₁ at *
  generalize D₂.relIndex E = e₂ at *
  generalize (D₁ ⊔ E).index = b₁ at *
  generalize (D₂ ⊔ E).index = b₂ at *
  generalize P.relIndex (D₁ ⊓ E) = a₁ at *
  generalize P.relIndex (D₂ ⊓ E) = a₂ at *
  have h3 : (e₁ * e₂ * b₂) * b₁ ≤ (e₁ * e₂ * b₂) * a₂ :=
    calc (e₁ * e₂ * b₂) * b₁ = e₁ * b₁ * (e₂ * b₂) := by ring
      _ ≤ a₁ * e₁ * (a₂ * e₂) := hle
      _ ≤ b₂ * e₁ * (a₂ * e₂) := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

end GroupIndex
