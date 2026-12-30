import Mathlib

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace TorsionHomCount

theorem card_quot {M : Type} [CommGroup M] [Finite M] (p : ℕ) :
    Nat.card (M ⧸ (powMonoidHom (α := M) p).range) = Nat.card (powMonoidHom (α := M) p).ker := by
  set f := powMonoidHom (α := M) p
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.range
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have h3 : Nat.card (M ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  rw [h3] at h2
  have : Nat.card (M ⧸ f.range) * Nat.card f.range = Nat.card f.ker * Nat.card f.range := by
    rw [← h1, mul_comm (Nat.card f.ker), ← h2]
  exact Nat.eq_of_mul_eq_mul_right hpos this

theorem homCard {Q : Type} [CommGroup Q] [Finite Q] {R : Type} [CommRing R] [IsDomain R] :
    Finite (Q →* Rˣ) ∧ Nat.card (Q →* Rˣ) ≤ Nat.card Q := by
  cases nonempty_fintype Q
  let e : (Q →* Rˣ) → (Q →* R) := fun φ => (Units.coeHom R).comp φ
  have he : Function.Injective e := by
    intro a b h
    ext x
    have := congrArg (fun f : Q →* R => f x) h
    simpa [e] using this
  have li : LinearIndependent R (fun φ : Q →* Rˣ => ((e φ : Q →* R) : Q → R)) :=
    (linearIndependent_monoidHom Q R).comp e he
  have hfin : Finite (Q →* Rˣ) := li.finite
  refine ⟨hfin, ?_⟩
  cases nonempty_fintype (Q →* Rˣ)
  have := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact this

theorem count {G A : Type} [CommGroup G] [CommGroup A] [Finite A] (ι : A →* G)
    (dg : G →* Multiplicative ℤ) (hex : ∀ g, dg g = 1 → ∃ a, ι a = g)
    {R : Type} [CommRing R] [IsDomain R] (p : ℕ) (hp : 0 < p) :
    {φ : G →* Rˣ | ∀ x, φ x ^ p = 1}.Finite ∧
      Nat.card {φ : G →* Rˣ | ∀ x, φ x ^ p = 1} ≤ p * Nat.card (powMonoidHom (α := A) p).ker := by
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨g0, hg0⟩ := IsAddCyclic.exists_generator (α := (MonoidHom.toAdditive dg).range)
  obtain ⟨D1a, hD1⟩ := g0.2
  set D1 : G := Additive.toMul D1a with hyp123
  have hdec : ∀ D : G, ∃ (n : ℤ) (a : A), D = D1 ^ n * ι a := by
    intro D
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
      (hg0 ⟨MonoidHom.toAdditive dg (Additive.ofMul D), ⟨_, rfl⟩⟩)
    have hn' : n • (g0 : Additive (Multiplicative ℤ)) = MonoidHom.toAdditive dg (Additive.ofMul D) :=
      congrArg Subtype.val hn
    rw [← hD1] at hn'
    obtain ⟨a, ha⟩ := hex ((D1 ^ n)⁻¹ * D) (by
      rw [map_mul, map_inv, map_zpow]
      have : (dg D1) ^ n = dg D := by
        have := congrArg Additive.toMul hn'
        simpa [hyp123] using this
      rw [this, inv_mul_cancel])
    exact ⟨n, a, by rw [ha, mul_inv_cancel_left]⟩
  set N := (powMonoidHom (α := A) p).range
  let S := {φ : G →* Rˣ | ∀ x, φ x ^ p = 1}
  have hN : ∀ φ ∈ S, N ≤ (φ.comp ι).ker := by
    rintro φ hφ _ ⟨a, rfl⟩
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply, map_pow]
    exact hφ _
  let F : S → rootsOfUnity p R × (A ⧸ N →* Rˣ) := fun φ =>
    (⟨φ.1 D1, (mem_rootsOfUnity p _).2 (φ.2 D1)⟩, QuotientGroup.lift N (φ.1.comp ι) (hN φ.1 φ.2))
  have hF : Function.Injective F := by
    rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ h
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply Subtype.ext
    ext D
    obtain ⟨n, a, rfl⟩ := hdec D
    have h3 := congrArg (fun f : A ⧸ N →* Rˣ => f (QuotientGroup.mk a)) h2
    simp only [QuotientGroup.lift_mk, MonoidHom.comp_apply] at h3
    simp only [map_mul, map_zpow, h1, h3]
  obtain ⟨hQf, hQc⟩ := homCard (Q := A ⧸ N) (R := R)
  have := hQf
  have hfinS : Finite S := Finite.of_injective F hF
  refine ⟨Set.toFinite S, ?_⟩
  calc Nat.card S ≤ Nat.card (rootsOfUnity p R × (A ⧸ N →* Rˣ)) := Nat.card_le_card_of_injective F hF
    _ = Nat.card (rootsOfUnity p R) * Nat.card (A ⧸ N →* Rˣ) := Nat.card_prod _ _
    _ ≤ p * Nat.card (A ⧸ N) := Nat.mul_le_mul (card_rootsOfUnity R p) hQc
    _ = p * Nat.card (powMonoidHom (α := A) p).ker := by rw [card_quot]

end TorsionHomCount
end G
end PadicSections
