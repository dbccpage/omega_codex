import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.Reduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open Module

theorem mem_range_algebraMap_of_fixed_of_finrank_le {A L : Type} [Field A] [Field L] [Algebra A L] {G : Type} [Group G] [Fintype G]
    (ρ : G →* (L ≃ₐ[A] L)) (hρ : Function.Injective ρ) [FiniteDimensional A L]
    (hdim : finrank A L ≤ Fintype.card G) (x : L) (hx : ∀ g, ρ g x = x) : ∃ a : A, algebraMap A L a = x := by
  let H : Subgroup (L ≃ₐ[A] L) := ρ.range
  have hcard : Nat.card H = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv).symm
  have h1 := IntermediateField.finrank_fixedField_eq_card H
  have h2 := Module.finrank_mul_finrank A (IntermediateField.fixedField H) L
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have h3 : finrank A (IntermediateField.fixedField H) = 1 := by
    have h4 : 0 < finrank A (IntermediateField.fixedField H) := Module.finrank_pos
    rw [h1, hcard] at h2
    have : finrank A (IntermediateField.fixedField H) * Fintype.card G ≤ 1 * Fintype.card G := by
      rw [h2, one_mul]; exact hdim
    have := Nat.le_of_mul_le_mul_right this hpos
    omega
  have hbot := IntermediateField.finrank_eq_one_iff.mp h3
  have hxK : x ∈ IntermediateField.fixedField H := by
    rintro ⟨_, g, rfl⟩
    exact hx g
  rw [hbot] at hxK
  exact IntermediateField.mem_bot.mp hxK

theorem exists_spanning_family_card_le_of_fixed {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (ι : F →ₐ[k] E) {G : Type} [Group G] [Fintype G] (σ : G →* (E ≃ₐ[k] E))
    (hfix : ∀ x : E, (∀ g, σ g x = x) ↔ x ∈ ι.range) :
    ∃ (n : ℕ) (b : Fin n → E), n ≤ Fintype.card G ∧ ∀ e : E, ∃ c : Fin n → F, e = ∑ i, ι (c i) * b i := by
  let _ : MulSemiringAction G E := MulSemiringAction.compHom E σ
  have hsm : ∀ (g : G) (x : E), g • x = σ g x := fun g x => rfl
  let KE := FixedPoints.subfield G E
  have hle := FixedPoints.finrank_le_card G E
  let bs := Module.finBasis KE E
  refine ⟨finrank KE E, bs, hle, fun e => ?_⟩
  have hmem : ∀ c : KE, (c : E) ∈ ι.range := by
    intro c
    apply (hfix c).mp
    intro g
    rw [← hsm]
    exact c.2 g
  choose f hf using hmem
  refine ⟨fun i => f (bs.repr e i), ?_⟩
  conv_lhs => rw [← bs.sum_repr e]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ι.toRingHom (f (bs.repr e i)) * bs i
  rw [hf, Algebra.smul_def]
  rfl

end PadicSections.G.Mv
