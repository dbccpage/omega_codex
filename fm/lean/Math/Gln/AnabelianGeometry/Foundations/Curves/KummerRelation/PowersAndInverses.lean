import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.PowerRelation

noncomputable section

namespace PadicSections
namespace G

open B

theorem rootOfUnity_mem_constSet₂ {ka K : Type} [Field ka] [Finite ka] [Field K] (l a : ℕ) (hl : l.Prime)
    (hl0 : (l : ka) ≠ 0) (x : M ka K l) (hx : x ^ (l ^ a) = 1) :
    (x : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K) := by
  have hq : ¬ l ∣ Nat.card ka := prime_not_dvd_card_of_natCast_ne_zero ka l hl hl0
  have hcop : Nat.Coprime (Nat.card ka) (l ^ a) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hq))
  have hx' : (x : AlgebraicClosure K) ^ (l ^ a) = 1 := by
    rw [← IntermediateField.coe_pow, hx]; rfl
  have hm : Nat.card ka ^ Nat.totient (l ^ a) ≡ 1 [MOD l ^ a] := Nat.ModEq.pow_totient hcop
  refine ⟨Nat.totient (l ^ a), Nat.totient_pos.2 (pow_pos hl.pos _), ?_⟩
  have h1 : 1 ≤ Nat.card ka ^ Nat.totient (l ^ a) := Nat.one_le_pow _ _ Nat.card_pos
  have h2 : l ^ a ∣ Nat.card ka ^ Nat.totient (l ^ a) - 1 :=
    (Nat.modEq_iff_dvd' h1).1 hm.symm
  obtain ⟨k, hk⟩ := h2
  have h3 : Nat.card ka ^ Nat.totient (l ^ a) = l ^ a * k + 1 := by omega
  rw [h3, pow_add, pow_mul, hx', one_pow, one_mul, pow_one]

variable {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
  [Field K₁] [Field K₂] {l : ℕ}

theorem kummerRel_one_pow (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l)
    (z' : ℕ → M ka₁ K₁ l) (hz : IsPrimitiveRootSystem l z) (hz' : IsPrimitiveRootSystem l z') (hl : l.Prime)
    (hl₁ : (l : ka₁) ≠ 0) (hl₂ : (l : ka₂) ≠ 0) (S : Subgroup (Gal ka₂ K₂ l))
    (hS : ∀ g ∈ S, g ∈ Delta ka₂ K₂ l) (hS' : ∀ g ∈ S, al g ∈ Delta ka₁ K₁ l) (a : ℕ)
    (c : M ka₁ K₁ l) (hc : c ∈ Fix (partner al S)) (hc0 : c ≠ 0) :
    PrimePowerKummerRelation al z z' S a 1 (c ^ (l ^ a)) := by
  refine ⟨one_ne_zero, pow_ne_zero _ hc0, ?_⟩
  intro g hg y y' hy hy' i hgi
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy; exact zero_ne_one hy
  have hgy : g y = y := hS g hg y (rootOfUnity_mem_constSet₂ l a hl hl₂ y hy)
  have hzi : z a ^ i = 1 := by
    rw [hgy] at hgi
    have : (z a ^ i - 1) * y = 0 := by rw [sub_mul, ← hgi]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hy0
  have hdvd : l ^ a ∣ i := ((hz a).1.pow_eq_one_iff_dvd i).1 hzi
  have hz'i : z' a ^ i = 1 := ((hz' a).1.pow_eq_one_iff_dvd i).2 hdvd
  rw [hz'i, one_mul]
  set e := y' * c⁻¹ with he
  have he1 : e ^ (l ^ a) = 1 := by
    rw [he, mul_pow, hy', inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc0)]
  have hy'e : y' = c * e := by rw [he]; field_simp
  have hag : al g ∈ partner al S := ⟨g, hg, rfl⟩
  have hc1 : al g c = c := (IntermediateField.mem_fixedField_iff _ _).1 hc _ hag
  have he2 : al g e = e := hS' g hg e (rootOfUnity_mem_constSet₂ l a hl hl₁ e he1)
  rw [hy'e, map_mul, hc1, he2]

theorem kummerRelation_pow_one (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l)
    (z' : ℕ → M ka₁ K₁ l) (hz : IsPrimitiveRootSystem l z) (hz' : IsPrimitiveRootSystem l z') (hl : l.Prime)
    (hl₁ : (l : ka₁) ≠ 0) (hl₂ : (l : ka₂) ≠ 0) (S : Subgroup (Gal ka₂ K₂ l))
    (hS : ∀ g ∈ S, g ∈ Delta ka₂ K₂ l) (hS' : ∀ g ∈ S, al g ∈ Delta ka₁ K₁ l) (a : ℕ)
    (c : M ka₂ K₂ l) (hc : c ∈ Fix S) (hc0 : c ≠ 0) :
    PrimePowerKummerRelation al z z' S a (c ^ (l ^ a)) 1 := by
  refine ⟨pow_ne_zero _ hc0, one_ne_zero, ?_⟩
  intro g hg y y' hy hy' i hgi
  have hc1 : g c = c := (IntermediateField.mem_fixedField_iff _ _).1 hc _ hg
  set e := y * c⁻¹ with he
  have he1 : e ^ (l ^ a) = 1 := by
    rw [he, mul_pow, hy, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc0)]
  have hye : y = c * e := by rw [he]; field_simp
  have he2 : g e = e := hS g hg e (rootOfUnity_mem_constSet₂ l a hl hl₂ e he1)
  have hgy : g y = y := by rw [hye, map_mul, hc1, he2]
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy
    exact pow_ne_zero _ hc0 hy.symm
  have hzi : z a ^ i = 1 := by
    rw [hgy] at hgi
    have : (z a ^ i - 1) * y = 0 := by rw [sub_mul, ← hgi]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hy0
  have hdvd : l ^ a ∣ i := ((hz a).1.pow_eq_one_iff_dvd i).1 hzi
  have hz'i : z' a ^ i = 1 := ((hz' a).1.pow_eq_one_iff_dvd i).2 hdvd
  rw [hz'i, one_mul]
  exact hS' g hg y' (rootOfUnity_mem_constSet₂ l a hl hl₁ y' hy')

omit [Field ka₁] [Field ka₂] in
theorem kummerRelation_inv (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l)
    (z' : ℕ → M ka₁ K₁ l) (hz : IsPrimitiveRootSystem l z) (hz' : IsPrimitiveRootSystem l z') (hl : l.Prime)
    (S : Subgroup (Gal ka₂ K₂ l)) (a : ℕ) (f : M ka₂ K₂ l) (f' : M ka₁ K₁ l)
    (h : PrimePowerKummerRelation al z z' S a f f') : PrimePowerKummerRelation al z z' S a f⁻¹ f'⁻¹ := by
  obtain ⟨h0, h0', hK⟩ := h
  refine ⟨inv_ne_zero h0, inv_ne_zero h0', ?_⟩
  intro g hg y y' hy hy' i hgi
  have hn : 0 < l ^ a := pow_pos hl.pos _
  have hza : z a ^ (l ^ a) = 1 := (hz a).1.pow_eq_one
  have hza' : z' a ^ (l ^ a) = 1 := (hz' a).1.pow_eq_one
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hy; exact inv_ne_zero h0 hy.symm
  have hy'0 : y' ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hy'; exact inv_ne_zero h0' hy'.symm
  have hyi : y⁻¹ ^ (l ^ a) = f := by rw [inv_pow, hy, inv_inv]
  have hyi' : y'⁻¹ ^ (l ^ a) = f' := by rw [inv_pow, hy', inv_inv]
  have hsplit : i * (l ^ a - 1) + i = i * l ^ a := by
    have : l ^ a - 1 + 1 = l ^ a := Nat.sub_add_cancel hn
    calc i * (l ^ a - 1) + i = i * (l ^ a - 1 + 1) := by ring
      _ = i * l ^ a := by rw [this]
  have hg1 : g y⁻¹ = z a ^ (i * (l ^ a - 1)) * y⁻¹ := by
    rw [map_inv₀, hgi]
    have hz0 : z a ^ i ≠ 0 := by
      intro e; rw [e, zero_mul] at hgi
      exact hy0 ((map_eq_zero_iff g g.injective).1 hgi)
    have : z a ^ (i * (l ^ a - 1)) * z a ^ i = 1 := by
      rw [← pow_add, hsplit, pow_mul', hza, one_pow]
    rw [mul_inv, ← eq_inv_of_mul_eq_one_left this]
  have h2 := hK g hg y⁻¹ y'⁻¹ hyi hyi' _ hg1
  rw [map_inv₀] at h2
  have hz'0 : z' a ≠ 0 := by
    intro e; rw [e, zero_pow hn.ne'] at hza'; exact zero_ne_one hza'
  have : z' a ^ (i * (l ^ a - 1)) * z' a ^ i = 1 := by
    rw [← pow_add, hsplit, pow_mul', hza', one_pow]
  have h3 : (al g) y' = (z' a ^ (i * (l ^ a - 1)) * y'⁻¹)⁻¹ := by
    rw [← h2, inv_inv]
  rw [h3, mul_inv, inv_inv, (eq_inv_of_mul_eq_one_right this).symm.trans rfl]

end G
end PadicSections

end
