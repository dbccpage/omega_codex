import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.Part01

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem valuation_eq_one_iff_mem_and_inv_mem₂₀ {M : Type} [Field M] (v : ValuationSubring M) (x : M) (hx : x ≠ 0) :
    v.valuation x = 1 ↔ x ∈ v ∧ x⁻¹ ∈ v := by
  rw [← v.valuation_le_one_iff, ← v.valuation_le_one_iff, map_inv₀]
  have h4 : v.valuation x ≠ 0 := by simpa using hx
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 h4)).1 h2)

theorem valuation_comap_eq_one_iff₄ {L M : Type} [Field L] [Field M] (f : L →+* M)
    (w : ValuationSubring M) (x : L) :
    (w.comap f).valuation x = 1 ↔ w.valuation (f x) = 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hfx : f x ≠ 0 := by simpa using hx
  rw [valuation_eq_one_iff_mem_and_inv_mem₂₀ _ _ hx, valuation_eq_one_iff_mem_and_inv_mem₂₀ _ _ hfx, ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, map_inv₀]

theorem valuation_comap_lt_one_iff₁₈ {L M : Type} [Field L] [Field M] (f : L →+* M)
    (w : ValuationSubring M) (x : L) :
    (w.comap f).valuation x < 1 ↔ w.valuation (f x) < 1 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, Ne, Ne,
    valuation_comap_eq_one_iff₄]

theorem valuation_top_eq_one₂ (M : Type) [Field M] (x : M) (hx : x ≠ 0) :
    (⊤ : ValuationSubring M).valuation x = 1 :=
  (valuation_eq_one_iff_mem_and_inv_mem₂₀ _ x hx).2 ⟨trivial, trivial⟩

theorem two_le_natCard_field (k : Type) [Field k] [Finite k] : 2 ≤ Nat.card k := by
  have : Nontrivial k := inferInstance
  have := Finite.one_lt_card_iff_nontrivial.2 this
  omega

theorem pow_natCard_eq_self₂ {k : Type} [Field k] [Finite k] (x : k) : x ^ Nat.card k = x := by
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

theorem mem_Pl_of_ne_top {k M : Type} [Field k] [Field M] [Algebra k M] [Finite k]
    (v : ValuationSubring M) (hv : v ≠ ⊤) : v ∈ PlacesOverSubfield (K := M) k := by
  refine ⟨hv, fun x => ?_⟩
  apply mem_of_pow_eq_self_of_two_le v _ (Nat.card k) (two_le_natCard_field k)
  rw [← map_pow, pow_natCard_eq_self₂]

section K3

variable {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
  [Algebra k K2] (p n : ℕ)

theorem eval_incl (Q : k[X]) (x : K2) :
    (Q.map (constantsToConstantExtension K2 k p n)).eval
      ((IntermediateField.inclusion (le_constantExtension K2 p n)).toRingHom x) =
      (IntermediateField.inclusion (le_constantExtension K2 p n)).toRingHom (aeval x Q) := by
  rw [eval_map, aeval_def, Polynomial.hom_eval₂]
  rfl

theorem constantsToConstantExtension_mem [Finite k] (w : ValuationSubring (constantExtensionInClosure K2 p n)) (c : k) :
    constantsToConstantExtension K2 k p n c ∈ w :=
  mem_of_pow_eq_self_of_two_le w _ (Nat.card k) (two_le_natCard_field k)
    (by rw [← map_pow, pow_natCard_eq_self₂])

theorem exists_root_near_of_valuation_lt_one [Finite k] (hp : p.Prime) (hn : 1 ≤ n) (Q : k[X]) (hQ : Q ≠ 0)
    (hpow : ∀ a : Cl K', Q.eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a)
    (w : ValuationSubring (constantExtensionInClosure K2 p n)) (z : constantExtensionInClosure K2 p n) (hz : z ∈ w)
    (h : w.valuation ((Q.map (constantsToConstantExtension K2 k p n)).eval z) < 1) :
    ∃ b : constantExtensionInClosure K2 p n, Q.eval₂ (constantsEmbedding₂ K2 k) (b : Cl K') = 0 ∧
      (b : Cl K') ^ (p ^ n) = b ∧ w.valuation (z - b) < 1 := by
  obtain ⟨hs, hr⟩ := splits_map_constantsToConstantExtension K2 k p n Q hQ hpow
  have hlc : w.valuation (Q.map (constantsToConstantExtension K2 k p n)).leadingCoeff = 1 := by
    rw [leadingCoeff_map_of_injective (constantsToConstantExtension K2 k p n).injective]
    refine valuation_eq_one_of_pow_eq_self₅ w _ (Nat.card k) (two_le_natCard_field k)
      (by rw [← map_pow, pow_natCard_eq_self₂]) ?_
    simpa using hQ
  have hroots : ∀ b ∈ (Q.map (constantsToConstantExtension K2 k p n)).roots, b ∈ w := by
    intro b hb
    apply mem_of_pow_eq_self_of_two_le w b (p ^ n) (two_le_prime_pow₂ hp hn)
    apply Subtype.val_injective
    simpa using (hr b hb).2
  obtain ⟨b, hb, hzb⟩ := exists_root_valuation_sub_lt_one₂ w _ hs hlc hroots z hz h
  exact ⟨b, (hr b hb).1, (hr b hb).2, hzb⟩

theorem valuation_eval_lt_one_of_near_root [Finite k] (hp : p.Prime) (hn : 1 ≤ n) (Q : k[X])
    (w : ValuationSubring (constantExtensionInClosure K2 p n)) (z b : constantExtensionInClosure K2 p n) (hz : z ∈ w)
    (hb : Q.eval₂ (constantsEmbedding₂ K2 k) (b : Cl K') = 0) (hbp : (b : Cl K') ^ (p ^ n) = b)
    (hzb : w.valuation (z - b) < 1) :
    w.valuation ((Q.map (constantsToConstantExtension K2 k p n)).eval z) < 1 := by
  have hbw : b ∈ w := mem_of_pow_eq_self_of_two_le w b (p ^ n) (two_le_prime_pow₂ hp hn)
    (Subtype.val_injective (by simpa using hbp))
  refine val_lt_of_root w _ (fun i => ?_) z b hz hbw ?_ hzb
  · rw [coeff_map]; exact constantsToConstantExtension_mem K2 k p n w _
  · apply ((constantExtensionInClosure K2 p n).val : constantExtensionInClosure K2 p n →ₐ[K'] Cl K').toRingHom.injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, constantsToConstantExtension_comp, eval_map]
    exact hb

end K3

end KummerReductionSourceData
end G
end PadicSections
