import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.IntegralityDichotomy
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionDefs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineBIntB_lift {R S L : Type} [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S] [CommRing L]
    [Algebra R L] [Algebra S L] (φ : S →+* R) (hφ : Function.Surjective φ)
    (hc : (algebraMap R L).comp φ = algebraMap S L) {b : L} (h : IsIntegral R b) :
    IsIntegral S b := by
  obtain ⟨p, hpm, hp⟩ := h
  have hl : p ∈ Polynomial.lifts φ := (Polynomial.lifts_iff_coeff_lifts p).2 (fun n => hφ _)
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hpm
  refine ⟨q, hqm, ?_⟩
  rw [← hc, ← Polynomial.eval₂_map, hq]; exact hp

theorem GrdNineBIntB_unit {L : Type} [Field L] (V : ValuationSubring L) {x : L} (hx : x ≠ 0)
    (h1 : x ∈ V) (h2 : x⁻¹ ∈ V) : V.valuation x = 1 := by
  have a1 := (V.valuation_le_one_iff x).2 h1
  have a2 := (V.valuation_le_one_iff x⁻¹).2 h2
  have a3 : V.valuation x * V.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have a4 : V.valuation x * V.valuation x⁻¹ ≤ V.valuation x * 1 := mul_le_mul' le_rfl a2
  rw [a3, mul_one] at a4
  exact le_antisymm a1 a4

theorem GrdNineBIntB_int {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (z : L) (W : ValuationSubring L) (hW : GrdGauss O z W) (b : L) (hb : b ∈ gaussIntegralFunctions O z) :
    IsIntegral (W.toSubring ⊓ (IntermediateField.adjoin k₁ {z}).toSubalgebra.toSubring : Subring L) b := by
  by_cases hb0 : b = 0
  · rw [hb0]; exact isIntegral_zero
  set R : Subring L := W.toSubring ⊓ (IntermediateField.adjoin k₁ {z}).toSubalgebra.toSubring with hR
  have hmem : ∀ x : L, x ∈ R ↔ x ∈ W ∧ x ∈ IntermediateField.adjoin k₁ {z} := fun x => Subring.mem_inf
  let I : Ideal R :=
    { carrier := {r | W.valuation (r : L) < 1}
      add_mem' := fun {x y} hx hy => by
        show W.valuation ((x : L) + y) < 1
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show W.valuation ((c : L) * x) < 1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2
          ((hmem _).1 c.2).1)) hx }
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ I := h ▸ Submodule.mem_top
    have h2 : W.valuation ((1 : R) : L) < 1 := h1
    simp at h2
  have hloc : ∀ r : R, r ∉ I → IsUnit r := by
    intro r hr
    have hr1 : W.valuation (r : L) ≤ 1 := (W.valuation_le_one_iff _).2 ((hmem _).1 r.2).1
    have hr2 : W.valuation (r : L) = 1 := le_antisymm hr1 (not_lt.1 hr)
    have hr0 : (r : L) ≠ 0 := fun h => by rw [h, map_zero] at hr2; exact zero_ne_one hr2
    have hi : (r : L)⁻¹ ∈ R := (hmem _).2 ⟨(W.valuation_le_one_iff _).1 (by rw [map_inv₀, hr2, inv_one]),
      IntermediateField.inv_mem _ ((hmem _).1 r.2).2⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hr0)⟩
  rcases isIntegral_or_exists_valuationSubring_not_mem R I hI hloc b hb0 with h | ⟨V, hRV, hIV, hbV⟩
  · exact h
  exfalso
  apply hbV
  apply hb V
  have hK : ∀ c : k₁, algebraMap k₁ L c ∈ IntermediateField.adjoin k₁ {z} := fun c =>
    IntermediateField.algebraMap_mem _ c
  have hWc : ∀ c : k₁, algebraMap k₁ L c ∈ W ↔ c ∈ O := fun c => by rw [← hW.1]; rfl
  refine ⟨?_, fun P hP hP1 => ?_⟩
  · ext c
    show algebraMap k₁ L c ∈ V ↔ c ∈ O
    constructor
    · intro hc
      by_contra hcO
      have hc0 : c ≠ 0 := fun h => hcO (h ▸ O.zero_mem)
      have hci : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hcO
      have hlt : W.valuation (algebraMap k₁ L c⁻¹) < 1 := by
        by_contra hge
        have h1 := le_antisymm ((W.valuation_le_one_iff _).2 ((hWc _).2 hci)) (not_lt.1 hge)
        apply hcO
        rw [← hWc]
        apply (W.valuation_le_one_iff _).1
        rw [map_inv₀, map_inv₀] at h1
        rw [← inv_inv (W.valuation (algebraMap k₁ L c)), h1, inv_one]
      have hin : (⟨algebraMap k₁ L c⁻¹, (hmem _).2 ⟨(hWc _).2 hci, hK _⟩⟩ : R) ∈ I := hlt
      have hn : V.valuation (algebraMap k₁ L c⁻¹) < 1 :=
        (ValuationSubring.mem_nonunits_iff V).1 (hIV ⟨_, hin, rfl⟩)
      have a1 := (V.valuation_le_one_iff _).2 hc
      have a3 : V.valuation (algebraMap k₁ L c) * V.valuation (algebraMap k₁ L c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
      have a4 := mul_le_mul' a1 (le_refl (V.valuation (algebraMap k₁ L c⁻¹)))
      rw [a3, one_mul] at a4
      exact absurd (lt_of_le_of_lt a4 hn) (lt_irrefl _)
    · intro hcO
      exact hRV ((hmem _).2 ⟨(hWc _).2 hcO, hK _⟩)
  · have h1 := hW.2 P hP hP1
    have hx0 : Polynomial.aeval z P ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
    have hxK : Polynomial.aeval z P ∈ IntermediateField.adjoin k₁ {z} :=
      IntermediateField.algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)
    have hxR : Polynomial.aeval z P ∈ R :=
      (hmem _).2 ⟨(W.valuation_le_one_iff _).1 h1.le, hxK⟩
    have hxiR : (Polynomial.aeval z P)⁻¹ ∈ R :=
      (hmem _).2 ⟨(W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]),
        IntermediateField.inv_mem _ hxK⟩
    exact GrdNineBIntB_unit V hx0 (hRV hxR) (hRV hxiR)
