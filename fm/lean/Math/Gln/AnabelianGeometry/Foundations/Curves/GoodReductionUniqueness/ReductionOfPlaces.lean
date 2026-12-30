import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionUniqueness.Decomposition
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem goodRed_unique_inclusion {k A F L : Type} [Field k] [Field A] [Algebra k A] [Field F] [Algebra A F]
    [Field L] [Algebra k L] [Algebra L F] {O : ValuationSubring A}
    [Algebra (IsLocalRing.ResidueField O) L]
    (hkc : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (hgen : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (hres : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k A c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hc : ∀ (c : k) (h : algebraMap k A c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    (G G' : GoodRed A O F L)
    (hL : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (hL' : ∀ a : L, ∃ h : algebraMap L F a ∈ G'.A, G'.res ⟨_, h⟩ = a)
    (f : F) (hf : f ∈ G.A) : ∃ hf' : f ∈ G'.A, G.res ⟨f, hf⟩ = G'.res ⟨f, hf'⟩ := by
  have hfa : f ∈ IntermediateField.adjoin A (Set.range (algebraMap L F)) := by
    rw [hgen]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hfa
  by_cases hr0 : r = 0
  · subst hr0
    have h0 : (⟨0 / s, hf⟩ : G.A) = 0 := Subtype.ext (by simp)
    have hf' : (0 : F) / s ∈ G'.A := by simp
    refine ⟨hf', ?_⟩
    have h0' : (⟨0 / s, hf'⟩ : G'.A) = 0 := Subtype.ext (by simp)
    rw [h0, h0', map_zero, map_zero]
  by_cases hs0 : s = 0
  · subst hs0
    have h0 : (⟨r / 0, hf⟩ : G.A) = 0 := Subtype.ext (by simp)
    have hf' : r / (0 : F) ∈ G'.A := by simp
    refine ⟨hf', ?_⟩
    have h0' : (⟨r / 0, hf'⟩ : G'.A) = 0 := Subtype.ext (by simp)
    rw [h0, h0', map_zero, map_zero]
  obtain ⟨a, u, ha, rfl, hu, hu', hun, hue⟩ := goodRed_common_decomposition hkc hres hc G G' hL hL' r hr hr0
  obtain ⟨a', u', ha', rfl, hv, hv', hvn, hve⟩ := goodRed_common_decomposition hkc hres hc G G' hL hL' s hs hs0
  have hvn' : G'.res ⟨u', hv'⟩ ≠ 0 := hve ▸ hvn
  have hun' : G'.res ⟨u, hu'⟩ ≠ 0 := hue ▸ hun
  have hu1 := valuation_eq_one_of_res_ne_zero₂ G hu hun
  have hv1 := valuation_eq_one_of_res_ne_zero₂ G hv hvn
  have hu1' := valuation_eq_one_of_res_ne_zero₂ G' hu' hun'
  have hv1' := valuation_eq_one_of_res_ne_zero₂ G' hv' hvn'
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu1
  have hv0 : u' ≠ 0 := by rintro rfl; simp at hv1
  have hfe : algebraMap A F a * u / (algebraMap A F a' * u') = algebraMap A F (a / a') * (u / u') := by
    rw [map_div₀]; field_simp
  have hc0 : a / a' ∈ O := by
    have hval := (G.A.valuation_le_one_iff _).2 hf
    rw [hfe, map_mul, Valuation.map_div _ u u', hu1, hv1, div_one, mul_one] at hval
    exact (G.int_iff _).1 ((G.A.valuation_le_one_iff _).1 hval)
  have hq' : u / u' ∈ G'.A := by
    rw [← G'.A.valuation_le_one_iff, map_div₀, hu1', hv1', div_one]
  have hf' : algebraMap A F a * u / (algebraMap A F a' * u') ∈ G'.A := by
    rw [hfe]; exact G'.A.mul_mem _ _ ((G'.int_iff _).2 hc0) hq'
  refine ⟨hf', ?_⟩
  have key : ∀ (H : GoodRed A O F L) (hfH : algebraMap A F a * u / (algebraMap A F a' * u') ∈ H.A)
      (huH : u ∈ H.A) (hvH : u' ∈ H.A), H.res ⟨u', hvH⟩ ≠ 0 →
      H.res ⟨_, hfH⟩ = algebraMap (IsLocalRing.ResidueField O) L
        (IsLocalRing.residue O ⟨a / a', hc0⟩) * H.res ⟨u, huH⟩ / H.res ⟨u', hvH⟩ := by
    intro H hfH huH hvH hne
    rw [eq_div_iff hne, ← H.res_const _ hc0, ← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    show algebraMap A F a * u / (algebraMap A F a' * u') * u' = algebraMap A F (a / a') * u
    rw [map_div₀]; field_simp
  rw [key G hf hu hv hvn, key G' hf' hu' hv' hvn', hue, hve]

theorem goodRed_unique {k A F L : Type} [Field k] [Field A] [Algebra k A] [Field F] [Algebra A F]
    [Field L] [Algebra k L] [Algebra L F] {O : ValuationSubring A}
    [Algebra (IsLocalRing.ResidueField O) L]
    (hkc : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (hgen : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (hres : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k A c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hc : ∀ (c : k) (h : algebraMap k A c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    (G G' : GoodRed A O F L)
    (hL : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (hL' : ∀ a : L, ∃ h : algebraMap L F a ∈ G'.A, G'.res ⟨_, h⟩ = a) :
    G.A = G'.A ∧ ∀ f, G.red f = G'.red f := by
  have h1 := goodRed_unique_inclusion hkc hgen hres hc G G' hL hL'
  have h2 := goodRed_unique_inclusion hkc hgen hres hc G' G hL' hL
  refine ⟨?_, ?_⟩
  · ext f; exact ⟨fun hf => (h1 f hf).1, fun hf => (h2 f hf).1⟩
  · intro f
    unfold GoodRed.red
    by_cases hf : f ∈ G.A
    · rw [dif_pos hf, dif_pos (h1 f hf).1]; exact (h1 f hf).2
    · rw [dif_neg hf, dif_neg (fun h => hf (h2 f h).1)]

theorem noDefect_of_red_eq {A F L : Type} [Field A] [Field F] [Algebra A F] [Field L]
    {O : ValuationSubring A} [Algebra (IsLocalRing.ResidueField O) L] (G G' : GoodRed A O F L)
    (hA : G.A = G'.A) (hr : ∀ f, G.red f = G'.red f) : G.NoDefect → G'.NoDefect := by
  rintro ⟨x, hx, ht, h0, he⟩
  exact ⟨x, hA ▸ hx, hr x ▸ ht, h0, hr x ▸ he⟩

theorem redAt_iff_of_red_eq {A F L : Type} [Field A] [Field F] [Algebra A F] [Field L]
    {O : ValuationSubring A} [Algebra (IsLocalRing.ResidueField O) L] (G G' : GoodRed A O F L)
    (hA : G.A = G'.A) (hr : ∀ f, G.red f = G'.red f) (V : HPlace A F)
    (W : HPlace (IsLocalRing.ResidueField O) L) : G.RedAt V W ↔ G'.RedAt V W := by
  simp only [GoodRed.RedAt, hA, hr]

end G
end PadicSections
