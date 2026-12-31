import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ValuationSubringLemmas

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem valuation_le_iff_eq_zero_or_div_mem {E : Type} [Field E] (W : ValuationSubring E) (x y : E) :
    W.valuation x ≤ W.valuation y ↔ x = 0 ∨ (y ≠ 0 ∧ x / y ∈ W) := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, hx, false_or, ne_eq, not_true_eq_false, false_and, iff_false, not_le]
    exact zero_lt_iff.2 (by simpa using hx)
  have hy' : 0 < W.valuation y := zero_lt_iff.2 (by simpa using hy)
  rw [← W.valuation_le_one_iff, map_div₀, div_le_one₀ hy']
  simp [hx, hy]

theorem valuation_comap_equiv_le_iff {E E' : Type} [Field E] [Field E'] (e : E ≃+* E')
    (W : ValuationSubring E') (x y : E) :
    (W.comap e.toRingHom).valuation x ≤ (W.comap e.toRingHom).valuation y ↔
      W.valuation (e x) ≤ W.valuation (e y) := by
  rw [valuation_le_iff_eq_zero_or_div_mem, valuation_le_iff_eq_zero_or_div_mem]
  have h1 : x / y ∈ W.comap e.toRingHom ↔ e x / e y ∈ W := by
    show e.toRingHom (x / y) ∈ W ↔ _
    rw [map_div₀]; rfl
  rw [h1]
  simp only [ne_eq, EmbeddingLike.map_eq_zero_iff]

theorem isUnramifiedOffPlaces_of_equiv {K F F' F'' : Type} [Field K] [Field F] [Algebra K F] [Field F']
    [Field F''] [Algebra K F'] [Algebra F F'] [Algebra K F''] [Algebra F F'']
    (S : Set (HPlace K F)) (e : F' ≃+* F'') (hF : ∀ a : F, e (algebraMap F F' a) = algebraMap F F'' a)
    (hK : ∀ c : K, e (algebraMap K F' c) = algebraMap K F'' c) (h : IsUnramifiedOffPlaces S F') :
    IsUnramifiedOffPlaces S F'' := by
  intro W V hV hVW t ht
  have hne : W.1.comap e.toRingHom ≠ ⊤ := by
    intro htop
    apply W.2.2
    rw [eq_top_iff]
    intro x _
    have : e.symm x ∈ W.1.comap e.toRingHom := by rw [htop]; trivial
    have h2 : e.toRingHom (e.symm x) ∈ W.1 := this
    simpa using h2
  let W' : HPlace K F' := ⟨W.1.comap e.toRingHom, fun c => by
    show e (algebraMap K F' c) ∈ W.1
    rw [hK]; exact W.2.1 c, hne⟩
  have hcomp : e.toRingHom.comp (algebraMap F F') = algebraMap F F'' := by
    ext a; exact hF a
  have hVW' : V.1 = W'.1.comap (algebraMap F F') := by
    show V.1 = (W.1.comap e.toRingHom).comap (algebraMap F F')
    rw [ValuationSubring.comap_comap, hcomp]; exact hVW
  obtain ⟨h1, h2⟩ := h W' V hV hVW' t ht
  have ht' : algebraMap F F'' t = e (algebraMap F F' t) := (hF t).symm
  refine ⟨?_, fun a ha => ?_⟩
  · rw [ht']; exact (valuation_comap_equiv_lt_one_iff e W.1 _).1 h1
  · have ha' : W'.1.valuation (e.symm a) < 1 := by
      rw [valuation_comap_equiv_lt_one_iff]; simpa using ha
    have := (valuation_comap_equiv_le_iff e W.1 _ _).1 (h2 _ ha')
    rw [ht']; simpa using this

end G
end PadicSections
