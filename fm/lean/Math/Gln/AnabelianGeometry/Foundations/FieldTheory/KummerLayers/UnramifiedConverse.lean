import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RootsInTower
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummer.Converse
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B Polynomial IntermediateField

theorem mem_kummerUnits_of_unramified_adjoin_root {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A]
    (hk : IsAlgClosed k) (hF : IsFunField k F) (SH : Set (HPlace k F))
    {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0) (c : ℕ) (f : Fˣ) (y0 : A)
    (hy0 : y0 ^ (l ^ c) = algebraMap F A (f : F))
    (hunr : twUnramOff k F A SH F⟮y0⟯) : f ∈ twUSet k F SH (l ^ c) := by
  classical
  have : IsAlgClosed k := hk
  have hn0 : l ^ c ≠ 0 := pow_ne_zero _ hl.ne_zero
  have : NeZero (l ^ c) := ⟨hn0⟩
  have hnk : ((l ^ c : ℕ) : k) ≠ 0 := by push_cast; exact pow_ne_zero _ hlk
  have hnF : ((l ^ c : ℕ) : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]
    exact (_root_.map_ne_zero _).mpr hnk
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed hk hnk
  have hζF := hζ.map_of_injective (algebraMap k F).injective
  have hf0 : ((f : F)) ≠ 0 := f.ne_zero
  have hgal : IsGalois F F⟮y0⟯ := isGalois_simpleRadicalExtension hζF hy0 hf0 hnF
  have hfd : FiniteDimensional F F⟮y0⟯ := adjoin.finiteDimensional (isIntegral_radical hy0)
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k F hF
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base k F hF).2.2.1 (f : F) hf0
  have hhyp : twHyp k F g (l ^ c) := ⟨hk, hF, hg, Nat.one_le_iff_ne_zero.mpr hn0, hnk⟩
  letI : Algebra k F⟮y0⟯ := ((algebraMap F F⟮y0⟯).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F⟮y0⟯ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfU0 : f ∈ twU k F D.support (l ^ c) := by
    refine ⟨D, hD, fun V hV => ?_⟩
    rw [Finsupp.notMem_support_iff.mp hV]; exact dvd_zero _
  have hS1 := twS1Unr k F D.support g (l ^ c) hhyp f hfU0
    F⟮y0⟯ (AdjoinSimple.gen F y0) (adjoinSimple_gen_pow_eq_algebraMap hy0) (adjoin_adjoinSimple_gen_eq_top₂ y0)
  let S'' : Finset (HPlace k F) := D.support.filter (fun V => V ∈ SH)
  have hfU := twS1Conv k F S'' g (l ^ c) hhyp f F⟮y0⟯ (AdjoinSimple.gen F y0)
    (adjoinSimple_gen_pow_eq_algebraMap hy0) (adjoin_adjoinSimple_gen_eq_top₂ y0) (by
      intro W hW
      by_cases hov : twOverS k F D.support F⟮y0⟯ W.1
      · obtain ⟨V, hV, hWV⟩ := hov
        refine hunr W.1 W.2.2 (fun c => W.2.1 c) ?_
        rintro ⟨V', hV', hWV'⟩
        have hVV : V = V' := Subtype.ext (hWV.symm.trans hWV')
        subst hVV
        exact hW ⟨V, Finset.mem_filter.mpr ⟨hV, hV'⟩, hWV⟩
      · exact hS1 W hov)
  obtain ⟨D', hD', hDn⟩ := hfU
  refine ⟨D', hD', fun V hV => hDn V ?_⟩
  intro hV''
  exact hV (Finset.mem_filter.mp hV'').2

theorem mem_kummerUnits_of_root_mem_tower (hUnr : TowerUnramifiedOutside) {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A]
    [Algebra F A] (hk : IsAlgClosed k) (hAc : IsAlgClosed A) (hAlg : Algebra.IsAlgebraic F A)
    (hF : IsFunField k F) (SH : Set (HPlace k F)) {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0)
    (c : ℕ) (f : Fˣ) (y0 : A) (hy0 : y0 ^ (l ^ c) = algebraMap F A (f : F))
    (hmem : y0 ∈ twT k F A l SH) : f ∈ twUSet k F SH (l ^ c) := by
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hfd : FiniteDimensional F F⟮y0⟯ := adjoin.finiteDimensional (isIntegral_radical hy0)
  have hle : F⟮y0⟯ ≤ twT k F A l SH := adjoin_simple_le_iff.mpr hmem
  exact mem_kummerUnits_of_unramified_adjoin_root hk hF SH hl hlk c f y0 hy0
    ((hUnr k F A l SH ⟨hk, hF, hAc, hAlg, hl, hlk⟩).1 _ hle hfd).1

end G
end PadicSections

end
