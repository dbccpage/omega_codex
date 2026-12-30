import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RadicalExtensionDegree
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummer.TrivialInertia

noncomputable section

namespace PadicSections
namespace G

open B Polynomial IntermediateField

theorem exists_root_mem_tower_of_mem_kummerUnits {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A]
    (hk : IsAlgClosed k) (hAc : IsAlgClosed A) (hF : IsFunField k F) (SH : Set (HPlace k F))
    {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0) (c : ℕ) (f : Fˣ) (hf : f ∈ twUSet k F SH (l ^ c)) :
    ∃ y0 : A, y0 ∈ twT k F A l SH ∧ y0 ^ (l ^ c) = algebraMap F A (f : F) := by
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
  obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F A (f : F))
    (Nat.pos_of_ne_zero hn0)
  have hgal : IsGalois F F⟮y0⟯ := isGalois_simpleRadicalExtension hζF hy0 hf0 hnF
  have hfd : FiniteDimensional F F⟮y0⟯ := adjoin.finiteDimensional (isIntegral_radical hy0)
  have hgen0 : AdjoinSimple.gen F y0 ≠ 0 := by
    intro h0
    have := adjoinSimple_gen_pow_eq_algebraMap hy0
    rw [h0, zero_pow hn0] at this
    exact hf0 ((algebraMap F _).injective (by rw [← this, map_zero]))
  have hcard := card_aut_radicalExtension_dvd hζF hgen0 ⟨_, adjoinSimple_gen_pow_eq_algebraMap hy0⟩ (adjoin_adjoinSimple_gen_eq_top₂ y0)
  rw [IsGalois.card_aut_eq_finrank] at hcard
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hl).mp hcard
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k F hF
  obtain ⟨D, hD, hDn⟩ := hf
  let S' : Finset (HPlace k F) := D.support.filter (fun V => V ∈ SH)
  have hfU : f ∈ twU k F S' (l ^ c) := by
    refine ⟨D, hD, fun V hV => ?_⟩
    by_cases h0 : D V = 0
    · rw [h0]; exact dvd_zero _
    · apply hDn
      intro hVS
      apply hV
      simp only [S', Finset.mem_filter, Finsupp.mem_support_iff]
      exact ⟨h0, hVS⟩
  letI : Algebra k F⟮y0⟯ := ((algebraMap F F⟮y0⟯).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F⟮y0⟯ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hS1 := twS1Unr k F S' g (l ^ c)
    ⟨hk, hF, hg, Nat.one_le_iff_ne_zero.mpr hn0, hnk⟩ f hfU
    F⟮y0⟯ (AdjoinSimple.gen F y0) (adjoinSimple_gen_pow_eq_algebraMap hy0) (adjoin_adjoinSimple_gen_eq_top₂ y0)
  have hunr : twUnramOff k F A SH F⟮y0⟯ := by
    intro W hW hkW hov
    refine hS1 ⟨W, fun c => hkW c, hW⟩ ?_
    rintro ⟨V, hV, hWV⟩
    exact hov ⟨V, (Finset.mem_filter.mp hV).2, hWV⟩
  refine ⟨y0, ?_, hy0⟩
  exact (le_iSup (fun E : {E : IntermediateField F A // FiniteDimensional F E ∧
      IsGalois F E ∧ (∃ a : ℕ, Module.finrank F E = l ^ a) ∧ twUnramOff k F A SH E} => E.1)
      ⟨F⟮y0⟯, hfd, hgal, ⟨a, ha⟩, hunr⟩) (mem_adjoin_simple_self _ y0)

end G
end PadicSections

end
