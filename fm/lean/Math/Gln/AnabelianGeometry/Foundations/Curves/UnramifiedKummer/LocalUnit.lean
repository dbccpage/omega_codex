import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummer.ValuationLemmas

namespace PadicSections
namespace G

open B

theorem exists_valuation_mul_pow_eq_one₂ (k F : Type) [Field k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (S : Finset (HPlace k F)) (n : ℕ) (f : Fˣ) (hf : f ∈ twU k F S n)
    (E : Type) [Field E] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    (W : HPlace k E) (hW : ¬ twOverS k F S E W.1) :
    ∃ c : F, c ≠ 0 ∧ W.1.valuation (algebraMap F E ((f : F) * c ^ n)) = 1 := by
  by_cases htop : W.1.comap (algebraMap F E) = ⊤
  · refine ⟨1, one_ne_zero, ?_⟩
    have hx : ((f : F) * 1 ^ n) ≠ 0 := by simp
    apply valuation_eq_one_of_mem_of_inv_mem₂₁ W.1 ((map_ne_zero _).2 hx)
    · have : ((f : F) * 1 ^ n) ∈ W.1.comap (algebraMap F E) := by rw [htop]; trivial
      exact this
    · have : ((f : F) * 1 ^ n)⁻¹ ∈ W.1.comap (algebraMap F E) := by rw [htop]; trivial
      rw [← map_inv₀]; exact this
  · let V : HPlace k F := ⟨W.1.comap (algebraMap F E), fun c => by
        rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact W.2.1 c, htop⟩
    have hV : V ∉ S := fun h => hW ⟨V, h, rfl⟩
    obtain ⟨D, hD, hDn⟩ := hf
    obtain ⟨m, hm⟩ := hDn V hV
    obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
    have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    have htne : t ≠ 0 := fun h => ht0 (by rw [h, map_zero])
    refine ⟨t ^ (-m), zpow_ne_zero _ htne, ?_⟩
    have hv : V.1.valuation ((f : F) * (t ^ (-m)) ^ n) = 1 := by
      rw [map_mul, hD V t ht, hm, map_pow, map_zpow₀, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht0]
      simp [mul_comm]
    obtain ⟨h1, h2⟩ := mem_of_val_one V.1 hv
    have hx : ((f : F) * (t ^ (-m)) ^ n) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
    apply valuation_eq_one_of_mem_of_inv_mem₂₁ W.1 ((map_ne_zero _).2 hx) h1
    rw [← map_inv₀]; exact h2

end G
end PadicSections
