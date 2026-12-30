import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ValuationSubringLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section
namespace PadicSections
namespace G

theorem valuation_comap_ringHom_lt_one_iff {E E' : Type} [Field E] [Field E'] (f : E →+* E')
    (W : ValuationSubring E') (x : E) :
    (W.comap f).valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_mul_ne_one, valuation_lt_one_iff_mem_and_mul_ne_one]
  constructor
  · rintro ⟨hx, hne⟩
    refine ⟨hx, fun y hy hxy => ?_⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp at hxy
    have hyx : y = f x⁻¹ := by
      rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right hxy
    refine hne x⁻¹ ?_ (mul_inv_cancel₀ hx0)
    show f x⁻¹ ∈ W
    rw [← hyx]; exact hy
  · rintro ⟨hx, hne⟩
    refine ⟨hx, fun y hy hxy => hne (f y) hy ?_⟩
    rw [← map_mul, hxy, map_one]

theorem exists_ne_zero_eval_eq_zero_of_isIntegral {L T M : Type} [Field L] [Field T] [Field M] [Algebra L T]
    (g : L →+* M) (io : T →+* M) (hio : ∀ a, io (algebraMap L T a) = g a) (y : T)
    (hy : IsIntegral L y) : ∃ p : Polynomial L, p ≠ 0 ∧ p.eval₂ g (io y) = 0 := by
  refine ⟨minpoly L y, minpoly.ne_zero hy, ?_⟩
  have : g = io.comp (algebraMap L T) := by ext a; simp [hio]
  rw [this, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

theorem valuationSubring_comap_ne_top_of_isAlgebraic {F M : Type} [Field F] [Field M] [Algebra F M] (halg : Algebra.IsAlgebraic F M)
    (W : ValuationSubring M) (hW : W ≠ ⊤) : W.comap (algebraMap F M) ≠ ⊤ := by
  intro h
  apply hW
  rw [eq_top_iff]
  intro x _
  have hg : ∀ a : F, (RingHom.id M).comp (algebraMap F M) a ∈ W := fun a => by
    have : a ∈ W.comap (algebraMap F M) := by rw [h]; trivial
    exact this
  exact map_mem_valuationSubring_of_isIntegral (T := M) W ((RingHom.id M).comp (algebraMap F M)) hg (RingHom.id M)
    (fun a => rfl) x ((halg.isAlgebraic x).isIntegral)

end G
end PadicSections
